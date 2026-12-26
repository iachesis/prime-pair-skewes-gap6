#!/usr/bin/env python3
"""Generate Lean modules containing the initial block and event data.

The numerical CSV files are read as an untrusted seed.  This script checks
their schemas, interval ownership, and canonical decimal encodings before
emitting Lean data.  It emits data declarations only.
The Lean executable is the independent semantic checker.
"""

from __future__ import annotations

import argparse
import csv
from dataclasses import dataclass
from pathlib import Path


TARGET = 349_018_493_647
DOMAIN_LO = 2
Q = 2**64
ROOT_WIDTH = 2**24

BLOCK_HEADER = [
    "block_id", "a", "b_exclusive", "prefix_before", "pair_count",
    "first_pair", "second_last_pair", "last_pair", "slope_num",
    "slope_den", "envelope_max_num", "argmax_p",
]
CERT_HEADER = [
    "certificate_id", "parent_id", "depth", "source_coarse_block_id",
    "a", "b_exclusive", "prefix_before", "pair_count", "slope_num",
    "slope_den", "slope_validated", "H_lower_num", "H_lower_den",
    "envelope_max_num", "argmax_p", "combined_num", "disposition",
]
REFINEMENT_HEADER = [
    "parent_id", "parent_a", "parent_b", "parent_prefix_before",
    "parent_pair_count", "left_child_id", "left_a", "left_b",
    "left_prefix_before", "left_pair_count", "right_child_id", "right_a",
    "right_b", "right_prefix_before", "right_pair_count", "reason",
]
DIRECT_HEADER = [
    "leaf_id", "p", "cumulative_count", "arb_precision_bits",
    "li2_lower_num", "li2_lower_exp", "li2_upper_num", "li2_upper_exp",
    "D_lower_num", "D_lower_exp", "D_upper_num", "D_upper_exp",
    "mpfr_overlap", "status",
]


def integer(value: str, field: str) -> int:
    if not value or (value != "0" and value.startswith("0")):
        raise ValueError(f"{field}: noncanonical decimal integer {value!r}")
    if value.startswith("-"):
        digits = value[1:]
    else:
        digits = value
    if not digits.isdigit():
        raise ValueError(f"{field}: not a decimal integer {value!r}")
    return int(value)


def read_csv(path: Path, header: list[str]) -> list[dict[str, str]]:
    with path.open(newline="", encoding="utf-8") as handle:
        reader = csv.DictReader(handle)
        if reader.fieldnames != header:
            raise ValueError(f"{path}: header mismatch")
        rows = list(reader)
    return rows


def lean_nat(value: int) -> str:
    if value < 0:
        raise ValueError(f"negative Nat value: {value}")
    return str(value)


def option_nat(value: int | None) -> str:
    return "none" if value is None else f"some {lean_nat(value)}"


def option_int(value: int | None) -> str:
    return "none" if value is None else f"some ({value} : ℤ)"


@dataclass(frozen=True)
class Leaf:
    lo: int
    hi: int
    mode: str
    leaf_id: int
    prefix_before: int
    event_count: int
    first_event: int | None
    last_event: int | None
    emax: int | None
    L: int
    M: int


def node_line(node_id: int, lo: int, hi: int, mode: str, parent: str = "none") -> str:
    return (
        f"{{ id := {node_id}, parent := {parent}, lo := {lean_nat(lo)}, "
        f"hi := {lean_nat(hi)}, mode := {mode} }}"
    )


def emit_array(name: str, typ: str, rows: list[str]) -> str:
    body = ",\n    ".join(rows)
    return f"def {name} : Array {typ} :=\n  #[{body}]\n"


def validate_roots(rows: list[dict[str, str]]) -> None:
    expected_id = 0
    cursor = DOMAIN_LO
    for row in rows:
        block_id = integer(row["block_id"], "block_id")
        lo = integer(row["a"], "a")
        hi = integer(row["b_exclusive"], "b_exclusive")
        if block_id != expected_id or lo != cursor or hi <= lo:
            raise ValueError(f"root coverage mismatch at row {row}")
        expected_id += 1
        cursor = hi
    if cursor != TARGET + 1:
        raise ValueError(f"root coverage ends at {cursor}, expected {TARGET + 1}")


def validate_refinements(rows: list[dict[str, str]]) -> None:
    for row in rows:
        parent_lo = integer(row["parent_a"], "parent_a")
        parent_hi = integer(row["parent_b"], "parent_b")
        left_lo = integer(row["left_a"], "left_a")
        left_hi = integer(row["left_b"], "left_b")
        right_lo = integer(row["right_a"], "right_a")
        right_hi = integer(row["right_b"], "right_b")
        if not (parent_lo == left_lo and left_hi == right_lo and right_hi == parent_hi):
            raise ValueError(f"refinement is not a partition: {row}")
        if not (parent_lo < left_hi < parent_hi):
            raise ValueError(f"refinement has empty/out-of-order child: {row}")


def build_leaves(cert_rows: list[dict[str, str]], direct_rows: list[dict[str, str]]) -> tuple[list[Leaf], list[int]]:
    direct_by_leaf: dict[str, list[tuple[int, int]]] = {}
    for row in direct_rows:
        p = integer(row["p"], "p")
        count = integer(row["cumulative_count"], "cumulative_count")
        direct_by_leaf.setdefault(row["leaf_id"], []).append((p, count))
    for values in direct_by_leaf.values():
        values.sort()
        if [count for _, count in values] != list(range(values[0][1], values[0][1] + len(values))):
            raise ValueError("direct cumulative counts are not consecutive")

    cert_rows = sorted(cert_rows, key=lambda row: integer(row["a"], "a"))
    cursor = DOMAIN_LO
    leaves: list[Leaf] = []
    direct_events: list[int] = []
    next_id = 0
    for row in cert_rows:
        lo = integer(row["a"], "a")
        hi = integer(row["b_exclusive"], "b_exclusive")
        if lo != cursor or hi <= lo:
            raise ValueError(f"terminal certificate coverage mismatch: {row}")
        cursor = hi
        disposition = row["disposition"]
        if disposition == "DIRECT_EVENT_LEAF":
            events = direct_by_leaf.get(row["certificate_id"], [])
            if not events:
                raise ValueError(f"direct leaf has no direct-event rows: {row}")
            current = lo
            prefix = integer(row["prefix_before"], "prefix_before")
            for p, cumulative in events:
                if not (lo <= p < hi):
                    raise ValueError(f"direct event outside leaf: {p}")
                if current < p:
                    leaves.append(Leaf(current, p, "analytic", next_id, prefix, 0, None, None, None, 0, 0))
                    next_id += 1
                leaves.append(Leaf(p, p + 1, f"direct {p}", next_id, cumulative - 1, 1, p, p, None, 0, 0))
                next_id += 1
                direct_events.append(p)
                current = p + 1
                prefix = cumulative
            if current < hi:
                leaves.append(Leaf(current, hi, "analytic", next_id, prefix, 0, None, None, None, 0, 0))
                next_id += 1
        elif disposition in {"ACCEPT_NEGATIVE_BLOCK", "ACCEPT_NEGATIVE_LEAF"}:
            prefix = integer(row["prefix_before"], "prefix_before")
            count = integer(row["pair_count"], "pair_count")
            L = integer(row["H_lower_num"], "H_lower_num")
            M = integer(row["slope_num"], "slope_num")
            emax = integer(row["envelope_max_num"], "envelope_max_num")
            leaves.append(Leaf(lo, hi, "analytic", next_id, prefix, count, None, None, emax, L, M))
            next_id += 1
        else:
            raise ValueError(f"unknown certificate disposition: {disposition}")
    if cursor != TARGET:
        raise ValueError(f"terminal coverage ends at {cursor}, expected {TARGET}")
    if len(direct_events) != 47:
        raise ValueError(f"expected 47 direct events, found {len(direct_events)}")
    return leaves, direct_events


def generate(repo: Path, check: bool = False) -> None:
    audit = repo / "audit" / "computational"
    out = repo / "generate" / "input"

    roots_rows = read_csv(audit / "data" / "enumeration" / "block_summaries.csv", BLOCK_HEADER)
    cert_rows = read_csv(audit / "data" / "block_certificate.csv", CERT_HEADER)
    refinement_rows = read_csv(audit / "data" / "refinements.csv", REFINEMENT_HEADER)
    direct_rows = read_csv(audit / "data" / "direct_event_intervals.csv", DIRECT_HEADER)
    validate_roots(roots_rows)
    validate_refinements(refinement_rows)
    leaves, direct_events = build_leaves(cert_rows, direct_rows)

    roots = [
        node_line(
            integer(row["block_id"], "block_id"),
            integer(row["a"], "a"),
            min(integer(row["b_exclusive"], "b_exclusive"), TARGET),
            "none",
        )
        for row in roots_rows
    ]
    leaves_nodes = [
        node_line(
            leaf.leaf_id,
            leaf.lo,
            leaf.hi,
            "some (LeafMode.direct %d)" % integer(leaf.mode.split()[1], "direct")
            if leaf.mode.startswith("direct ")
            else "some LeafMode.analytic",
        )
        for leaf in leaves
    ]
    analytic = [
        f"{{ nodeId := {leaf.leaf_id}, lo := {leaf.lo}, hi := {leaf.hi}, L := {leaf.L}, M := {leaf.M} }}"
        for leaf in leaves
        if leaf.mode == "analytic"
    ]
    direct = [f"{{ p := {p} }}" for p in direct_events]
    refinements = [
        "{ parentLo := %d, parentHi := %d, leftLo := %d, leftHi := %d, rightLo := %d, rightHi := %d }"
        % tuple(integer(row[key], key) for key in ("parent_a", "parent_b", "left_a", "left_b", "right_a", "right_b"))
        for row in refinement_rows
    ]

    block_text = """import Gap6.Definitions

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Gap6.Generated

open Gap6

"""
    block_text += emit_array("roots", "BlockNode", roots)
    block_text += "\n" + emit_array("leaves", "BlockNode", leaves_nodes)
    block_text += "\n" + emit_array("analyticLeaves", "AnalyticLeafData", analytic)
    block_text += "\n" + emit_array("directEvents", "DirectEventData", direct)
    block_text += "\n" + emit_array("refinementSteps", "RefinementStep", refinements)
    block_text += """
def blockData : BlockData :=
  { roots := roots
    leaves := leaves
    analytic := analyticLeaves
    direct := directEvents
    refinements := refinementSteps }

end Gap6.Generated
"""

    expected = [
        f"{{ lo := {leaf.lo}, hi := {leaf.hi}, prefixBefore := {leaf.prefix_before}, "
        f"eventCount := {leaf.event_count}, firstEvent := {option_nat(leaf.first_event)}, "
        f"lastEvent := {option_nat(leaf.last_event)}, emax := {option_int(leaf.emax)} }}"
        for leaf in leaves
    ]
    expected_text = """import Gap6.Definitions

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Gap6.Generated

open Gap6

"""
    expected_text += emit_array("expectedLeaves", "PrefixLeafResult", expected)
    expected_text += """
def expectedPrefixResult : PrefixResult :=
  { leaves := expectedLeaves
    prefixBeforeCandidate := 1416008995
    candidateCount := 1416008996
    previousEvent := 349018493563
    candidateEvent := 349018493647 }

end Gap6.Generated
"""

    outputs = {
        out / "BlockData.lean": block_text,
        out / "PrefixExpected.lean": expected_text,
    }
    if check:
        stale = [str(path) for path, content in outputs.items()
                 if not path.is_file() or path.read_text(encoding="utf-8") != content]
        if stale:
            raise SystemExit("generated seed data differs: " + ", ".join(stale))
        print(f"PASS: deterministic formal seed generation (roots={len(roots)} leaves={len(leaves)} analytic={len(analytic)} direct={len(direct)} refinements={len(refinements)})")
        return
    out.mkdir(parents=True, exist_ok=True)
    for path, content in outputs.items():
        path.write_text(content, encoding="utf-8", newline="\n")
    print(f"generated roots={len(roots)} leaves={len(leaves)} analytic={len(analytic)} direct={len(direct)} refinements={len(refinements)}")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--check", action="store_true", help="compare generated seed bytes without writing")
    args = parser.parse_args()
    generate(args.repo.resolve(), check=args.check)


if __name__ == "__main__":
    main()
