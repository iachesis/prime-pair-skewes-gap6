#!/usr/bin/env python3
"""Generate and validate the W=2^34 production shards.

The BlockData/PrefixExpected sources and coarse summaries are
untrusted seed data.  This generator performs parsing, partition/endpoint
validation and local-prefix transformation only.  It never enumerates primes
and never invokes Lean or a native checker.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path

from generate_chunks import mode_expr, parse_generated, parse_roots


S = 349_018_493_647
W = 2**34
DOMAIN_LO = 2
PHYSICAL_SPAN = 2**28
DEFAULT_TARGETS = (19, 20)
ALL_CHUNKS = tuple(range(21))

REFINEMENT_RE = re.compile(
    r"parentLo := (\d+), parentHi := (\d+), leftLo := (\d+), "
    r"leftHi := (\d+), rightLo := (\d+), rightHi := (\d+)"
)


def parse_final_refinement(repo: Path) -> tuple[int, int, int, int, int, int]:
    path = repo / "generate/input/BlockData.lean"
    text = path.read_text(encoding="utf-8")
    try:
        section = text[text.index("def refinementSteps"):]
    except ValueError as exc:
        raise ValueError("retained BlockData has no refinementSteps definition") from exc
    rows = [tuple(map(int, row)) for row in REFINEMENT_RE.findall(section)]
    expected = (349_016_424_450, S + 1, 349_016_424_450, S, S, S + 1)
    if expected not in rows:
        raise ValueError(f"missing final direct refinement {expected}")
    return expected


def validate_global(
    leaves: list[tuple[int, int, int, str]],
    analytic: dict[tuple[int, int], tuple[int, int, int]],
    expected: list[tuple[int, int, int, int, str, str, str]],
    roots: list[dict[str, str]],
) -> None:
    if not leaves or len(leaves) != len(expected):
        raise ValueError("retained leaf/expected cardinalities disagree")
    cursor = DOMAIN_LO
    for index, (old_id, lo, hi, mode) in enumerate(leaves):
        if old_id != index or lo != cursor or hi <= lo:
            raise ValueError(f"retained leaf partition invalid at index {index}")
        if mode == "some LeafMode.analytic":
            row = analytic.get((lo, hi))
            if row is None or row[0] != old_id:
                raise ValueError(f"analytic row mismatch for leaf {old_id}")
        elif mode.startswith("some (LeafMode.direct "):
            match = re.fullmatch(r"some \(LeafMode\.direct (\d+)\)", mode)
            if match is None or hi != lo + 1 or int(match.group(1)) != lo:
                raise ValueError(f"invalid retained direct leaf {old_id}")
        else:
            raise ValueError(f"unexpected retained leaf mode {mode}")
        exp = expected[index]
        if exp[:2] != (lo, hi):
            raise ValueError(f"expected row mismatch at leaf {old_id}")
        cursor = hi
    if cursor != S:
        raise ValueError(f"retained leaves end at {cursor}, expected {S}")

    root_cursor = DOMAIN_LO
    for index, row in enumerate(roots):
        lo = int(row["a"])
        hi = int(row["b_exclusive"])
        if lo != root_cursor or hi <= lo or int(row["block_id"]) != index:
            raise ValueError(f"coarse partition invalid at block {index}")
        root_cursor = hi
    if root_cursor != S + 1:
        raise ValueError(f"coarse roots end at {root_cursor}, expected {S + 1}")


def chunk_text(
    chunk_id: int,
    owned_lo: int,
    owned_hi: int,
    prior_hi: int,
    scan_hi: int,
    leaves: list[tuple[int, int, int, str]],
    analytic: dict[tuple[int, int], tuple[int, int, int]],
    expected: list[tuple[int, int, int, int, str, str, str]],
    expected_count: int,
    previous_event: int,
    last_event: int,
    namespace: str,
) -> str:
    generated_namespace = f"{namespace}.Generated"
    leaf_lines: list[str] = []
    analytic_lines: list[str] = []
    expected_lines: list[str] = []
    analytic_index = 0
    for local_id, (_old_id, lo, hi, mode) in enumerate(leaves):
        leaf_lines.append(
            f"{{ id := {local_id}, parent := none, lo := {lo}, hi := {hi}, "
            f"mode := {mode_expr(mode)} }}"
        )
        if mode == "some LeafMode.analytic":
            _node_id, L, M = analytic[(lo, hi)]
            analytic_lines.append(
                f"{{ nodeId := {local_id}, lo := {lo}, hi := {hi}, L := {L}, M := {M} }}"
            )
            analytic_index += 1
        _old_lo, _old_hi, prefix, count, first, last, emax = expected[local_id]
        # The retained source spells Int values with Mathlib's `ℤ` notation.
        # Production data imports only the Mathlib-free execution Types module,
        # so normalize that notation at the source boundary.
        emax = emax.replace("ℤ", "Int")
        expected_lines.append(
            f"{{ lo := {lo}, hi := {hi}, prefixBefore := {prefix}, "
            f"eventCount := {count}, firstEvent := {first}, lastEvent := {last}, "
            f"emax := {emax} }}"
        )

    def array(name: str, typ: str, rows: list[str]) -> str:
        body = ",\n    ".join(rows)
        return f"def {name} : Array {typ} :=\n  #[{body}]\n"

    return f'''import Gap6.Execution.ChunkData

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace {generated_namespace}

open Gap6
open Gap6.Chunked

{array(f"chunk{chunk_id}Leaves", "BlockNode", leaf_lines)}
{array(f"chunk{chunk_id}Analytic", "AnalyticLeafData", analytic_lines)}
{array(f"chunk{chunk_id}Expected", "PrefixLeafResult", expected_lines)}

def chunk{chunk_id} : ChunkData :=
  {{ id := {chunk_id}
    ownedLo := {owned_lo}
    ownedHi := {owned_hi}
    priorHi := {prior_hi}
    scanHi := {scan_hi}
    leaves := chunk{chunk_id}Leaves
    analytic := chunk{chunk_id}Analytic
    expected := chunk{chunk_id}Expected
    expectedEventCount := {expected_count}
    expectedPreviousEvent := some {previous_event}
    expectedLastEvent := some {last_event} }}

end {generated_namespace}
'''


def check_text(chunk_id: int, namespace: str) -> str:
    generated_namespace = f"{namespace}.Generated"
    r1_comment = {
        19: "/-! The W=2^34 Chunk19 production equality. The Unit argument keeps\n"
            "    the closed scan behind the theorem-side native check. -/\n\n",
        20: "/-! The W=2^34 Chunk20 production equality covers the final\n"
            "    partial chunk ending at the candidate. -/\n\n",
    }
    comment = r1_comment.get(chunk_id, "") if namespace == "Gap6.Execution.R1Prod" else ""
    return f'''import Gap6.Execution.Kernel
import {generated_namespace}.Chunk{chunk_id}

namespace {namespace}

open Gap6.Chunked

{comment}@[noinline] def chunk{chunk_id}Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk{chunk_id}

theorem chunk{chunk_id}_production_check : chunk{chunk_id}Check () = true := by
  native_decide

#print axioms chunk{chunk_id}_production_check

end {namespace}
'''


def parse_targets(spec: str) -> tuple[int, ...]:
    values: list[int] = []
    for part in spec.split(","):
        part = part.strip()
        if not part:
            continue
        if "-" in part:
            first, last = part.split("-", 1)
            values.extend(range(int(first), int(last) + 1))
        else:
            values.append(int(part))
    targets = tuple(values)
    if not targets or len(set(targets)) != len(targets):
        raise ValueError(f"invalid target specification: {spec!r}")
    if any(chunk_id not in ALL_CHUNKS for chunk_id in targets):
        raise ValueError(f"target outside 0..20: {spec!r}")
    if targets != tuple(sorted(targets)):
        raise ValueError(f"targets must be in ascending order: {spec!r}")
    return targets


def chunk_partition(chunk_id: int) -> tuple[int, int, int, int, int, int, int]:
    owned_lo = DOMAIN_LO + chunk_id * W
    owned_hi = min(S + 1, DOMAIN_LO + (chunk_id + 1) * W)
    prior_hi = min(S, owned_hi)
    scan_hi = owned_hi + 6
    full_spans, remainder = divmod(owned_hi - owned_lo, PHYSICAL_SPAN)
    calls = (scan_hi - owned_lo + PHYSICAL_SPAN - 1) // PHYSICAL_SPAN
    return owned_lo, owned_hi, prior_hi, scan_hi, full_spans, remainder, calls


def validate_partition() -> None:
    cursor = DOMAIN_LO
    for chunk_id in ALL_CHUNKS:
        owned_lo, owned_hi, prior_hi, scan_hi, full_spans, remainder, calls = \
            chunk_partition(chunk_id)
        if owned_lo != cursor or owned_hi <= owned_lo:
            raise ValueError(f"chunk {chunk_id}: non-contiguous owned interval")
        if prior_hi != min(S, owned_hi) or scan_hi != owned_hi + 6:
            raise ValueError(f"chunk {chunk_id}: endpoint recurrence invalid")
        if (owned_lo - DOMAIN_LO) % PHYSICAL_SPAN != 0:
            raise ValueError(f"chunk {chunk_id}: owned start is not physical-aligned")
        expected_layout = (64, 0, 65) if chunk_id < 20 else (20, 52400846, 21)
        if (full_spans, remainder, calls) != expected_layout:
            raise ValueError(
                f"chunk {chunk_id}: physical layout "
                f"{(full_spans, remainder, calls)} != {expected_layout}"
            )
        if scan_hi > S + 7:
            raise ValueError(f"chunk {chunk_id}: scan halo exceeds candidate domain")
        cursor = owned_hi
    if cursor != S + 1:
        raise ValueError(f"owned partition ends at {cursor}, expected {S + 1}")


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def generate(
    repo: Path,
    out_dir: Path,
    targets: tuple[int, ...],
    namespace: str,
    check_dir: Path | None,
    manifest_path: Path | None,
) -> None:
    leaves, analytic, all_expected = parse_generated(repo)
    roots = parse_roots(repo)
    validate_global(leaves, analytic, all_expected, roots)
    parse_final_refinement(repo)
    validate_partition()
    out_dir.mkdir(parents=True, exist_ok=True)

    expected_by_range = {(row[0], row[1]): row for row in all_expected}
    manifest_chunks: list[dict[str, object]] = []
    for chunk_id in ALL_CHUNKS:
        owned_lo, owned_hi, prior_hi, scan_hi, full_spans, remainder, calls = \
            chunk_partition(chunk_id)

        selected = [row for row in leaves if owned_lo <= row[1] < prior_hi]
        if not selected or selected[0][1] != owned_lo:
            raise ValueError(f"chunk {chunk_id}: missing fine-leaf start")
        cursor = owned_lo
        for _old_id, lo, hi, mode in selected:
            if lo != cursor or hi <= lo:
                raise ValueError(f"chunk {chunk_id}: invalid fine-leaf partition")
            if mode == "some LeafMode.analytic":
                pass
            elif mode.startswith("some (LeafMode.direct "):
                match = re.fullmatch(r"some \(LeafMode\.direct (\d+)\)", mode)
                if match is None or hi != lo + 1 or int(match.group(1)) != lo:
                    raise ValueError(f"chunk {chunk_id}: invalid direct fine leaf")
            else:
                raise ValueError(f"chunk {chunk_id}: unexpected fine leaf mode {mode}")
            cursor = hi
        if cursor != prior_hi:
            raise ValueError(f"chunk {chunk_id}: fine leaves end at {cursor}, expected {prior_hi}")

        selected_expected = [expected_by_range[(lo, hi)] for _id, lo, hi, _mode in selected]
        base_prefix = selected_expected[0][2]
        local_expected = [
            (lo, hi, prefix - base_prefix, count, first, last, emax)
            for lo, hi, prefix, count, first, last, emax in selected_expected
        ]
        if local_expected[0][2] != 0:
            raise ValueError(f"chunk {chunk_id}: local prefix does not start at zero")
        running = 0
        for row in local_expected:
            if row[2] != running:
                raise ValueError(f"chunk {chunk_id}: local prefix/count mismatch")
            running += row[3]

        root_rows = [row for row in roots if owned_lo <= int(row["a"]) < owned_hi]
        if not root_rows or int(root_rows[0]["a"]) != owned_lo:
            raise ValueError(f"chunk {chunk_id}: missing coarse start")
        root_cursor = owned_lo
        for row in root_rows:
            lo = int(row["a"])
            hi = int(row["b_exclusive"])
            if lo != root_cursor or hi <= lo:
                raise ValueError(f"chunk {chunk_id}: invalid coarse partition")
            root_cursor = hi
        if root_cursor != owned_hi:
            raise ValueError(f"chunk {chunk_id}: coarse end {root_cursor}, expected {owned_hi}")
        if int(root_rows[0]["prefix_before"]) != base_prefix:
            raise ValueError(f"chunk {chunk_id}: coarse/fine prefix mismatch")
        expected_count = sum(int(row["pair_count"]) for row in root_rows)
        if running != expected_count - (1 if chunk_id == 20 else 0):
            raise ValueError(f"chunk {chunk_id}: fine/coarse event totals disagree")
        previous_event = int(root_rows[-1]["second_last_pair"])
        last_event = int(root_rows[-1]["last_pair"])
        if chunk_id == 20:
            if last_event != S:
                raise ValueError(f"chunk 20: coarse last event {last_event}, expected {S}")
            selected.append((len(leaves), S, S + 1, f"some (LeafMode.direct {S})"))
            local_expected.append(
                (S, S + 1, expected_count - 1, 1, f"some {S}", f"some {S}", "none")
            )
        if len(selected) != len(local_expected):
            raise ValueError(f"chunk {chunk_id}: generated leaf/result cardinalities disagree")

        destination: Path | None = None
        if chunk_id in targets:
            destination = out_dir / f"Chunk{chunk_id}.lean"
            destination.write_text(
                chunk_text(
                    chunk_id,
                    owned_lo,
                    owned_hi,
                    prior_hi,
                    scan_hi,
                    selected,
                    analytic,
                    local_expected,
                    expected_count,
                    previous_event,
                    last_event,
                    namespace,
                ),
                encoding="utf-8",
                newline="\n",
            )
            if check_dir is not None:
                check_dir.mkdir(parents=True, exist_ok=True)
                (check_dir / f"Chunk{chunk_id}Check.lean").write_text(
                    check_text(chunk_id, namespace), encoding="utf-8", newline="\n"
                )
        print(
            f"chunk={chunk_id} generated={chunk_id in targets} leaves={len(selected)} "
            f"analytic={sum(mode == 'some LeafMode.analytic' for _, _, _, mode in selected)} "
            f"owned=[{owned_lo},{owned_hi}) priorHi={prior_hi} scanHi={scan_hi} "
            f"physical_full={full_spans} physical_remainder={remainder} "
            f"runSegments_calls={calls} eventCount={expected_count} "
            f"previous={previous_event} last={last_event}"
        )
        if destination is None:
            if chunk_id in (19, 20):
                accepted = repo / f"lean/Gap6/Execution/R1Prod/Generated/Chunk{chunk_id}.lean"
                source_hash = sha256(accepted)
                source_path = str(accepted.relative_to(repo))
            else:
                source_hash = None
                source_path = None
        else:
            source_hash = sha256(destination)
            source_path = (
                "lean/"
                f"{namespace.replace('.', '/')}/Generated/Chunk{chunk_id}.lean"
            )
        if chunk_id in targets and check_dir is not None:
            check_file = check_dir / f"Chunk{chunk_id}Check.lean"
            check_hash = sha256(check_file)
            check_path = (
                "lean/"
                f"{namespace.replace('.', '/')}/Chunk{chunk_id}Check.lean"
            )
        elif chunk_id in (19, 20):
            check_file = repo / f"lean/Gap6/Execution/R1Prod/Chunk{chunk_id}Check.lean"
            check_hash = sha256(check_file)
            check_path = str(check_file.relative_to(repo))
        else:
            check_hash = None
            check_path = None
        manifest_chunks.append(
            {
                "chunk": chunk_id,
                "owned_interval": [owned_lo, owned_hi],
                "prior_hi": prior_hi,
                "scan_hi": scan_hi,
                "physical_full_spans": full_spans,
                "physical_remainder": remainder,
                "runSegments_calls": calls,
                "leaf_count": len(selected),
                "analytic_leaf_count": sum(
                    mode == "some LeafMode.analytic" for _, _, _, mode in selected
                ),
                "expected_event_count": expected_count,
                "expected_previous_event": previous_event,
                "expected_last_event": last_event,
                "source_path": source_path,
                "source_sha256": source_hash,
                "check_path": check_path,
                "check_sha256": check_hash,
                "generated": chunk_id in targets,
            }
        )

    if manifest_path is not None:
        manifest_path.parent.mkdir(parents=True, exist_ok=True)
        manifest_path.write_text(
            json.dumps(
                {
                    "generator": "generate/generate_production.py",
                    "namespace": namespace,
                    "domain_lo": DOMAIN_LO,
                    "candidate": S,
                    "logical_width": W,
                    "physical_span": PHYSICAL_SPAN,
                    "targets": list(targets),
                    "chunks": manifest_chunks,
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
            newline="\n",
        )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path(
            Path(__file__).resolve().parents[1] / "lean/Gap6/Execution/R1Prod/Generated"
        ),
    )
    parser.add_argument("--targets", default="19,20")
    parser.add_argument("--namespace", default="Gap6.Execution.R1Prod")
    parser.add_argument("--check-dir", type=Path)
    parser.add_argument("--manifest", type=Path)
    args = parser.parse_args()
    generate(
        args.repo.resolve(),
        args.out_dir.resolve(),
        parse_targets(args.targets),
        args.namespace,
        args.check_dir.resolve() if args.check_dir else None,
        args.manifest.resolve() if args.manifest else None,
    )


if __name__ == "__main__":
    main()
