#!/usr/bin/env python3
"""Float-free structural and exact-arithmetic check of prior-event coverage."""

from __future__ import annotations

import csv
import json
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
EXECUTION = ROOT / "audit" / "computational"
EVIDENCE = EXECUTION / "data"
ENUMERATION = EVIDENCE / "enumeration"

Q = 1 << 64
SAMPLE_COUNT = 33
DIRECT_LIMIT = 64
DECIMAL = re.compile(r"-?(0|[1-9][0-9]*)\Z")

BLOCK_FIELDS = [
    "block_id",
    "a",
    "b_exclusive",
    "prefix_before",
    "pair_count",
    "first_pair",
    "second_last_pair",
    "last_pair",
    "slope_num",
    "slope_den",
    "envelope_max_num",
    "argmax_p",
]

CERTIFICATE_FIELDS = [
    "certificate_id",
    "parent_id",
    "depth",
    "source_coarse_block_id",
    "a",
    "b_exclusive",
    "prefix_before",
    "pair_count",
    "slope_num",
    "slope_den",
    "slope_validated",
    "H_lower_num",
    "H_lower_den",
    "envelope_max_num",
    "argmax_p",
    "combined_num",
    "disposition",
]

REFINEMENT_FIELDS = [
    "parent_id",
    "parent_a",
    "parent_b",
    "parent_prefix_before",
    "parent_pair_count",
    "left_child_id",
    "left_a",
    "left_b",
    "left_prefix_before",
    "left_pair_count",
    "right_child_id",
    "right_a",
    "right_b",
    "right_prefix_before",
    "right_pair_count",
    "reason",
]

DIRECT_FIELDS = [
    "leaf_id",
    "p",
    "cumulative_count",
    "arb_precision_bits",
    "li2_lower_num",
    "li2_lower_exp",
    "li2_upper_num",
    "li2_upper_exp",
    "D_lower_num",
    "D_lower_exp",
    "D_upper_num",
    "D_upper_exp",
    "mpfr_overlap",
    "status",
]

SLOPE_FIELDS = [
    "validation_id",
    "kind",
    "source_coarse_block_id",
    "a",
    "b_exclusive",
    "stored_slope_num",
    "slope_den",
    "arb_derivative_lower_num",
    "arb_derivative_lower_exp",
    "stored_contained",
    "used_for_certificate",
]

CROSSCHECK_FIELDS = [
    "sample_id",
    "kind",
    "source_coarse_block_id",
    "x",
    "arb_lower_num",
    "arb_lower_exp",
    "arb_upper_num",
    "arb_upper_exp",
    "mpfr_lower_num",
    "mpfr_lower_exp",
    "mpfr_upper_num",
    "mpfr_upper_exp",
    "overlap",
    "status",
]


class ValidationError(AssertionError):
    pass


def fail(message: str) -> None:
    raise ValidationError(message)


def exact_int(value: object, label: str) -> int:
    if not isinstance(value, str) or DECIMAL.fullmatch(value) is None:
        fail(f"{label} is not a canonical decimal integer string")
    if value == "-0":
        fail(f"{label} has a negative zero")
    return int(value, 10)


def csv_rows(path: Path, fields: list[str]) -> list[dict[str, str]]:
    try:
        with path.open(newline="", encoding="utf-8") as handle:
            reader = csv.DictReader(handle)
            if reader.fieldnames != fields:
                fail(f"{path.name} schema mismatch: {reader.fieldnames!r}")
            rows = list(reader)
    except FileNotFoundError:
        fail(f"missing E3 output: {path}")
    for index, row in enumerate(rows):
        if None in row or any(value is None for value in row.values()):
            fail(f"{path.name} row {index} has a null or extra field")
    return rows


def optional_int(value: str, label: str) -> int | None:
    if value == "":
        return None
    return exact_int(value, label)


def dyadic_fraction(numerator: str, exponent: str) -> Fraction:
    num = exact_int(numerator, "dyadic numerator")
    exp = exact_int(exponent, "dyadic exponent")
    if num == 0:
        return Fraction(0)
    if exp >= 0:
        return Fraction(num * (1 << exp))
    return Fraction(num, 1 << (-exp))


def interval_from_fields(
    row: dict[str, str],
    lower_num: str,
    lower_exp: str,
    upper_num: str,
    upper_exp: str,
) -> tuple[Fraction, Fraction]:
    lower = dyadic_fraction(row[lower_num], row[lower_exp])
    upper = dyadic_fraction(row[upper_num], row[upper_exp])
    if lower > upper:
        fail("dyadic interval is inverted")
    return lower, upper


def interval_from_crosscheck(row: dict[str, str], prefix: str) -> tuple[Fraction, Fraction]:
    return interval_from_fields(
        row,
        f"{prefix}_lower_num",
        f"{prefix}_lower_exp",
        f"{prefix}_upper_num",
        f"{prefix}_upper_exp",
    )


def interval_overlap(left: tuple[Fraction, Fraction], right: tuple[Fraction, Fraction]) -> bool:
    return left[0] <= right[1] and right[0] <= left[1]


def fnv1a64(data: bytes) -> str:
    value = 1469598103934665603
    for byte in data:
        value ^= byte
        value = (value * 1099511628211) & ((1 << 64) - 1)
    return str(value)


def run_validator(path: Path) -> None:
    result = subprocess.run(
        [sys.executable, str(path)],
        cwd=ROOT,
        text=True,
        capture_output=True,
        check=False,
    )
    if result.returncode != 0:
        fail(f"accepted validator failed: {path.name}: {result.stdout}{result.stderr}")


def validate_e1_and_e2() -> tuple[dict[str, object], list[dict[str, str]]]:
    run_validator(EXECUTION / "verify" / "check_coefficient.py")
    run_validator(EXECUTION / "verify" / "check_enumeration.py")
    try:
        c6 = json.loads((EVIDENCE / "C6_CERTIFICATE.json").read_text(encoding="utf-8"))
        c6_cross = json.loads(
            (EVIDENCE / "C6_CROSSCHECK.json").read_text(encoding="utf-8")
        )
        boundary = json.loads(
            (ENUMERATION / "final_boundary.json").read_text(encoding="utf-8")
        )
    except (FileNotFoundError, json.JSONDecodeError) as error:
        fail(f"accepted JSON cannot be read: {error}")
    if c6.get("schema") != "audit-002-e1-c6-certificate-v1":
        fail("accepted E1 schema mismatch")
    if c6.get("status") != "PASS" or c6.get("normalization") != "C6 = 4 * Ctp":
        fail("accepted E1 is not PASS")
    if c6.get("width_le_2^-40") is not True:
        fail("accepted E1 width flag is not true")
    if c6_cross.get("status") != "PASS":
        fail("accepted E1 MPFR cross-check is not PASS")
    if boundary.get("status") != "PASS":
        fail("accepted E2 boundary is not PASS")
    blocks = csv_rows(ENUMERATION / "block_summaries.csv", BLOCK_FIELDS)
    return boundary, blocks


def validate_inputs(boundary: dict[str, object], blocks: list[dict[str, str]]) -> dict[str, object]:
    manifest = json.loads((EVIDENCE / "minimality_certificate.json").read_text(encoding="utf-8"))
    if manifest.get("schema") != "audit-002-e3-minimality-v1":
        fail("E3 manifest schema mismatch")
    if manifest.get("status") != "PASS":
        fail("E3 manifest is not PASS")
    if exact_int(manifest.get("Q"), "E3 Q") != Q:
        fail("E3 Q is not exactly 2^64")
    if exact_int(manifest.get("candidate_S"), "E3 candidate") != 349018493647:
        fail("E3 candidate identity mismatch")
    domain = manifest.get("minimality_domain")
    if not isinstance(domain, dict):
        fail("E3 minimality domain is not an object")
    if exact_int(domain.get("lower"), "E3 domain lower") != 2:
        fail("E3 domain lower mismatch")
    candidate = exact_int(manifest.get("candidate_S"), "E3 candidate")
    if exact_int(domain.get("upper_exclusive"), "E3 domain upper") != candidate:
        fail("E3 domain does not end before candidate")
    e2_total = exact_int(boundary.get("final_total_pair_count"), "E2 final total")
    if exact_int(manifest.get("e2_final_total_pair_count"), "manifest E2 total") != e2_total:
        fail("E3 manifest E2 total mismatch")
    if exact_int(manifest.get("prior_event_coverage_count"), "manifest prior count") != e2_total - 1:
        fail("E3 prior coverage is not E2 total minus one")
    c6 = json.loads((EVIDENCE / "C6_CERTIFICATE.json").read_text(encoding="utf-8"))
    c6_interval = c6.get("C6_enclosure")
    if not isinstance(c6_interval, dict):
        fail("accepted C6 enclosure is not an object")
    c6_lower = c6_interval.get("lower")
    if not isinstance(c6_lower, dict):
        fail("accepted C6 lower endpoint is not an object")
    if manifest.get("c6_lower_numerator") != c6_lower.get("numerator"):
        fail("E3 C6 lower numerator differs from E1")
    if exact_int(manifest.get("c6_lower_exponent2"), "manifest C6 exponent") != exact_int(
        c6_lower.get("exponent2"), "E1 C6 exponent"
    ):
        fail("E3 C6 lower exponent differs from E1")
    c6_bytes = (EVIDENCE / "C6_CERTIFICATE.json").read_bytes()
    if manifest.get("c6_certificate_fnv1a64") != fnv1a64(c6_bytes):
        fail("E3 C6 certificate identity hash mismatch")
    if manifest.get("c6_certificate_fnv1a64") != boundary["source_parameter_identity"]["c6_certificate_fnv1a64"]:
        fail("E3 C6 identity differs from accepted E2 boundary")
    if manifest.get("e2_source_fnv1a64") != boundary["source_parameter_identity"]["enumerator_source_fnv1a64"]:
        fail("E3 E2 source identity mismatch")
    if manifest.get("e2_parameter_fnv1a64") != boundary["source_parameter_identity"]["execution_parameters_fnv1a64"]:
        fail("E3 parameter identity mismatch")
    if manifest.get("e2_tool_versions_fnv1a64") != boundary["source_parameter_identity"]["tool_versions_fnv1a64"]:
        fail("E3 tool identity mismatch")
    if manifest.get("dependency_identity") != boundary["source_parameter_identity"]["dependency_identity"]:
        fail("E3 dependency identity mismatch")
    if manifest.get("candidate_excluded") is not True:
        fail("candidate exclusion flag is not true")
    for field in ("candidate_sign_evaluated", "e4_performed", "e5_performed", "historical_inputs_read"):
        if manifest.get(field) is not False:
            fail(f"E3 forbidden-operation flag {field} is not false")
    if exact_int(manifest.get("unresolved_count"), "manifest unresolved count") != 0:
        fail("E3 manifest reports unresolved work")
    if len(blocks) == 0:
        fail("accepted E2 block list is empty")
    return manifest


def validate_certificate_ranges(
    cert_rows: list[dict[str, str]],
    blocks: list[dict[str, str]],
    candidate: int,
    e2_total: int,
) -> tuple[dict[str, dict[str, str]], int, int]:
    if not cert_rows:
        fail("block certificate is empty")
    cert_by_id: dict[str, dict[str, str]] = {}
    ordered: list[tuple[int, int, str, dict[str, str]]] = []
    source_counts = [0] * len(blocks)
    source_ranges: list[list[tuple[int, int]]] = [[] for _ in blocks]
    prefix = 0
    analytic_events = 0
    direct_leaf_count = 0
    allowed = {"ACCEPT_NEGATIVE_BLOCK", "ACCEPT_NEGATIVE_LEAF", "DIRECT_EVENT_LEAF"}
    for index, row in enumerate(cert_rows):
        certificate_id = row["certificate_id"]
        if certificate_id in cert_by_id:
            fail(f"duplicate certificate id {certificate_id}")
        cert_by_id[certificate_id] = row
        a = exact_int(row["a"], f"certificate {index} a")
        b = exact_int(row["b_exclusive"], f"certificate {index} b")
        source = exact_int(row["source_coarse_block_id"], f"certificate {index} source")
        observed_prefix = exact_int(row["prefix_before"], f"certificate {index} prefix")
        count = exact_int(row["pair_count"], f"certificate {index} count")
        if a >= b or b > candidate or a < 2:
            fail(f"certificate {certificate_id} escapes [2,S)")
        if source < 0 or source >= len(blocks):
            fail(f"certificate {certificate_id} has invalid source block")
        source_a = exact_int(blocks[source]["a"], "E2 source a")
        source_b = exact_int(blocks[source]["b_exclusive"], "E2 source b")
        if not (source_a <= a < b <= source_b):
            fail(f"certificate {certificate_id} is not nested in its source coarse block")
        disposition = row["disposition"]
        if disposition not in allowed:
            fail(f"certificate {certificate_id} has forbidden disposition {disposition}")
        if disposition == "DIRECT_EVENT_LEAF":
            direct_leaf_count += 1
        else:
            analytic_events += count
        source_counts[source] += count
        source_ranges[source].append((a, b))
        prefix += count
        ordered.append((a, b, certificate_id, row))
        l_num = exact_int(row["H_lower_num"], f"certificate {index} H lower")
        l_den = exact_int(row["H_lower_den"], f"certificate {index} H denominator")
        if l_den != Q:
            fail(f"certificate {certificate_id} H denominator is not Q")
        slope_den = exact_int(row["slope_den"], f"certificate {index} slope denominator")
        if slope_den != Q:
            fail(f"certificate {certificate_id} slope denominator is not Q")
        envelope = exact_int(row["envelope_max_num"], f"certificate {index} Emax")
        expected_combined = Q * observed_prefix - l_num + envelope
        if exact_int(row["combined_num"], f"certificate {index} combined") != expected_combined:
            fail(f"certificate {certificate_id} combined integer is inconsistent")
        argmax = optional_int(row["argmax_p"], f"certificate {index} argmax")
        if count == 0:
            if argmax is not None or envelope != 0:
                fail(f"empty certificate {certificate_id} has event envelope data")
        else:
            if argmax is None or not (a <= argmax < b and argmax < candidate):
                fail(f"certificate {certificate_id} argmax is outside its range")
        if disposition in {"ACCEPT_NEGATIVE_BLOCK", "ACCEPT_NEGATIVE_LEAF"}:
            if expected_combined >= 0:
                fail(f"accepted analytic certificate {certificate_id} is not strictly negative")
    if prefix != e2_total - 1:
        fail("terminal certificate event count is not E2 total minus one")
    ordered.sort(key=lambda item: (item[0], item[1], item[2]))
    if ordered[0][0] != 2:
        fail("terminal certificate domain does not start at 2")
    previous_b = 2
    previous_prefix = 0
    for a, b, certificate_id, row in ordered:
        if a != previous_b:
            fail(f"terminal certificate gap or overlap before {certificate_id}")
        if exact_int(row["prefix_before"], f"{certificate_id} prefix") != previous_prefix:
            fail(f"terminal certificate sorted prefix mismatch at {certificate_id}")
        previous_b = b
        previous_prefix += exact_int(row["pair_count"], f"{certificate_id} count")
    if previous_b != candidate or previous_prefix != e2_total - 1:
        fail("terminal certificate domain does not end exactly before candidate")
    for source, block in enumerate(blocks):
        expected = exact_int(block["pair_count"], f"E2 block {source} count")
        if source == len(blocks) - 1:
            expected -= 1
        if source_counts[source] != expected:
            fail(f"source coarse block {source} count is not candidate-excluded E2 count")
        source_ranges[source].sort()
        source_a = exact_int(block["a"], f"E2 block {source} a")
        source_b = exact_int(block["b_exclusive"], f"E2 block {source} b")
        if source == len(blocks) - 1:
            source_b = candidate
        cursor = source_a
        for a, b in source_ranges[source]:
            if a != cursor:
                fail(f"source coarse block {source} has a certificate gap or overlap")
            cursor = b
        if cursor != source_b:
            fail(f"source coarse block {source} certificate range is incomplete")
    return cert_by_id, analytic_events, direct_leaf_count


def validate_refinement_tree(
    cert_by_id: dict[str, dict[str, str]],
    refinement_rows: list[dict[str, str]],
    blocks: list[dict[str, str]],
    candidate: int,
) -> int:
    if not refinement_rows:
        fail("refinement ledger is empty; candidate clip is missing")
    parent_rows: dict[str, dict[str, str]] = {}
    child_ids: set[str] = set()
    node_specs: dict[str, tuple[int, int, int, int, int]] = {}
    node_parent: dict[str, str] = {}
    candidate_clip = 0

    for source, block in enumerate(blocks):
        node_id = (
            f"coarse-{source}-clip" if source == len(blocks) - 1 else f"coarse-{source}"
        )
        source_a = exact_int(block["a"], "root a")
        source_b = exact_int(block["b_exclusive"], "root b")
        source_count = exact_int(block["pair_count"], "root count")
        if source == len(blocks) - 1:
            source_b = candidate
            source_count -= 1
        node_specs[node_id] = (
            source_a,
            source_b,
            exact_int(block["prefix_before"], "root prefix"),
            source_count,
            0,
        )
        node_parent[node_id] = (
            f"coarse-{len(blocks) - 1}" if source == len(blocks) - 1 else "ROOT"
        )

    def set_node_spec(
        node_id: str,
        spec: tuple[int, int, int, int, int],
        parent_id: str | None = None,
    ) -> None:
        prior = node_specs.get(node_id)
        if prior is not None and prior != spec:
            fail(f"refinement node {node_id} has inconsistent metadata")
        node_specs[node_id] = spec
        if parent_id is not None:
            prior_parent = node_parent.get(node_id)
            if prior_parent is not None and prior_parent != parent_id:
                fail(f"refinement node {node_id} has multiple parents")
            node_parent[node_id] = parent_id

    for index, row in enumerate(refinement_rows):
        parent_id = row["parent_id"]
        if parent_id in parent_rows:
            fail(f"duplicate refinement parent {parent_id}")
        parent_rows[parent_id] = row
        parent_a = exact_int(row["parent_a"], f"refinement {index} parent a")
        parent_b = exact_int(row["parent_b"], f"refinement {index} parent b")
        parent_prefix = exact_int(row["parent_prefix_before"], f"refinement {index} parent prefix")
        parent_count = exact_int(row["parent_pair_count"], f"refinement {index} parent count")
        left_id = row["left_child_id"]
        right_id = row["right_child_id"]
        if left_id in child_ids or right_id in child_ids:
            fail(f"duplicate refinement child id at {parent_id}")
        child_ids.update((left_id, right_id))
        left_a = exact_int(row["left_a"], f"refinement {index} left a")
        left_b = exact_int(row["left_b"], f"refinement {index} left b")
        left_prefix = exact_int(row["left_prefix_before"], f"refinement {index} left prefix")
        left_count = exact_int(row["left_pair_count"], f"refinement {index} left count")
        right_a = exact_int(row["right_a"], f"refinement {index} right a")
        right_b = exact_int(row["right_b"], f"refinement {index} right b")
        right_prefix = exact_int(row["right_prefix_before"], f"refinement {index} right prefix")
        right_count = exact_int(row["right_pair_count"], f"refinement {index} right count")
        if not (parent_a < parent_b and parent_a <= left_a < left_b <= parent_b):
            fail(f"refinement {parent_id} left child is not nested")
        if not (parent_a <= right_a < right_b <= parent_b):
            fail(f"refinement {parent_id} right child is not nested")
        if left_b != right_a or left_a != parent_a or right_b != parent_b:
            fail(f"refinement {parent_id} children are not adjacent")
        if left_count + right_count != parent_count:
            fail(f"refinement {parent_id} child counts do not sum to parent")
        if left_prefix != parent_prefix or right_prefix != parent_prefix + left_count:
            fail(f"refinement {parent_id} prefix recurrence failed")
        if right_id == "CANDIDATE_EXCLUDED":
            candidate_clip += 1
            if not (
                parent_id == f"coarse-{len(blocks) - 1}"
                and left_id == f"coarse-{len(blocks) - 1}-clip"
                and left_b == candidate
                and right_a == candidate
                and right_b == candidate + 1
                and right_count == 1
                and "candidate-exclusion" in row["reason"]
            ):
                fail("candidate-exclusion ledger row is not exact")
            set_node_spec(
                left_id,
                (left_a, left_b, left_prefix, left_count, 0),
                parent_id,
            )
        else:
            mid = parent_a + (parent_b - parent_a) // 2
            if left_b != mid:
                fail(f"refinement {parent_id} does not use the deterministic midpoint")
            if not row["reason"]:
                fail(f"refinement {parent_id} has no reason")
            if right_a >= candidate:
                fail(f"refinement {parent_id} reaches the candidate")
            parent_spec = node_specs.get(parent_id)
            parent_depth_value = 0 if parent_spec is None else parent_spec[4]
            set_node_spec(
                left_id,
                (left_a, left_b, left_prefix, left_count, parent_depth_value + 1),
                parent_id,
            )
            set_node_spec(
                right_id,
                (right_a, right_b, right_prefix, right_count, parent_depth_value + 1),
                parent_id,
            )
        if parent_id != f"coarse-{len(blocks) - 1}":
            parent_prior = node_specs.get(parent_id)
            if parent_prior is not None and parent_prior[:4] != (
                parent_a,
                parent_b,
                parent_prefix,
                parent_count,
            ):
                fail(f"refinement parent metadata differs at {parent_id}")
            if parent_prior is None and right_id != "CANDIDATE_EXCLUDED":
                set_node_spec(parent_id, (parent_a, parent_b, parent_prefix, parent_count, 0))
    if candidate_clip != 1:
        fail(f"expected exactly one candidate-exclusion ledger row, got {candidate_clip}")

    roots = {f"coarse-{index}" for index in range(len(blocks) - 1)}
    roots.add(f"coarse-{len(blocks) - 1}-clip")
    reachable: set[str] = set()
    frontier = list(roots)
    while frontier:
        node_id = frontier.pop()
        if node_id in reachable or node_id == "CANDIDATE_EXCLUDED":
            continue
        reachable.add(node_id)
        if node_id in parent_rows:
            row = parent_rows[node_id]
            frontier.extend((row["left_child_id"], row["right_child_id"]))
        elif node_id not in cert_by_id:
            fail(f"refinement tree node {node_id} is neither parent nor terminal")
    terminal_reachable = {
        node_id
        for node_id in reachable
        if node_id not in parent_rows and node_id != "CANDIDATE_EXCLUDED"
    }
    if set(cert_by_id) != terminal_reachable:
        missing = sorted(terminal_reachable - set(cert_by_id))
        extra = sorted(set(cert_by_id) - terminal_reachable)
        fail(f"refinement tree terminal mismatch missing={missing[:3]} extra={extra[:3]}")
    for certificate_id, cert in cert_by_id.items():
        spec = node_specs.get(certificate_id)
        if spec is None:
            fail(f"terminal node {certificate_id} has no refinement metadata")
        if (
            exact_int(cert["a"], f"{certificate_id} a"),
            exact_int(cert["b_exclusive"], f"{certificate_id} b"),
            exact_int(cert["prefix_before"], f"{certificate_id} prefix"),
            exact_int(cert["pair_count"], f"{certificate_id} count"),
            exact_int(cert["depth"], f"{certificate_id} depth"),
        ) != spec:
            fail(f"terminal node metadata differs from its refinement tree at {certificate_id}")
        expected_parent = node_parent.get(certificate_id)
        if expected_parent is None or cert["parent_id"] != expected_parent:
            fail(f"terminal node parent identity mismatch at {certificate_id}")
        source = exact_int(cert["source_coarse_block_id"], f"{certificate_id} source")
        ancestor = certificate_id
        while ancestor not in roots and ancestor in node_parent:
            ancestor = node_parent[ancestor]
        expected_source = len(blocks) - 1 if ancestor.endswith("-clip") else int(ancestor.split("-")[-1])
        if source != expected_source:
            fail(f"terminal node source identity mismatch at {certificate_id}")
    for node_id, row in parent_rows.items():
        if node_id == f"coarse-{len(blocks) - 1}":
            continue
        if node_id not in cert_by_id and node_id not in roots and node_id not in child_ids:
            fail(f"orphan refinement parent {node_id}")
        if node_id in cert_by_id:
            fail(f"terminal node {node_id} was also refined")
    return len(parent_rows) - 1


def validate_slopes(
    cert_by_id: dict[str, dict[str, str]],
    slope_rows: list[dict[str, str]],
    blocks: list[dict[str, str]],
) -> None:
    e2_rows = [row for row in slope_rows if row["kind"] == "E2_STORED"]
    if len(e2_rows) != len(blocks):
        fail("slope validation does not contain every accepted E2 block")
    seen: set[int] = set()
    for row in e2_rows:
        source = exact_int(row["source_coarse_block_id"], "slope source")
        if source in seen or source < 0 or source >= len(blocks):
            fail("duplicate or invalid E2 slope validation source")
        seen.add(source)
        block = blocks[source]
        if exact_int(row["a"], "slope a") != exact_int(block["a"], "E2 a"):
            fail("E2 slope validation start mismatch")
        if exact_int(row["b_exclusive"], "slope b") != exact_int(block["b_exclusive"], "E2 b"):
            fail("E2 slope validation endpoint mismatch")
        if row["stored_slope_num"] != block["slope_num"] or exact_int(row["slope_den"], "slope den") != Q:
            fail(f"E2 stored slope was changed at source {source}")
        if row["stored_contained"] != "PASS":
            fail(f"E2 stored slope containment failed at source {source}")
    if seen != set(range(len(blocks))):
        fail("not every E2 slope has validation evidence")
    by_range = {
        (
            row["kind"],
            exact_int(row["source_coarse_block_id"], "slope source"),
            exact_int(row["a"], "slope a"),
            exact_int(row["b_exclusive"], "slope b"),
        ): row
        for row in slope_rows
    }
    for certificate_id, cert in cert_by_id.items():
        source = exact_int(cert["source_coarse_block_id"], f"{certificate_id} source")
        a = exact_int(cert["a"], f"{certificate_id} a")
        b = exact_int(cert["b_exclusive"], f"{certificate_id} b")
        if cert["slope_validated"] == "PASS_E2_STORED_SLOPE":
            key = ("E2_STORED", source, a, b)
            row = by_range.get(key)
            if row is None or row["used_for_certificate"] != "YES":
                fail(f"stored E2 slope used without validation at {certificate_id}")
        else:
            matches = [
                row
                for row in slope_rows
                if row["kind"] != "E2_STORED"
                and exact_int(row["source_coarse_block_id"], "slope source") == source
                and exact_int(row["a"], "slope a") == a
                and exact_int(row["b_exclusive"], "slope b") == b
            ]
            if len(matches) != 1 or matches[0]["stored_slope_num"] != cert["slope_num"]:
                fail(f"fresh slope validation is missing or changed at {certificate_id}")
            if matches[0]["stored_contained"] != "PASS" or matches[0]["used_for_certificate"] != "YES":
                fail(f"fresh slope is not marked independently validated at {certificate_id}")


def validate_direct_events(
    cert_by_id: dict[str, dict[str, str]],
    direct_rows: list[dict[str, str]],
    candidate: int,
) -> int:
    by_leaf: dict[str, list[dict[str, str]]] = {}
    seen_events: set[int] = set()
    for index, row in enumerate(direct_rows):
        leaf_id = row["leaf_id"]
        cert = cert_by_id.get(leaf_id)
        if cert is None or cert["disposition"] != "DIRECT_EVENT_LEAF":
            fail(f"direct event row {index} names a non-direct leaf")
        event = exact_int(row["p"], f"direct event {index} p")
        cumulative = exact_int(row["cumulative_count"], f"direct event {index} count")
        precision = exact_int(row["arb_precision_bits"], f"direct event {index} precision")
        if precision not in {256, 512, 1024, 2048, 4096}:
            fail(f"direct event {index} has an unapproved precision")
        if event >= candidate:
            fail("candidate appears in direct event evidence")
        if event in seen_events:
            fail("duplicate direct event coverage")
        seen_events.add(event)
        lower_li2, upper_li2 = interval_from_fields(
            row, "li2_lower_num", "li2_lower_exp", "li2_upper_num", "li2_upper_exp"
        )
        if upper_li2 - lower_li2 > Fraction(1, 1 << 12):
            fail(f"direct Li2 interval is wider than 2^-12 at event {event}")
        lower_d, upper_d = interval_from_fields(
            row, "D_lower_num", "D_lower_exp", "D_upper_num", "D_upper_exp"
        )
        if upper_d >= 0 or lower_d > upper_d:
            fail(f"direct discrepancy is not strictly negative at event {event}")
        if row["mpfr_overlap"] != "PASS" or row["status"] != "NEGATIVE":
            fail(f"direct event {event} has a failed status flag")
        by_leaf.setdefault(leaf_id, []).append(row)
    for leaf_id, cert in cert_by_id.items():
        if cert["disposition"] != "DIRECT_EVENT_LEAF":
            continue
        events = by_leaf.get(leaf_id, [])
        expected = exact_int(cert["pair_count"], f"{leaf_id} count")
        if expected > DIRECT_LIMIT or len(events) != expected:
            fail(f"direct leaf {leaf_id} event count mismatch")
        previous_event = None
        prefix = exact_int(cert["prefix_before"], f"{leaf_id} prefix")
        for ordinal, row in enumerate(events, start=1):
            event = exact_int(row["p"], f"{leaf_id} event")
            if previous_event is not None and event <= previous_event:
                fail(f"direct events are not strictly ordered in {leaf_id}")
            if exact_int(row["cumulative_count"], f"{leaf_id} cumulative") != prefix + ordinal:
                fail(f"direct cumulative count failed at {leaf_id}")
            previous_event = event
    direct_leaf_ids = {
        leaf_id for leaf_id, cert in cert_by_id.items() if cert["disposition"] == "DIRECT_EVENT_LEAF"
    }
    if set(by_leaf) != direct_leaf_ids:
        fail("direct event file has missing or extra leaf coverage")
    return len(direct_rows)


def validate_crosschecks(
    cross_rows: list[dict[str, str]],
    direct_rows: list[dict[str, str]],
    blocks: list[dict[str, str]],
) -> None:
    if any(row["overlap"] != "PASS" or row["status"] != "PASS" for row in cross_rows):
        fail("an Arb/MPFR cross-check row is not PASS")
    by_id: dict[str, dict[str, str]] = {}
    for row in cross_rows:
        if row["sample_id"] in by_id:
            fail(f"duplicate cross-check id {row['sample_id']}")
        by_id[row["sample_id"]] = row
        arb = interval_from_crosscheck(row, "arb")
        mpfr = interval_from_crosscheck(row, "mpfr")
        if not interval_overlap(arb, mpfr):
            fail(f"cross-check intervals are mathematically disjoint at {row['sample_id']}")
    sample_rows = [row for row in cross_rows if row["kind"] != "D6_DIRECT"]
    if len(sample_rows) != SAMPLE_COUNT * 2:
        fail("deterministic sample row count mismatch")
    for sample in range(SAMPLE_COUNT):
        block_id = (sample * (len(blocks) - 1)) // (SAMPLE_COUNT - 1)
        block = blocks[block_id]
        start = by_id.get(f"sample-{sample}-start")
        right = by_id.get(f"sample-{sample}-right")
        if start is None or right is None:
            fail(f"deterministic sample {sample} is missing")
        if start["kind"] != "LI2_COARSE_START" or exact_int(start["source_coarse_block_id"], "sample source") != block_id:
            fail("deterministic start sample identity mismatch")
        if exact_int(start["x"], "sample x") != exact_int(block["a"], "sample block a"):
            fail("deterministic start sample point mismatch")
        if right["kind"] != "DERIVATIVE_RIGHT_ENDPOINT" or exact_int(right["source_coarse_block_id"], "sample source") != block_id:
            fail("deterministic derivative sample identity mismatch")
        if exact_int(right["x"], "sample x") != exact_int(block["b_exclusive"], "sample block b"):
            fail("deterministic derivative sample point mismatch")
    direct_cross = [row for row in cross_rows if row["kind"] == "D6_DIRECT"]
    if len(direct_cross) != len(direct_rows):
        fail("direct-event MPFR cross-check count mismatch")
    direct_ordinals: dict[str, int] = {}
    direct_by_id: dict[str, dict[str, str]] = {}
    for direct in direct_rows:
        ordinal = direct_ordinals.get(direct["leaf_id"], 0) + 1
        direct_ordinals[direct["leaf_id"]] = ordinal
        direct_by_id[f"{direct['leaf_id']}-event-{ordinal}"] = direct
    for row in direct_cross:
        direct = direct_by_id.get(row["sample_id"])
        if direct is None:
            fail(f"direct cross-check does not map to a direct event: {row['sample_id']}")
        if exact_int(row["x"], "direct cross-check x") != exact_int(direct["p"], "direct event p"):
            fail("direct cross-check event mismatch")
        direct_arb = interval_from_fields(
            direct, "D_lower_num", "D_lower_exp", "D_upper_num", "D_upper_exp"
        )
        direct_mpfr = interval_from_crosscheck(row, "mpfr")
        direct_arb_cross = interval_from_crosscheck(row, "arb")
        if direct_arb_cross != direct_arb or not interval_overlap(direct_arb, direct_mpfr):
            fail("direct cross-check interval does not match direct evidence")


def validate_manifest_counts(
    manifest: dict[str, object],
    cert_by_id: dict[str, dict[str, str]],
    refinement_count: int,
    direct_count: int,
    analytic_count: int,
    direct_leaf_count: int,
    e2_total: int,
) -> None:
    accepted_coarse = sum(
        1
        for row in cert_by_id.values()
        if row["depth"] == "0" and row["disposition"] == "ACCEPT_NEGATIVE_BLOCK"
    )
    coarse_total = exact_int(manifest.get("coarse_blocks_total"), "manifest coarse total")
    coarse_unresolved = sum(
        1
        for source in range(coarse_total)
        if (
            f"coarse-{source}-clip" if source == coarse_total - 1 else f"coarse-{source}"
        )
        not in cert_by_id
    )
    if exact_int(manifest.get("coarse_blocks_accepted_directly"), "manifest coarse accepted") != accepted_coarse:
        fail("manifest coarse accepted count mismatch")
    if exact_int(manifest.get("coarse_blocks_unresolved"), "manifest coarse unresolved") != coarse_unresolved:
        fail("manifest coarse unresolved count mismatch")
    if exact_int(manifest.get("refined_parents"), "manifest refined parents") != refinement_count:
        fail("manifest refined parent count mismatch")
    if exact_int(manifest.get("refined_children"), "manifest refined children") != refinement_count * 2:
        fail("manifest refined child count mismatch")
    refined_leaves = sum(1 for row in cert_by_id.values() if row["disposition"] == "ACCEPT_NEGATIVE_LEAF")
    if exact_int(manifest.get("accepted_refined_analytic_leaves"), "manifest refined leaves") != refined_leaves:
        fail("manifest refined analytic leaf count mismatch")
    if exact_int(manifest.get("direct_leaves"), "manifest direct leaves") != direct_leaf_count:
        fail("manifest direct leaf count mismatch")
    if exact_int(manifest.get("direct_events"), "manifest direct events") != direct_count:
        fail("manifest direct event count mismatch")
    if exact_int(manifest.get("accepted_analytic_events"), "manifest analytic events") != analytic_count:
        fail("manifest analytic event count mismatch")
    if exact_int(manifest.get("terminal_certificate_rows"), "manifest terminal rows") != len(cert_by_id):
        fail("manifest terminal row count mismatch")
    sample_count = sum(1 for row in csv_rows(EVIDENCE / "mpfr_crosscheck.csv", CROSSCHECK_FIELDS) if row["kind"] != "D6_DIRECT")
    if exact_int(manifest.get("deterministic_mpfr_sample_rows"), "manifest sample rows") != sample_count:
        fail("manifest sample count mismatch")
    if analytic_count + direct_count != e2_total - 1:
        fail("accepted analytic events plus direct events do not cover prior events")


def main() -> None:
    boundary, blocks = validate_e1_and_e2()
    manifest = validate_inputs(boundary, blocks)
    candidate = exact_int(manifest.get("candidate_S"), "candidate")
    e2_total = exact_int(boundary.get("final_total_pair_count"), "E2 total")
    cert_rows = csv_rows(EVIDENCE / "block_certificate.csv", CERTIFICATE_FIELDS)
    refinement_rows = csv_rows(EVIDENCE / "refinements.csv", REFINEMENT_FIELDS)
    direct_rows = csv_rows(EVIDENCE / "direct_event_intervals.csv", DIRECT_FIELDS)
    slope_rows = csv_rows(EVIDENCE / "slope_validation.csv", SLOPE_FIELDS)
    cross_rows = csv_rows(EVIDENCE / "mpfr_crosscheck.csv", CROSSCHECK_FIELDS)
    cert_by_id, analytic_count, direct_leaf_count = validate_certificate_ranges(
        cert_rows, blocks, candidate, e2_total
    )
    refinement_count = validate_refinement_tree(
        cert_by_id, refinement_rows, blocks, candidate
    )
    validate_slopes(cert_by_id, slope_rows, blocks)
    direct_count = validate_direct_events(cert_by_id, direct_rows, candidate)
    validate_crosschecks(cross_rows, direct_rows, blocks)
    validate_manifest_counts(
        manifest,
        cert_by_id,
        refinement_count,
        direct_count,
        analytic_count,
        direct_leaf_count,
        e2_total,
    )
    print(
        "MINIMALITY_CHECK=PASS "
        f"terminal_rows={len(cert_by_id)} "
        f"refined_parents={refinement_count} "
        f"direct_events={direct_count} "
        f"prior_event_coverage={e2_total - 1} "
        "candidate_excluded=PASS unresolved=0"
    )


if __name__ == "__main__":
    try:
        main()
    except (ValidationError, OSError, ValueError, json.JSONDecodeError) as error:
        print(f"MINIMALITY_CHECK=FAIL {error}")
        raise SystemExit(1)
