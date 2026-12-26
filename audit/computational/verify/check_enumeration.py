#!/usr/bin/env python3
"""Float-free structural validation of the saved pair enumeration."""

from __future__ import annotations

import csv
import json
import re
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
ENUMERATION = ROOT / "audit" / "computational" / "data" / "enumeration"

DOMAIN_LOWER = 2
DOMAIN_UPPER = 349_018_493_648
AUDIT_BLOCK_WIDTH = 1 << 24
GENERATOR_CHUNK_WIDTH = 1 << 27
FINAL_AUDIT_SPAN = 2_069_198
FINAL_GENERATOR_SPAN = 52_400_846
Q = 1 << 64
BLOCK_COUNT = 20_804
CHUNK_COUNT = 2_601

DECIMAL = re.compile(r"-?(0|[1-9][0-9]*)\Z")
SECONDS = re.compile(r"(0|[1-9][0-9]*)\.[0-9]{6}\Z")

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

CHUNK_FIELDS = [
    "chunk_id",
    "L",
    "R",
    "prime_generation_start",
    "prime_generation_stop",
    "audit_block_first",
    "audit_block_last",
    "generated_prime_count",
    "pair_count",
    "first_pair",
    "second_last_pair",
    "last_pair",
    "status",
    "checkpoint_hash",
]


def fail(message: str) -> None:
    raise AssertionError(message)


def exact_int(value: object, label: str) -> int:
    if not isinstance(value, str) or DECIMAL.fullmatch(value) is None:
        fail(f"{label} is not a canonical decimal integer string")
    return int(value, 10)


def optional_int(value: str, label: str) -> int | None:
    if value == "":
        return None
    return exact_int(value, label)


def exact_string(value: object, label: str) -> str:
    if not isinstance(value, str):
        fail(f"{label} is not a string")
    return value


def read_csv_rows(path: Path, fields: list[str]) -> list[dict[str, str]]:
    try:
        with path.open(newline="", encoding="utf-8") as handle:
            reader = csv.DictReader(handle)
            if reader.fieldnames != fields:
                fail(f"{path.name} schema mismatch: {reader.fieldnames!r}")
            rows = list(reader)
    except FileNotFoundError:
        fail(f"missing output: {path}")
    for index, row in enumerate(rows):
        if None in row:
            fail(f"{path.name} row {index} has extra CSV fields")
        if any(value is None for value in row.values()):
            fail(f"{path.name} row {index} has a null CSV field")
    return rows


def last_two_from_blocks(blocks: list[dict[str, str]]) -> tuple[int | None, int | None]:
    previous: int | None = None
    last: int | None = None

    def push(value: int) -> None:
        nonlocal previous, last
        previous, last = last, value

    for index, block in enumerate(blocks):
        count = exact_int(block["pair_count"], f"block {index} pair_count")
        if count == 0:
            continue
        first = exact_int(block["first_pair"], f"block {index} first_pair")
        final = exact_int(block["last_pair"], f"block {index} last_pair")
        if count == 1:
            push(first)
        else:
            second_last = exact_int(
                block["second_last_pair"], f"block {index} second_last_pair"
            )
            push(second_last)
            push(final)
    return previous, last


def validate_blocks(rows: list[dict[str, str]]) -> tuple[int, list[int]]:
    if len(rows) != BLOCK_COUNT:
        fail(f"expected {BLOCK_COUNT} block rows, got {len(rows)}")

    prefix = 0
    counts: list[int] = []
    previous_b: int | None = None
    for index, row in enumerate(rows):
        block_id = exact_int(row["block_id"], f"block row {index} id")
        if block_id != index:
            fail(f"block id {block_id} is not stable at row {index}")
        a = exact_int(row["a"], f"block {index} a")
        b = exact_int(row["b_exclusive"], f"block {index} b_exclusive")
        if a >= b:
            fail(f"block {index} is empty or inverted")
        if index == 0 and a != DOMAIN_LOWER:
            fail("block domain does not start at 2")
        if previous_b is not None and a != previous_b:
            fail(f"block adjacency failed before block {index}")
        if index + 1 < BLOCK_COUNT:
            if b - a != AUDIT_BLOCK_WIDTH:
                fail(f"block {index} does not have the nominal width")
        else:
            if b != DOMAIN_UPPER or b - a != FINAL_AUDIT_SPAN:
                fail("final audit block clipping is incorrect")
        previous_b = b

        observed_prefix = exact_int(
            row["prefix_before"], f"block {index} prefix_before"
        )
        if observed_prefix != prefix:
            fail(f"prefix recurrence starts incorrectly at block {index}")
        count = exact_int(row["pair_count"], f"block {index} pair_count")
        counts.append(count)
        empty = count == 0
        first = optional_int(row["first_pair"], f"block {index} first_pair")
        second_last = optional_int(
            row["second_last_pair"], f"block {index} second_last_pair"
        )
        last = optional_int(row["last_pair"], f"block {index} last_pair")
        envelope = optional_int(
            row["envelope_max_num"], f"block {index} envelope_max_num"
        )
        argmax = optional_int(row["argmax_p"], f"block {index} argmax_p")
        if empty:
            if any(value is not None for value in (first, second_last, last, envelope, argmax)):
                fail(f"empty block {index} has a non-null event field")
        else:
            if any(value is None for value in (first, last, envelope, argmax)):
                fail(f"nonempty block {index} has a null event field")
            if (count >= 2) != (second_last is not None):
                fail(f"block {index} second-last nullability is inconsistent")
            assert first is not None and last is not None and argmax is not None
            if not (a <= first < b and a <= last < b and a <= argmax < b):
                fail(f"block {index} event field lies outside its range")
            if first > last:
                fail(f"block {index} first event follows last event")
            if second_last is not None and not (a <= second_last <= last < b):
                fail(f"block {index} second-last event is outside its range")

        slope_num = exact_int(row["slope_num"], f"block {index} slope_num")
        slope_den = exact_int(row["slope_den"], f"block {index} slope_den")
        if slope_num <= 0:
            fail(f"block {index} slope_num is not positive")
        if slope_den != Q:
            fail(f"block {index} slope_den is not Q")
        prefix += count

    if previous_b != DOMAIN_UPPER:
        fail("block partition does not end at the frozen domain end")
    return prefix, counts


def validate_chunks(
    rows: list[dict[str, str]], blocks: list[dict[str, str]], counts: list[int]
) -> int:
    if len(rows) != CHUNK_COUNT:
        fail(f"expected {CHUNK_COUNT} chunk rows, got {len(rows)}")

    previous_r: int | None = None
    next_block = 0
    generated_prime_total = 0
    for index, row in enumerate(rows):
        chunk_id = exact_int(row["chunk_id"], f"chunk row {index} id")
        if chunk_id != index:
            fail(f"chunk id {chunk_id} is not stable at row {index}")
        left = exact_int(row["L"], f"chunk {index} L")
        right = exact_int(row["R"], f"chunk {index} R")
        if left >= right:
            fail(f"chunk {index} is empty or inverted")
        if index == 0 and left != DOMAIN_LOWER:
            fail("chunk domain does not start at 2")
        if previous_r is not None and left != previous_r:
            fail(f"chunk adjacency failed before chunk {index}")
        if index + 1 < CHUNK_COUNT:
            if right - left != GENERATOR_CHUNK_WIDTH:
                fail(f"chunk {index} does not have the nominal width")
        else:
            if right != DOMAIN_UPPER or right - left != FINAL_GENERATOR_SPAN:
                fail("final generator chunk clipping is incorrect")
        previous_r = right

        generation_start = exact_int(
            row["prime_generation_start"], f"chunk {index} prime_generation_start"
        )
        generation_stop = exact_int(
            row["prime_generation_stop"], f"chunk {index} prime_generation_stop"
        )
        if generation_start != left or generation_stop != right + 5:
            fail(f"chunk {index} prime-generation extension is incorrect")

        first_block = exact_int(row["audit_block_first"], f"chunk {index} first block")
        last_block = exact_int(row["audit_block_last"], f"chunk {index} last block")
        if first_block != next_block or not (first_block <= last_block < BLOCK_COUNT):
            fail(f"chunk {index} does not own the next contiguous block span")
        if exact_int(blocks[first_block]["a"], "chunk first block a") != left:
            fail(f"chunk {index} first block does not start at L")
        if exact_int(blocks[last_block]["b_exclusive"], "chunk last block b") != right:
            fail(f"chunk {index} last block does not end at R")
        for block_id in range(first_block, last_block + 1):
            block_a = exact_int(blocks[block_id]["a"], f"block {block_id} a")
            block_b = exact_int(blocks[block_id]["b_exclusive"], f"block {block_id} b")
            if not (left <= block_a < block_b <= right):
                fail(f"block {block_id} is not contained in chunk {index}")
        next_block = last_block + 1

        chunk_count = exact_int(row["pair_count"], f"chunk {index} pair_count")
        block_count = sum(counts[first_block : last_block + 1])
        if chunk_count != block_count:
            fail(f"chunk {index} count differs from its block rows")
        generated_prime_total += exact_int(
            row["generated_prime_count"], f"chunk {index} generated_prime_count"
        )
        if exact_string(row["status"], f"chunk {index} status") != "complete":
            fail(f"chunk {index} is not complete")
        exact_int(row["checkpoint_hash"], f"chunk {index} checkpoint_hash")

        local_blocks = blocks[first_block : last_block + 1]
        local_previous, local_last = last_two_from_blocks(local_blocks)
        first_nonempty = next(
            (block for block in local_blocks if exact_int(block["pair_count"], "block count") > 0),
            None,
        )
        expected_first = (
            None if first_nonempty is None else exact_int(first_nonempty["first_pair"], "chunk first")
        )
        observed_first = optional_int(row["first_pair"], f"chunk {index} first_pair")
        observed_previous = optional_int(
            row["second_last_pair"], f"chunk {index} second_last_pair"
        )
        observed_last = optional_int(row["last_pair"], f"chunk {index} last_pair")
        if (observed_first, observed_previous, observed_last) != (
            expected_first,
            local_previous,
            local_last,
        ):
            fail(f"chunk {index} boundary events disagree with block summaries")
        if chunk_count == 0:
            if any(value != "" for value in (row["first_pair"], row["second_last_pair"], row["last_pair"])):
                fail(f"empty chunk {index} has a non-null event field")
        else:
            if any(value == "" for value in (row["first_pair"], row["last_pair"])):
                fail(f"nonempty chunk {index} has a null boundary field")

    if previous_r != DOMAIN_UPPER or next_block != BLOCK_COUNT:
        fail("chunk partition does not cover all blocks and the domain")
    return generated_prime_total


def validate_boundary(
    boundary: dict[str, object],
    blocks: list[dict[str, str]],
    chunks: list[dict[str, str]],
    total: int,
    generated_prime_total: int,
) -> None:
    if boundary.get("schema") != "audit-002-e2-final-boundary-v1":
        fail("final-boundary schema mismatch")
    if boundary.get("status") != "PASS":
        fail("final-boundary status is not PASS")

    domain = boundary.get("domain")
    if not isinstance(domain, dict):
        fail("final-boundary domain is not an object")
    if exact_int(domain.get("lower"), "boundary domain lower") != DOMAIN_LOWER:
        fail("final-boundary lower domain mismatch")
    if exact_int(domain.get("upper_exclusive"), "boundary domain upper") != DOMAIN_UPPER:
        fail("final-boundary upper domain mismatch")
    if exact_int(
        domain.get("inclusive_last_lower_member"), "boundary inclusive last member"
    ) != DOMAIN_UPPER - 1:
        fail("final-boundary inclusive endpoint mismatch")

    final_total = exact_int(boundary.get("final_total_pair_count"), "boundary total")
    if final_total != total:
        fail("boundary total differs from block recurrence")
    previous, last = last_two_from_blocks(blocks)
    if previous is None or last is None:
        fail("boundary does not contain two fresh events")
    if exact_int(boundary.get("last_global_lower_member"), "boundary last event") != last:
        fail("boundary last event differs from block summaries")
    if exact_int(
        boundary.get("last_global_cumulative_count"), "boundary last count"
    ) != total:
        fail("boundary last cumulative count is incorrect")
    if exact_int(
        boundary.get("previous_global_lower_member"), "boundary previous event"
    ) != previous:
        fail("boundary previous event differs from block summaries")
    if exact_int(
        boundary.get("previous_global_cumulative_count"), "boundary previous count"
    ) != total - 1:
        fail("boundary previous cumulative count is incorrect")

    final_chunk = boundary.get("final_generator_chunk")
    if not isinstance(final_chunk, dict):
        fail("boundary final chunk is not an object")
    final_chunk_row = chunks[-1]
    for field in ("chunk_id", "L", "R", "prime_generation_stop"):
        if exact_string(final_chunk.get(field), f"boundary final chunk {field}") != final_chunk_row[field]:
            fail(f"boundary final chunk {field} disagrees with manifest")

    final_block = boundary.get("final_audit_block")
    if not isinstance(final_block, dict):
        fail("boundary final block is not an object")
    final_block_row = blocks[-1]
    for field in ("block_id", "a", "b_exclusive"):
        if exact_string(final_block.get(field), f"boundary final block {field}") != final_block_row[field]:
            fail(f"boundary final block {field} disagrees with summary")

    identity = boundary.get("source_parameter_identity")
    if not isinstance(identity, dict):
        fail("boundary source/parameter identity is not an object")
    for field in (
        "enumerator_source_fnv1a64",
        "execution_parameters_fnv1a64",
        "tool_versions_fnv1a64",
        "c6_certificate_fnv1a64",
        "dependency_identity",
    ):
        exact_string(identity.get(field), f"boundary identity {field}")
    c6_lower = identity.get("c6_lower_endpoint")
    if not isinstance(c6_lower, dict):
        fail("boundary C6 identity is not an object")
    exact_string(c6_lower.get("numerator"), "boundary C6 numerator")
    exact_int(c6_lower.get("exponent2"), "boundary C6 exponent")

    metrics = boundary.get("enumeration_metrics")
    if not isinstance(metrics, dict):
        fail("boundary metrics are not an object")
    if exact_int(metrics.get("numeric_span"), "metric numeric span") != DOMAIN_UPPER - DOMAIN_LOWER:
        fail("metric numeric span mismatch")
    if exact_int(metrics.get("generated_prime_count"), "metric generated primes") != generated_prime_total:
        fail("metric generated-prime total mismatch")
    if exact_int(metrics.get("completed_chunks"), "metric completed chunks") != CHUNK_COUNT:
        fail("metric completed chunk count mismatch")
    if exact_int(metrics.get("completed_blocks"), "metric completed blocks") != BLOCK_COUNT:
        fail("metric completed block count mismatch")
    for field in ("full_pass_wall_seconds", "full_pass_cpu_seconds"):
        value = exact_string(metrics.get(field), f"metric {field}")
        if SECONDS.fullmatch(value) is None:
            fail(f"metric {field} is not a fixed decimal duration")
    for field in (
        "peak_rss_bytes",
        "restart_count",
        "resumed_checkpoint_count",
        "checkpoint_disk_bytes",
    ):
        exact_int(metrics.get(field), f"metric {field}")


def main() -> None:
    block_rows = read_csv_rows(ENUMERATION / "block_summaries.csv", BLOCK_FIELDS)
    chunk_rows = read_csv_rows(ENUMERATION / "chunk_manifest.csv", CHUNK_FIELDS)
    total, counts = validate_blocks(block_rows)
    generated_prime_total = validate_chunks(chunk_rows, block_rows, counts)
    try:
        boundary = json.loads((ENUMERATION / "final_boundary.json").read_text(encoding="utf-8"))
    except FileNotFoundError:
        fail("missing output: final_boundary.json")
    if not isinstance(boundary, dict):
        fail("final_boundary.json is not an object")
    validate_boundary(boundary, block_rows, chunk_rows, total, generated_prime_total)
    print(
        "ENUMERATION_CHECK=PASS "
        f"chunks={len(chunk_rows)}/{CHUNK_COUNT} "
        f"blocks={len(block_rows)}/{BLOCK_COUNT} "
        f"pair_event_total={total}"
    )


if __name__ == "__main__":
    try:
        main()
    except (AssertionError, OSError, ValueError) as error:
        print(f"ENUMERATION_CHECK=FAIL {error}")
        raise SystemExit(1)
