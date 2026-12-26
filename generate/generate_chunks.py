#!/usr/bin/env python3
"""Shared parsers for the initial data and coarse block summaries.

This module supplies deterministic input parsing to the production generators;
it does not enumerate primes or run Lean.
"""

from __future__ import annotations

import csv
import re
from pathlib import Path


S = 349_018_493_647
DOMAIN_LO = 2

NODE_RE = re.compile(
    r"id := (\d+), parent := [^,]+, lo := (\d+), hi := (\d+), "
    r"mode := ([^}]+)"
)
ANALYTIC_RE = re.compile(
    r"nodeId := (\d+), lo := (\d+), hi := (\d+), L := (\d+), M := (\d+)"
)
EXPECTED_RE = re.compile(
    r"lo := (\d+), hi := (\d+), prefixBefore := (\d+), "
    r"eventCount := (\d+), firstEvent := (none|some \d+), "
    r"lastEvent := (none|some \d+), emax := (none|some \(-?\d+ : ℤ\))"
)


def section(text: str, name: str, next_name: str | None) -> str:
    start = text.index(f"def {name}")
    end = text.index(f"def {next_name}", start) if next_name else len(text)
    return text[start:end]


def parse_generated(repo: Path):
    generated = repo / "generate/input"
    block_text = (generated / "BlockData.lean").read_text(encoding="utf-8")
    expected_text = (generated / "PrefixExpected.lean").read_text(encoding="utf-8")
    leaves = [
        (int(i), int(lo), int(hi), mode.strip())
        for i, lo, hi, mode in NODE_RE.findall(
            section(block_text, "leaves", "analyticLeaves")
        )
    ]
    analytic = {
        (int(lo), int(hi)): (int(node_id), int(L), int(M))
        for node_id, lo, hi, L, M in ANALYTIC_RE.findall(
            section(block_text, "analyticLeaves", "directEvents")
        )
    }
    expected = [
        (int(lo), int(hi), int(prefix), int(count), first, last, emax)
        for lo, hi, prefix, count, first, last, emax in EXPECTED_RE.findall(
            expected_text
        )
    ]
    return leaves, analytic, expected


def parse_roots(repo: Path) -> list[dict[str, str]]:
    path = repo / "audit/computational/data/enumeration/block_summaries.csv"
    with path.open(newline="", encoding="utf-8") as handle:
        rows = list(csv.DictReader(handle))
    if not rows:
        raise ValueError("coarse block summary is empty")
    return rows


def mode_expr(mode: str) -> str:
    if mode == "some LeafMode.analytic":
        return "some LeafMode.analytic"
    if mode.startswith("some (LeafMode.direct ") and mode.endswith(")"):
        return mode
    raise ValueError(f"unexpected leaf mode: {mode}")
