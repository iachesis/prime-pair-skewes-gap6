#!/usr/bin/env python3
"""Generate ordinary per-canonical-chunk joins for the checked H shards.

The immutable H certificate manifest and existing shard modules are inputs.
This generator writes only AnalyticChunkNN.lean aggregation modules.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "lean/Gap6/HCertificate"
MANIFEST = ROOT / "generate/manifests/h-certificate.json"
EXPECTED_ROWS = 20_898
EXPECTED_SHARDS = 164


def source_for(chunk: int) -> tuple[str, str, str]:
    namespace = "R2Prod" if chunk <= 18 else "R1Prod"
    module = f"Gap6.Execution.{namespace}.Generated.Chunk{chunk}"
    path = f"lean/Gap6/Execution/{namespace}/Generated/Chunk{chunk}.lean"
    return module, path, namespace


def source_analytic_size(path: Path, chunk: int) -> int:
    text = path.read_text(encoding="utf-8")
    marker = f"def chunk{chunk}Analytic : Array AnalyticLeafData :="
    if text.count(marker) != 1:
        raise ValueError(f"{path}: expected exactly one {marker!r}")
    after = text.split(marker, 1)[1]
    match = re.search(r"#\[(.*?)\]", after, flags=re.DOTALL)
    if match is None:
        raise ValueError(f"{path}: cannot find analytic array literal")
    return len(re.findall(r"\{\s*nodeId\s*:=" , match.group(1)))


def validated_shards() -> tuple[dict[int, list[dict[str, object]]], dict[int, int]]:
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    if manifest.get("analytic_row_count") != EXPECTED_ROWS:
        raise ValueError("manifest analytic_row_count changed unexpectedly")
    if manifest.get("shard_count") != EXPECTED_SHARDS:
        raise ValueError("manifest shard_count changed unexpectedly")
    shards = manifest.get("shards")
    if not isinstance(shards, list) or len(shards) != EXPECTED_SHARDS:
        raise ValueError("manifest shards must contain exactly 164 entries")

    by_chunk: dict[int, list[dict[str, object]]] = {chunk: [] for chunk in range(21)}
    for expected_index, entry in enumerate(shards):
        if not isinstance(entry, dict):
            raise ValueError(f"manifest shard {expected_index} is not an object")
        if entry.get("index") != expected_index:
            raise ValueError(f"manifest shard index {expected_index} is out of order")
        chunk = entry.get("chunk")
        if not isinstance(chunk, int) or chunk not in by_chunk:
            raise ValueError(f"manifest shard {expected_index} has invalid chunk")
        source_module, _, _ = source_for(chunk)
        if entry.get("source_module") != source_module:
            raise ValueError(f"manifest shard {expected_index} has unexpected source module")
        rel = Path(str(entry.get("lean_path", "")))
        expected_name = f"Analytic{expected_index:03d}.lean"
        if rel.parent.as_posix() != "lean/Gap6/HCertificate" or rel.name != expected_name:
            raise ValueError(f"manifest shard {expected_index} has unexpected Lean path")
        expected_theorem = f"Gap6.HCertificate.analytic{expected_index:03d}_checked"
        if entry.get("theorem") != expected_theorem:
            raise ValueError(f"manifest shard {expected_index} has unexpected theorem name")
        module_path = ROOT / rel
        if not module_path.is_file():
            raise ValueError(f"missing checked shard module {module_path}")
        digest = hashlib.sha256(module_path.read_bytes()).hexdigest()
        if entry.get("sha256") != digest:
            raise ValueError(f"shard module hash differs from immutable manifest: {rel}")
        by_chunk[chunk].append(entry)

    sizes: dict[int, int] = {}
    for chunk in range(21):
        source_module, source_rel, _ = source_for(chunk)
        source_size = source_analytic_size(ROOT / source_rel, chunk)
        sizes[chunk] = source_size
        cursor = 0
        chunk_shards = by_chunk[chunk]
        if not chunk_shards:
            raise ValueError(f"manifest has no analytic shards for chunk {chunk}")
        for entry in chunk_shards:
            lo = entry.get("analytic_lo")
            hi = entry.get("analytic_hi_exclusive")
            count = entry.get("row_count")
            if not all(isinstance(value, int) for value in (lo, hi, count)):
                raise ValueError(f"chunk {chunk} contains non-integer shard bounds")
            if lo != cursor or hi <= lo or count != hi - lo:
                raise ValueError(f"chunk {chunk} shards do not form a contiguous partition at {cursor}")
            if hi > source_size:
                raise ValueError(f"chunk {chunk} shard endpoint {hi} exceeds source size {source_size}")
            cursor = hi
        if cursor != source_size:
            raise ValueError(
                f"chunk {chunk} shard partition ends at {cursor}, canonical analytic size is {source_size}"
            )
        for entry in chunk_shards:
            if entry["source_module"] != source_module:
                raise ValueError(f"chunk {chunk} shard source module mismatch")
    if sum(sizes.values()) != EXPECTED_ROWS:
        raise ValueError(f"canonical source arrays sum to {sum(sizes.values())}, expected {EXPECTED_ROWS}")
    return by_chunk, sizes


def render_chunk(chunk: int, entries: list[dict[str, object]], size: int) -> bytes:
    module, _, namespace = source_for(chunk)
    imports = [f"import Gap6.HCertificate.Analytic{entry['index']:03d}" for entry in entries]
    imports.append(f"import {module}")

    cases: list[str] = []
    for pos, entry in enumerate(entries):
        lo = int(entry["analytic_lo"])
        hi = int(entry["analytic_hi_exclusive"])
        index = int(entry["index"])
        cases.append(f"    k < {hi}" if pos == 0 else f"    ({lo} ≤ k ∧ k < {hi})")
    cover_type = " ∨\n".join(cases)

    branches: list[str] = []
    for entry in entries:
        lo = int(entry["analytic_lo"])
        hi = int(entry["analytic_hi_exclusive"])
        index = int(entry["index"])
        branches.append(
            "  · exact Chunked.analyticHCheckSlice_row_check\n"
            f"      (data := Generated.chunk{chunk}) (lo := {lo}) (hi := {hi}) (k := k)\n"
            f"      analytic{index:03d}_checked (by omega) (by omega)"
        )

    content = f'''/- Generated by generate/generate_h_join.py.
   This ordinary theorem joins the already checked shards over the canonical
   analytic array; it copies no certificate rows and creates no partition. -/
{chr(10).join(imports)}

namespace Gap6.HCertificate

open Gap6
open Gap6.Execution.{namespace}

set_option maxRecDepth 16384 in
theorem analyticChunk{chunk:02d}_checked :
    ∀ k < Generated.chunk{chunk}.analytic.size,
      analyticHCheck Generated.chunk{chunk}.analytic[k]! = true := by
  intro k hk
  have hsize : Generated.chunk{chunk}.analytic.size = {size} := by rfl
  rw [hsize] at hk
  have hkBound : k < {size} := hk
  have hshard :
{cover_type} := by omega
  rcases hshard with {' | '.join(f'h{j}' for j in range(len(entries)))}
{chr(10).join(branches)}

#print axioms analyticChunk{chunk:02d}_checked

end Gap6.HCertificate
'''
    return content.encode("utf-8")


def outputs() -> dict[Path, bytes]:
    by_chunk, sizes = validated_shards()
    return {
        OUT / f"AnalyticChunk{chunk:02d}.lean": render_chunk(chunk, by_chunk[chunk], sizes[chunk])
        for chunk in range(21)
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare outputs without writing")
    args = parser.parse_args()
    generated = outputs()
    if args.check:
        stale = [str(path) for path, data in generated.items()
                 if not path.exists() or path.read_bytes() != data]
        expected_names = {path.name for path in generated}
        extras = sorted(path.name for path in OUT.glob("AnalyticChunk*.lean")
                        if path.name not in expected_names)
        if stale or extras:
            detail = stale[:8] + ([f"extra aggregate modules: {extras[:8]}"] if extras else [])
            raise SystemExit("generated join modules differ: " + ", ".join(detail))
        print("PASS: deterministic H chunk joins (21 canonical chunks, 20,898 analytic rows)")
        return
    for path, data in generated.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        temp = path.with_suffix(path.suffix + ".tmp")
        temp.write_bytes(data)
        temp.replace(path)
    print("Wrote 21 ordinary H analytic chunk join modules")


if __name__ == "__main__":
    main()
