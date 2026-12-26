#!/usr/bin/env python3
"""Package completed chunk theorems as ordinary scalar facts; never run a checker.

The manifest supplies untrusted numerals. Each emitted theorem must typecheck
against its existing production theorem and the generic ordinary count lemma.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path


def sources(root: Path) -> dict[Path, str]:
    chunks = json.loads((root / "generate/manifests/r2-production.json").read_text())["chunks"]
    destination = root / "lean/Gap6/Chunked/R2"
    result = {}
    for chunk in chunks:
        n = chunk["chunk"]
        production = f"Gap6.Execution.R{2 if n < 19 else 1}Prod"
        lo, hi = chunk["owned_interval"]
        count = chunk["expected_event_count"]
        result[destination / f"Chunk{n}.lean"] = f'''import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import {production}.Chunk{n}Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk{n}_semantic :
    CheckedChunkRunSemantic {production}.Generated.chunk{n} :=
  Gap6.Execution.checkedKernel_semantic _ {production}.chunk{n}_production_check

theorem chunk{n}_count :
    pairCountLT 6 {hi} = pairCountLT 6 {lo} + {count} := by
  have h := checked_count_add chunk{n}_semantic
  have hlo : {production}.Generated.chunk{n}.ownedLo = {lo} := rfl
  have hhi : {production}.Generated.chunk{n}.ownedHi = {hi} := rfl
  have hc : {production}.Generated.chunk{n}.expectedEventCount = {count} := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
'''
    counts = ["import Gap6.Chunked.R2.Chunk" + str(i) for i in range(21)]
    counts += ["", "namespace Gap6.Chunked.R2", "", "open Gap6", "",
               "theorem boundary0 : pairCountLT 6 2 = 0 := pairCountLT_two", ""]
    total = 0
    offsets = []
    for c in chunks:
        n = c["chunk"]
        offsets.append(total)
        total += c["expected_event_count"]
        hi = c["owned_interval"][1]
        counts += [f"theorem boundary{n+1} : pairCountLT 6 {hi} = {total} := by",
                   f"  rw [chunk{n}_count, boundary{n}]", ""]
    counts += ["end Gap6.Chunked.R2", ""]
    result[destination.parent / "R2Counts.lean"] = "\n".join(counts)

    data = ["import Gap6.Chunked.R2Counts", "import Mathlib.Tactic.FinCases", "",
            "namespace Gap6.Chunked.R2", "", "open Gap6", "",
            "def chunkData (i : Fin 21) : ChunkData :=", "  match i.val with"]
    for c in chunks:
        n = c["chunk"]
        key = str(n) if n < 20 else "_"
        data.append(f"  | {key} => Gap6.Execution.R{2 if n < 19 else 1}Prod.Generated.chunk{n}")
    data += ["", "def chunkOffset (i : Fin 21) : ℕ :=", "  match i.val with"]
    for n, offset in enumerate(offsets):
        data.append(f"  | {n if n < 20 else '_'} => {offset}")
    data += ["", "def chunkLo (i : Fin 21) : ℕ := 2 + i.val * 17179869184",
             "def chunkHi (i : Fin 21) : ℕ := min 349018493648 (2 + (i.val + 1) * 17179869184)", "",
             "theorem chunk_checked (i : Fin 21) : CheckedChunkRunSemantic (chunkData i) := by",
             "  fin_cases i"]
    data += [f"  · exact chunk{n}_semantic" for n in range(21)]
    data += ["", "theorem chunk_bounds (i : Fin 21) :",
             "    (chunkData i).ownedLo = chunkLo i ∧ (chunkData i).ownedHi = chunkHi i ∧",
             "    (chunkData i).priorHi = min 349018493647 (chunkHi i) ∧ (chunkData i).id = i.val := by",
             "  fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩", "",
             "theorem chunk_offset (i : Fin 21) :",
             "    pairCountLT 6 (chunkData i).ownedLo = chunkOffset i := by", "  fin_cases i"]
    for c in chunks:
        n = c["chunk"]
        lo = c["owned_interval"][0]
        data += [f"  · have hlo : (chunkData ⟨{n}, by decide⟩).ownedLo = {lo} := rfl",
                 "    rw [hlo]", f"    exact boundary{n}"]
    data += ["", "end Gap6.Chunked.R2", ""]
    result[destination.parent / "R2Data.lean"] = "\n".join(data)
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    generated = sources(Path(__file__).resolve().parents[1])
    for path, content in generated.items():
        if args.check:
            if not path.exists() or path.read_text() != content:
                raise SystemExit(f"generated closure differs: {path}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    print(f"ordinary_modules={len(generated)}; deterministic_check={args.check}")


if __name__ == "__main__":
    main()
