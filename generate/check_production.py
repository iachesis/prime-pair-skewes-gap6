#!/usr/bin/env python3
"""Byte-check all 42 production source/check files without running Lean."""

from __future__ import annotations

from pathlib import Path
from tempfile import TemporaryDirectory

from generate_production import generate


ROOT = Path(__file__).resolve().parents[1]


def same_bytes(generated: Path, committed: Path) -> None:
    if not generated.is_file() or not committed.is_file():
        raise SystemExit(f"missing production file: {generated} or {committed}")
    if generated.read_bytes() != committed.read_bytes():
        raise SystemExit(f"production bytes differ: {committed.relative_to(ROOT)}")


def main() -> None:
    with TemporaryDirectory(prefix="gap6-production-") as temp:
        scratch = Path(temp)
        r2 = scratch / "r2"
        r2_manifest = scratch / "r2-manifest.json"
        generate(ROOT, r2 / "Generated", tuple(range(19)),
                 "Gap6.Execution.R2Prod", r2, r2_manifest)
        for chunk in range(19):
            same_bytes(r2 / "Generated" / f"Chunk{chunk}.lean",
                       ROOT / "lean/Gap6/Execution/R2Prod/Generated" / f"Chunk{chunk}.lean")
            same_bytes(r2 / f"Chunk{chunk}Check.lean",
                       ROOT / "lean/Gap6/Execution/R2Prod" / f"Chunk{chunk}Check.lean")
        same_bytes(r2_manifest, ROOT / "generate/manifests/r2-production.json")

        r1 = scratch / "r1"
        generate(ROOT, r1 / "Generated", (19, 20),
                 "Gap6.Execution.R1Prod", r1, None)
        for chunk in (19, 20):
            same_bytes(r1 / "Generated" / f"Chunk{chunk}.lean",
                       ROOT / "lean/Gap6/Execution/R1Prod/Generated" / f"Chunk{chunk}.lean")
            same_bytes(r1 / f"Chunk{chunk}Check.lean",
                       ROOT / "lean/Gap6/Execution/R1Prod" / f"Chunk{chunk}Check.lean")
    print("PASS: 42/42 production source/check files and R2 manifest are byte-identical")


if __name__ == "__main__":
    main()
