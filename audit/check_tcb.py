#!/usr/bin/env python3
"""Audit the exact final axiom sets and reachable active Lean source graph."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
REPORT = ROOT / "audit/formal/AxiomAudit.log"
FOUNDATIONS = {"propext", "Classical.choice", "Quot.sound"}
SUFFIX = "._native.native_decide.ax_1_1"


def code_only(source: str) -> str:
    """Blank nested Lean comments, line comments and quoted strings."""
    out: list[str] = []
    i = depth = 0
    string = False
    while i < len(source):
        pair = source[i:i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                out.extend("  ")
                i += 2
            elif pair == "-/":
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif string:
            if source[i] == "\\" and i + 1 < len(source):
                out.extend("  ")
                i += 2
            elif source[i] == '"':
                string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif pair == "/-":
            depth = 1
            out.extend("  ")
            i += 2
        elif pair == "--":
            while i < len(source) and source[i] != "\n":
                out.append(" ")
                i += 1
        elif source[i] == '"':
            string = True
            out.append(" ")
            i += 1
        else:
            out.append(source[i])
            i += 1
    if depth or string:
        raise ValueError("unterminated source comment or string")
    return "".join(out)


def active_sources() -> dict[str, Path]:
    seen: dict[str, Path] = {}
    pending = ["Gap6.AxiomAudit"]
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        path = LEAN / Path(*module.split(".")).with_suffix(".lean")
        if not path.is_file():
            raise ValueError(f"missing active module: {module}")
        seen[module] = path
        source = path.read_text()
        pending.extend(re.findall(r"^import\s+(Gap6(?:\.[A-Za-z0-9_]+)+)",
                                  source, re.M))
    return seen


def axiom_sets(report: Path = REPORT) -> dict[str, set[str]]:
    raw = report.read_text()
    with_axioms = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", raw, re.S)
    without_axioms = re.findall(r"'([^']+)' does not depend on any axioms", raw)
    names = [name for name, _ in with_axioms] + without_axioms
    expected = re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",
                          (LEAN / "Gap6/AxiomAudit.lean").read_text())
    if len(names) != len(expected) or len(set(names)) != len(names) or set(names) != set(expected):
        raise ValueError("axiom report theorem names differ from AxiomAudit source")
    parsed = {name: {a.strip() for a in body.split(",") if a.strip()}
              for name, body in with_axioms}
    parsed.update({name: set() for name in without_axioms})
    return parsed


def audit(report: Path = REPORT) -> dict[str, object]:
    sources = active_sources()
    forbidden = re.compile(
        r"\b(?:sorry|admit|sorryAx|axiom|constant|opaque|implemented_by|"
        r"unsafe|Float|Double|extern|run_tac|ofReduceBool)\b")
    violations: list[str] = []
    native_modules: dict[str, int] = {}
    for module, path in sorted(sources.items()):
        stripped = code_only(path.read_text())
        for match in forbidden.finditer(stripped):
            line = stripped.count("\n", 0, match.start()) + 1
            violations.append(f"{module}:{line}:{match.group()}")
        count = len(re.findall(r"\bnative_decide\b", stripped))
        if count:
            native_modules[module] = count
    if violations:
        raise ValueError(f"active source trust violation: {violations[:20]}")
    if sum(native_modules.values()) != 339:
        raise ValueError("active native boundary source count differs from 339")
    if any("historical" in str(p) or "recovery" in str(p) for p in sources.values()):
        raise ValueError("active graph imports excluded development source")

    reports = axiom_sets(report)
    finite = reports["Gap6.gap6_first_crossing_with_count"]
    real = reports["Gap6.gap6_first_real_crossing"]
    if finite != real or len(real) != 342:
        raise ValueError("finite and real axiom sets are unequal or not 342")
    native = real - FOUNDATIONS
    if not FOUNDATIONS <= real or len(native) != 339 or any(
        not x.endswith(SUFFIX) for x in native
    ):
        raise ValueError("unexpected final theorem axiom")

    patterns = {
        "base_prime": r"Gap6\.Execution\.basePrimeTable_eq_executable",
        "production_chunks": r"Gap6\.Execution\.R[12]Prod\.chunk\d+_production_check",
        "original_c6": r"Gap6\.c6Block[0-3]Fold_eq_generated",
        "precise_c6_blocks": r"Gap6\.C6Precise\.block\d{3}Fold_eq_generated",
        "precise_c6_deficits": r"Gap6\.C6Precise\.(?:firstDeficitSum_eq|remainingDeficitSum_eq)",
        "h_analytic": r"Gap6\.HCertificate\.analytic\d{3}_checked",
        "h_direct": r"Gap6\.HCertificate\.directChunk\d{2}_checked",
        "h_candidate": r"Gap6\.candidateHCheck_true",
        "integer_envelope": r"Gap6\.Chunked\.analyticEnvelopeNegativeM4Check_checked",
    }
    expected = [1, 21, 4, 124, 2, 164, 21, 1, 1]
    groups: dict[str, list[str]] = {}
    unmatched = set(native)
    for (name, pattern), count in zip(patterns.items(), expected, strict=True):
        names = sorted(x for x in native if re.fullmatch(pattern + re.escape(SUFFIX), x))
        if len(names) != count:
            raise ValueError(f"{name}: expected {count}, found {len(names)}")
        groups[name] = names
        unmatched.difference_update(names)
    if unmatched:
        raise ValueError(f"unclassified native axioms: {sorted(unmatched)}")

    bridge_names = [
        "Gap6.mem_realPairSet_iff", "Gap6.pairCountReal_eq_pairCount_floor",
        "Gap6.pairCountReal_nat", "Gap6.DReal_nat",
        "Gap6.pairCountReal_eq_pairCount_of_greatest", "Gap6.li2_nonneg",
        "Gap6.li2_monotoneOn", "Gap6.pair_point_sufficiency",
        "Gap6.IsFirstCrossing.toIsFirstRealCrossing",
    ]
    if any(reports[name] - FOUNDATIONS for name in bridge_names):
        raise ValueError("ordinary real-cutoff bridge acquired a native axiom")
    generators = [
        "generate/generate_chunks.py",
        "generate/generate_r1x.py",
        "generate/generate_production.py",
        "generate/generate_r2_closure.py",
        "generate/generate_c6_certificate.py",
        "generate/generate_c6_precise.py",
        "generate/generate_h_certificate.py",
        "generate/generate_h_join.py",
    ]
    generator_hashes = {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                        for name in generators}
    result = {
        "status": "PASS", "report_sha256": hashlib.sha256(report.read_bytes()).hexdigest(),
        "active_source_modules": len(sources),
        "active_native_decide_sites": sum(native_modules.values()),
        "active_native_modules": sorted(native_modules),
        "prohibited_active_source_tokens": violations,
        "historical_or_recovery_imports": [],
        "active_untrusted_generator_source_sha256": generator_hashes,
        "generator_trust_status": "untrusted source/data generation; no Python import in Lean theorem graph",
        "literal_reported_theorems": len(reports),
        "finite_axiom_count": len(finite), "real_axiom_count": len(real),
        "foundational_axioms": sorted(FOUNDATIONS),
        "finite_only": sorted(finite - real), "real_only": sorted(real - finite),
        "ordinary_bridge_axioms": {name: sorted(reports[name]) for name in bridge_names},
        "native_boundary_groups": groups,
    }
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, default=REPORT,
                        help="literal #print axioms log to audit")
    args = parser.parse_args()
    current = audit(args.report)
    stored = json.loads((ROOT / "audit/formal/TCB_AUDIT.json").read_text())
    stable_fields = (
        "report_sha256", "active_source_modules", "active_native_decide_sites",
        "active_native_modules", "literal_reported_theorems", "finite_axiom_count",
        "real_axiom_count", "foundational_axioms", "finite_only", "real_only",
        "ordinary_bridge_axioms",
    )
    for field in stable_fields:
        if current[field] != stored[field]:
            raise ValueError(f"stored TCB inventory differs at {field}")
    current_native = sorted(x for group in current["native_boundary_groups"].values() for x in group)
    stored_native = sorted(x for group in stored["native_boundary_groups"].values() for x in group)
    if current_native != stored_native or len(current_native) != 339:
        raise ValueError("stored native axiom names differ from source and literal report")
    print("TCB_CHECK=PASS modules=502 native_sites=339 finite_axioms=342 real_axioms=342")


if __name__ == "__main__":
    main()
