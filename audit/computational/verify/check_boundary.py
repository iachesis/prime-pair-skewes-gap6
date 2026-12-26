#!/usr/bin/env python3
"""Check saved boundary records with exact arithmetic and bounded division."""

from __future__ import annotations

import csv
import json
from fractions import Fraction
from math import isqrt
from pathlib import Path


DATA = Path(__file__).resolve().parents[1] / "data"


def rows(name: str) -> list[dict[str, str]]:
    with (DATA / name).open(newline="", encoding="utf-8") as source:
        return list(csv.DictReader(source))


def document(name: str) -> dict:
    return json.loads((DATA / name).read_text(encoding="utf-8"))


def fnv(data: bytes) -> str:
    value = 1469598103934665603
    for byte in data:
        value = ((value ^ byte) * 1099511628211) & ((1 << 64) - 1)
    return str(value)


def dyadic(row: dict[str, str], prefix: str, end: str) -> Fraction:
    numerator = int(row[f"{prefix}_{end}_num"])
    exponent = int(row[f"{prefix}_{end}_exp"])
    return Fraction(numerator) * (2**exponent if exponent >= 0 else Fraction(1, 2 ** -exponent))


def prime_by_division(n: int) -> bool:
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def main() -> None:
    boundary = document("enumeration/final_boundary.json")
    minimality = document("minimality_certificate.json")
    certificate = document("boundary_certificate.json")
    assert certificate["status"] == "PASS"
    for key, filename in (
        ("c6_certificate_fnv1a64", "C6_CERTIFICATE.json"),
        ("c6_crosscheck_fnv1a64", "C6_CROSSCHECK.json"),
    ):
        assert certificate["accepted_e1"][key] == fnv((DATA / filename).read_bytes())
    assert certificate["accepted_e2"]["final_boundary_fnv1a64"] == fnv(
        (DATA / "enumeration/final_boundary.json").read_bytes()
    )
    assert certificate["accepted_e3"]["manifest_fnv1a64"] == fnv(
        (DATA / "minimality_certificate.json").read_bytes()
    )
    values = certificate["boundary_values"]
    previous, candidate = int(values["previous_lower"]), int(values["candidate_lower"])
    assert int(values["previous_upper"]) == previous + 6
    assert int(values["candidate_upper"]) == candidate + 6
    assert previous == int(boundary["previous_global_lower_member"])
    assert candidate == int(boundary["last_global_lower_member"])
    assert int(boundary["final_total_pair_count"]) == 1416008996
    assert int(boundary["previous_global_cumulative_count"]) == 1416008995
    assert int(minimality["prior_event_coverage_count"]) == 1416008995

    primes = rows("boundary_primality.csv")
    expected = dict(zip(
        ("PREVIOUS_LOWER", "PREVIOUS_UPPER", "CANDIDATE_LOWER", "CANDIDATE_UPPER"),
        (previous, previous + 6, candidate, candidate + 6), strict=True,
    ))
    assert len(primes) == 4 and {row["role"] for row in primes} == set(expected)
    for row in primes:
        n = expected[row["role"]]
        assert int(row["n"]) == n and int(row["floor_sqrt"]) == isqrt(n)
        assert int(row["first_tested_d"]) == 2
        assert int(row["final_tested_d"]) == isqrt(n)
        assert int(row["divisor_test_count"]) == isqrt(n) - 1
        assert row["first_divisor"] == "" and row["status"] == "PRIME"
        assert prime_by_division(n)

    adjacency = rows("local_adjacency.csv")
    assert len(adjacency) == candidate - previous - 1 == 83
    assert certificate["local_adjacency"]["lower_exclusive"] == str(previous)
    assert certificate["local_adjacency"]["upper_exclusive"] == str(candidate)
    assert certificate["local_adjacency"]["tested_lower_member_count"] == str(len(adjacency))
    for p, row in zip(range(previous + 1, candidate), adjacency, strict=True):
        assert int(row["p"]) == p and int(row["p_plus_6"]) == p + 6
        assert row["pair6"] == "false"
        for key, n in (("p", p), ("p_plus_6", p + 6)):
            status = row[f"{key}_status"]
            divisor = row[f"{key}_first_divisor"]
            if status == "PRIME":
                assert divisor == "" and prime_by_division(n)
            elif status == "COMPOSITE":
                assert divisor and 2 <= int(divisor) <= isqrt(n) and n % int(divisor) == 0
            else:
                assert status == "NOT_TESTED" and divisor == ""
        assert row["p_status"] == "COMPOSITE" or row["p_plus_6_status"] == "COMPOSITE"

    signs = rows("boundary_discrepancy.csv")
    assert len(signs) == 2 and [row["role"] for row in signs] == ["PREVIOUS", "CANDIDATE"]
    for row, p, count, sign in zip(
        signs, (previous, candidate), (1416008995, 1416008996), (-1, 1), strict=True
    ):
        assert int(row["p"]) == p and int(row["cumulative_count"]) == count
        assert row["status"] == row["sign_pass"] == row["mpfr_overlap"] == "PASS"
        lower, upper = dyadic(row, "D", "lower"), dyadic(row, "D", "upper")
        m_lower, m_upper = dyadic(row, "mpfr_D", "lower"), dyadic(row, "mpfr_D", "upper")
        assert lower <= upper and m_lower <= m_upper
        assert max(lower, m_lower) <= min(upper, m_upper)
        if sign < 0:
            assert upper < 0
        else:
            assert lower > 0
        assert row["required_sign"] == ("STRICT_NEGATIVE" if sign < 0 else "STRICT_POSITIVE")
        recorded = certificate["boundary_discrepancy"][
            "predecessor_arb_D" if sign < 0 else "candidate_arb_D"
        ]
        for end in ("lower", "upper"):
            assert row[f"D_{end}_num"] == recorded[f"{end}_num"]
            assert row[f"D_{end}_exp"] == recorded[f"{end}_exp"]
    assert certificate["four_prime_pass"] is True
    assert certificate["local_adjacency"]["intervening_pair6_count"] == "0"
    assert certificate["boundary_discrepancy"]["predecessor_strict_negative"] is True
    assert certificate["boundary_discrepancy"]["candidate_strict_positive"] is True
    print("BOUNDARY_CHECK=PASS primes=4 intervening_pairs=0 signs=negative,positive")


if __name__ == "__main__":
    main()
