#!/usr/bin/env python3
"""Exact, float-free validation of the saved coefficient enclosures."""

from __future__ import annotations

import json
import re
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
AUDIT = ROOT / "audit" / "computational"
EVIDENCE = AUDIT / "data"
SOURCE = AUDIT / "src"


def exact_integer(value: object, label: str) -> int:
    if not isinstance(value, str) or re.fullmatch(r"-?(0|[1-9][0-9]*)", value) is None:
        raise AssertionError(f"{label} is not a decimal integer string")
    return int(value, 10)


def dyadic(value: object, label: str) -> Fraction:
    if not isinstance(value, dict):
        raise AssertionError(f"{label} is not an object")
    numerator = exact_integer(value.get("numerator"), f"{label}.numerator")
    exponent = exact_integer(value.get("exponent2"), f"{label}.exponent2")
    return Fraction(numerator) * (
        2**exponent if exponent >= 0 else Fraction(1, 2 ** (-exponent))
    )


def rational(value: object, label: str) -> Fraction:
    if not isinstance(value, dict):
        raise AssertionError(f"{label} is not an object")
    numerator = exact_integer(value.get("numerator"), f"{label}.numerator")
    denominator = exact_integer(value.get("denominator"), f"{label}.denominator")
    if denominator <= 0:
        raise AssertionError(f"{label}.denominator is not positive")
    return Fraction(numerator, denominator)


def interval(value: object, label: str) -> tuple[Fraction, Fraction, Fraction]:
    if not isinstance(value, dict):
        raise AssertionError(f"{label} is not an object")
    lower = dyadic(value.get("lower"), f"{label}.lower")
    upper = dyadic(value.get("upper"), f"{label}.upper")
    width = dyadic(value.get("width"), f"{label}.width")
    if lower > upper:
        raise AssertionError(f"{label} is inverted")
    if width != upper - lower:
        raise AssertionError(f"{label}.width is not upper-lower")
    if width < 0:
        raise AssertionError(f"{label}.width is negative")
    return lower, upper, width


def assert_common_metadata(certificate: dict, label: str) -> None:
    if certificate.get("status") != "PASS":
        raise AssertionError(f"{label} did not report PASS")
    if certificate.get("normalization") != "C6 = 4 * Ctp":
        raise AssertionError(f"{label} has the wrong normalization")
    if certificate.get("historical_decimal_consumed") is not False:
        raise AssertionError(f"{label} consumed a historical decimal")
    if certificate.get("historical_code_consumed") is not False:
        raise AssertionError(f"{label} consumed prior code")


def main() -> None:
    arb = json.loads((EVIDENCE / "C6_CERTIFICATE.json").read_text())
    mpfr = json.loads((EVIDENCE / "C6_CROSSCHECK.json").read_text())
    assert_common_metadata(arb, "Arb certificate")
    assert_common_metadata(mpfr, "MPFR cross-check")

    arb_lower, arb_upper, arb_width = interval(arb["C6_enclosure"], "Arb C6")
    mpfr_lower, mpfr_upper, mpfr_width = interval(
        mpfr["C6_enclosure"], "MPFR C6"
    )
    target = Fraction(1, 2**40)
    if not arb_width <= target or not mpfr_width <= target:
        raise AssertionError("C6 width target failed")
    if arb.get("width_le_2^-40") is not True:
        raise AssertionError("Arb width flag failed")
    if mpfr.get("width_le_2^-40") is not True:
        raise AssertionError("MPFR width flag failed")
    if arb_lower > mpfr_upper or mpfr_lower > arb_upper:
        raise AssertionError("Arb and MPFR intervals are disjoint")
    if mpfr.get("overlap_with_arb") is not True:
        raise AssertionError("MPFR overlap flag failed")

    for label, certificate in (("Arb", arb), ("MPFR", mpfr)):
        tail = rational(
            certificate["outer_tail_enclosure"]["upper_rational"],
            f"{label} outer tail",
        )
        inner = rational(
            certificate["aggregate_inner_tail_enclosure"]["upper_rational"],
            f"{label} inner tail",
        )
        if tail < 0 or inner < 0:
            raise AssertionError(f"{label} tail bound is negative")
        if rational(
            certificate["outer_tail_enclosure"]["lower"],
            f"{label} outer lower",
        ) != 0:
            raise AssertionError(f"{label} outer tail lower is not zero")
        if rational(
            certificate["aggregate_inner_tail_enclosure"]["lower"],
            f"{label} inner lower",
        ) != 0:
            raise AssertionError(f"{label} inner tail lower is not zero")

    expected_pins = {
        "flint": "3.6.0",
        "mpfr": "4.2.2",
        "gmp": "6.3.0",
    }
    for name, version in expected_pins.items():
        if arb["dependency_identities"][name]["version"] != version:
            raise AssertionError(f"Arb {name} pin mismatch")
        if name in mpfr["dependency_identities"] and name != "flint":
            if mpfr["dependency_identities"][name]["version"] != version:
                raise AssertionError(f"MPFR {name} pin mismatch")

    for source in sorted(SOURCE.glob("certify_c6*.cpp")):
        text = source.read_text()
        if "historical" + "/" in text:
            raise AssertionError(f"{source} names a prohibited historical path")
        if re.search(r"[0-9]\.[0-9]{8,}", text):
            raise AssertionError(f"{source} contains a decimal numerical constant")

    if mpfr["self_tests"].get("final_arb_mpfr_overlap") is not True:
        raise AssertionError("cross-check self-test did not pass")
    print("COEFFICIENT_CHECK=PASS")


if __name__ == "__main__":
    main()
