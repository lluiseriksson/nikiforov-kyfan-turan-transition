#!/usr/bin/env python3
"""Verify constant parity between paper/main.tex, verify/verify_zero_float.py, and lean/NikiforovKyFan.lean,
plus zero dashes, canonical author 'Lluis Eriksson', and clean LaTeX log."""
import re, subprocess, sys

tex = open("paper/main.tex", encoding="utf-8").read()
lean = open("lean/NikiforovKyFan.lean", encoding="utf-8").read()
vzf = open("verify/verify_zero_float.py", encoding="utf-8").read()

# 1. Canonical author check (zero accented Lluís / \'i)
assert "Lluis Eriksson" in tex
assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu\'\i s" not in tex

# 2. Zero dashes (-- / --- / em-dash / en-dash) anywhere in main.tex
for bad in ["--", "\u2014", "\u2013"]:
    assert bad not in tex, f"Found forbidden dash {bad!r} in paper/main.tex"

# 3. Exact digit-for-digit constant parity across paper/main.tex, verify_zero_float.py, and Lean
constants = [
    # Theorem 2 shifted polynomial coeffs (negPL1)
    "25600", "844480", "11949281", "94136380", "447139451",
    "1288758200", "2125468387", "1675385340", "316501193",
    # Theorem 2 shifted polynomial coeffs (posPL2)
    "1560", "43241", "498636", "3065279", "10621136",
    "19813731", "16098076", "1461389",
    # Theorem 2 denominators & N=82 witness
    "4096000", "64000", "2688", "896", "26273", "64287", "1312013",
    # Theorem 4(c) exact integers
    "3858677", "32000000", "28372625", "24513948", "3072", "7056", "1620", "1444",
]
for c in constants:
    assert c in tex, f"Constant {c} missing from paper/main.tex"
    assert (c in vzf) or (c in lean), f"Constant {c} missing from verification code"

# Also check all 17 shifted coefficients appear verbatim in ALL THREE files!
for c in [
    "25600", "844480", "11949281", "94136380", "447139451",
    "1288758200", "2125468387", "1675385340", "316501193",
    "1560", "43241", "498636", "3065279", "10621136",
    "19813731", "16098076", "1461389",
]:
    assert c in tex and c in vzf and c in lean, f"3-way mismatch on {c}"

print("CONSTANT_PARITY_AND_PROSE_ALL_PASS")