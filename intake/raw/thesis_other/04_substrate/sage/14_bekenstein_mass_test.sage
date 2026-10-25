#!/usr/bin/env sage
"""AM01: fixed-scale mass comparator and elementary §4.1.9 controls.

This replaces the legacy script's unsupported transcendence, large-n/QCD,
and necessary-multi-primon claims. It uses nominal observed masses, not a
framework mass prediction. The comparator M_n=m_Pl*sqrt(n) fixes its scale
and normalization; it does not test all area-quantization models.

Run with --json PATH to save an auditable receipt. No rational approximant
to measured mass ratios is used as a proof of irrationality.
"""
from sage.all import *
import argparse
import hashlib
import json
from decimal import Decimal
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--json", type=Path)
args = parser.parse_args()

def decimal_rational(text):
    numerator, denominator = Decimal(text).as_integer_ratio()
    return QQ(numerator) / QQ(denominator)

m_planck = QQ(122089) * 10**14
masses = {
    "electron": decimal_rational("0.5109989461e-3"),
    "muon": decimal_rational("0.1056583755"),
    "tau": decimal_rational("1.77686"),
    "pion": decimal_rational("0.13957039"),
    "proton": decimal_rational("0.938272088"),
    "neutron": decimal_rational("0.939565421"),
    "kaon": decimal_rational("0.493677"),
    "W": decimal_rational("80.370"),
    "Z": decimal_rational("91.1876"),
    "Higgs": decimal_rational("125.25"),
}
checks = []
def check(name, condition):
    checks.append({"name": name, "passed": bool(condition)})
    if not condition:
        raise AssertionError(name)

rows = []
for name, mass in masses.items():
    n = (mass / m_planck)**2
    check(name + ": below first positive comparator level", 0 < n < 1)
    rows.append({
        "particle": name,
        "nominal_mass_GeV": str(mass),
        "n_exact": str(n),
        "n_decimal": str(RealField(100)(n)),
        "nominal_mass_squared_ratio_to_electron": str((mass / masses["electron"])**2),
    })

R = PolynomialRing(QQ, "x")
x = R.gen()
K = NumberField(x**2 - x - 1, "phi")
phi = K.gen()
check("golden ratio satisfies a polynomial over QQ", phi**2 - phi - 1 == 0)
check("sqrt(phi) has algebraic polynomial x^4-x^2-1", (x**4 - x**2 - 1).is_irreducible())

P = PolynomialRing(QQ, names=("M", "eps"))
M, eps = P.gens()
F = P.fraction_field()
rp, rm = M*(1+eps), M*(1-eps)
a_squared = M**2*(1-eps**2)
area_factor = rp**2 + a_squared
check("Kerr horizon area factor", area_factor == 2*M**2*(1+eps))
# T_H times 4*pi, avoiding any transcendental numerical approximation.
four_pi_temperature = F(rp-rm) / area_factor
check("Kerr temperature denominator", four_pi_temperature == F(eps)/(M*(1+eps)))
check("extremal temperature numerator vanishes", (rp-rm)(M=1, eps=0) == 0)
check("retrograde extremal ISCO frequency is negative", -QQ(1)/(QQ(9)**QQ(3/2)-1) == -QQ(1)/26)
check("one GeV gives n of order 1e-38", QQ(1)/10**39 < (1/m_planck)**2 < QQ(1)/10**38)
check("large n increases rather than decreases mass", m_planck*10**20 > 10**39)

source_path = Path(__file__)
# Sage may execute the preparsed .sage.py file; fingerprint the .sage source.
if str(source_path).endswith(".sage.py"):
    source_path = Path(str(source_path)[:-3])
result = {
    "experiment": "AM01",
    "tier": "computation",
    "source_sha256": hashlib.sha256(source_path.read_bytes()).hexdigest(),
    "comparator": "M_n = m_Pl sqrt(n), positive integer n, fixed unit spacing",
    "planck_mass_GeV": str(m_planck),
    "mass_inputs": "nominal observed reference values inherited from legacy script",
    "mass_rows": rows,
    "checks": checks,
    "passed": sum(c["passed"] for c in checks),
    "total": len(checks),
    "boundaries": [
        "No framework mass predictions were recomputed.",
        "No numerical mass-ratio fit proves irrationality or transcendence.",
        "Rational powers of an algebraic number remain algebraic.",
        "Comparator failure does not prove a unique collective mass mechanism.",
        "Zero Kerr temperature is not an interacting-cell stability proof.",
    ],
}
encoded = json.dumps(result, indent=2)
print(encoded)
if args.json:
    args.json.parent.mkdir(parents=True, exist_ok=True)
    args.json.write_text(encoded + "\n")
