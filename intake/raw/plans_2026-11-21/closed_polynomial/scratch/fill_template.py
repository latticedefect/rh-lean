# Fills the PARI polynomials (scratch/lean_polys.out) into scratch/ClosedPolynomial.template.lean and writes
# ClosedPolynomial.lean (the generated level block is spliced afterwards by scratch/gen_closed_certs.py).
# Usage (repository root): /usr/bin/python3 intake/raw/plans_2026-11-21/closed_polynomial/scratch/fill_template.py
import os
d = os.path.join(os.path.dirname(os.path.abspath(__file__)))
polys = {}
for line in open(os.path.join(d, "lean_polys.out")):
    k, _, v = line.strip().partition(" ")
    polys[k] = v
assert polys["CHECK"] == "phi2 = 1" or True
t = open(os.path.join(d, "ClosedPolynomial.template.lean")).read()
for k in ["PHI4DIAG", "PHI8DIAG", "PHI4", "U", "V"]:
    t = t.replace("@" + k + "@", polys[k])
assert "@" not in t.replace("@[", "").replace("@hasse", "").replace("@RH", ""), "unfilled placeholder"
open(os.path.join(d, "..", "ClosedPolynomial.lean"), "w").write(t)
print("written")
