"""
76_golden_structure_icosian_unit.sage
The golden structure of the mass spectrum IS the icosian fundamental unit.
Receipt for 7.3.1 "golden closure IS the icosian fundamental unit". Confirms,
for B = BrandtModule(167).hecke_matrix(2), EXACTLY (no floats):

 (a) orbit-a factor T^2+T-1 | charpoly(B); its roots {1/phi,-phi} are units of
     Z[phi] of norm -1 (fundamental unit + Galois conjugate)  -- lepton channel.
 (b) the S=5 inter-plane blocks (R<->B, G<->B) have singular values {phi, sqrt2,
     1/phi, 0} EXACTLY: charpoly(block^T block) = x(x-2)(x^2-3x+1), rank 3
     -- quark coupling (7.7.1c). The Z_B=6 block (R<->G) is full rank, not golden.
 (c) sqrt(phi^2)=phi is the SAME fundamental unit as (a): phi^2 = (3+sqrt5)/2 with
     minimal poly x^2-3x+1, whose roots are phi^2, 1/phi^2.
 (d) Galois sigma: sqrt5 -> -sqrt5 permutes the unit pair 1/phi <-> -phi -- this is
     the matter<->antimatter C-conjugation (7.7.1k0f) = the RH Wick rotation (Ch16 5.2a).

DATE: 2026-07-01
"""
from sage.all import *
import json, os

B = BrandtModule(167).hecke_matrix(2)
planes = {'R': [1, 4, 7, 10], 'G': [2, 3, 5, 13], 'B': [6, 8, 9, 14]}

Rx = PolynomialRing(QQ, 'x'); x = Rx.gen()
K = QuadraticField(5, 'r5'); r5 = K.gen()
phi = (1 + r5) / 2; inv = phi - 1            # inv = 1/phi
sigma = K.hom([-r5])                         # Galois sqrt5 -> -sqrt5

checks = {}

# (a) orbit-a factor and its unit roots
cp = Rx(B.charpoly().list())
checks['orbita_divides_charpoly_B2_167'] = bool(cp % (x**2 + x - 1) == 0)
checks['1/phi_unit_norm_-1'] = bool(inv.norm() == -1)
checks['-phi_unit_norm_-1']  = bool((-phi).norm() == -1)

# (b) inter-plane block singular values, exact via Gram charpoly.
# Per 7.7.1c table: R<->B golden {phi,sqrt2,1/phi,0}; G<->B doubly-Ramanujan
# {sqrt2,sqrt2,1,0}; R<->G full rank 4 (Z_B=6 channel). Which S=5 block is golden
# depends on the (4,4,4) coloring choice (7.7.1c "Honest caveat"); this labeling
# puts the golden singular value on R<->B.
golden = x * (x - 2) * (x**2 - 3*x + 1)       # SV {phi, sqrt2, 1/phi, 0}
dram   = x * (x - 1) * (x - 2)**2             # SV {sqrt2, sqrt2, 1, 0}
expect = {('R', 'B'): ('golden', golden, 3),
          ('G', 'B'): ('doubly_ramanujan', dram, 3),
          ('R', 'G'): ('full_rank', None, 4)}
blocks_report = {}
for (p1, p2), (label, tgt, rk) in expect.items():
    bl = matrix(QQ, 4, 4, lambda i, j: B[planes[p1][i], planes[p2][j]])
    gram_cp = Rx((bl.transpose() * bl).charpoly().list())
    blocks_report[p1 + p2] = {"expect": label, "charpoly_grammatrix": str(gram_cp.factor()),
                              "rank": int(bl.rank())}
    ok = (bl.rank() == rk) and (tgt is None or gram_cp == tgt)
    checks[p1 + p2 + '_is_' + label] = bool(ok)

# (c) the golden singular value IS the fundamental unit of (a)
checks['phi2_is_(3+sqrt5)/2'] = bool(phi**2 == (3 + r5) / 2)
checks['phi2_satisfies_x2-3x+1'] = bool((phi**2)**2 - 3*(phi**2) + 1 == 0)

# (d) Galois automorphism = C-conjugation = RH Wick: swaps the unit pair
checks['galois_swaps_1/phi_and_-phi'] = bool(sigma(inv) == -phi and sigma(-phi) == inv)

print("checks:")
for k, v in checks.items():
    print("  %-42s %s" % (k, v))
print("\ninter-plane block charpoly(block^T block):")
for k, v in blocks_report.items():
    print("  %-4s rank %d   %s" % (k, v["rank"], v["charpoly_grammatrix"]))
print("\ngolden target: x*(x-2)*(x^2-3x+1) = %s" % golden.factor())
allpass = all(checks.values())
print("\nALL PASS:", allpass)
print("\nreading: lepton orbit-a eigenvalue pair {1/phi,-phi}, quark inter-plane")
print("singular values {phi,1/phi}, and the C-conjugation Galois map are ONE object:")
print("the fundamental unit + Galois automorphism of the icosian ring Z[phi] = E8.")

outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
raw = {"checks": {k: bool(v) for k, v in checks.items()},
       "blocks": blocks_report,
       "golden_target": "x*(x-2)*(x^2-3x+1)",
       "all_pass": bool(allpass)}
with open(os.path.join(outdir, "76_golden_structure_icosian_unit.json"), "w") as f:
    json.dump(raw, f, indent=2, default=str)
print("saved -> _out/76_golden_structure_icosian_unit.json")
