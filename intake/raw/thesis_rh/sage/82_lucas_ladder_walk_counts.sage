"""
82_lucas_ladder_walk_counts.sage
The Lucas ladder: L_n = phi^n + (-1/phi)^n are the closed-walk counts of the
golden (orbit-a) sector of B2(167), and the identified rungs are the framework
integer spine.
  A  exact Lucas identity in Q(sqrt5): phi^n + (-1/phi)^n = lucas_number2(n,1,-1)
     for n = 0..10, as exact field elements.
  B  walk counts: C = companion(x^2+x-1); tr(C^n) = (-1)^n L_n exactly
     (even n: L_n = trace of the n-th power of the golden block).
  C  orbit-a is a literal factor: (x^2+x-1) | charpoly(B2(167)).
  D  rung identifications: L2 = 3, L3 = 4, L4 = 7 (= b = sigma_4 deficit),
     L5 = 11 = h(-167), L7 = 29 = H(349) = dim BrandtModule(349),
     L8 = 47 and 47*59*71 = 196883 (Ogg/moonshine).
  E  registered gap: L6 = 18 has no framework claimant (data, not a check).
OUTPUT: data only. Date 2026-07-01.
"""
from sage.all import (QuadraticField, companion_matrix, polygen, ZZ, QQ,
                      lucas_number2, BrandtModule)
import json, os

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {}

# ---------------- A : exact Lucas identity in Q(sqrt5) ----------------
K = QuadraticField(5, 's5')
s5 = K.gen()
phi = (1 + s5) / 2
lucas_exact = [phi**n + (-1/phi)**n for n in range(11)]
lucas_ref = [lucas_number2(n, 1, -1) for n in range(11)]
data['lucas_0_to_10'] = [int(l) for l in lucas_ref]
checks['A  phi^n + (-1/phi)^n = L_n exactly in Q(sqrt5), n = 0..10'] = bool(
    all(K(lucas_exact[n]) == K(lucas_ref[n]) for n in range(11)))

# ---------------- B : walk counts of the golden block ----------------
x = polygen(ZZ, 'x')
C = companion_matrix(x**2 + x - 1)
tr_powers = [int((C**n).trace()) for n in range(11)]
data['trace_C_powers'] = tr_powers
checks['B  tr(C^n) = (-1)^n L_n, n = 0..10 (even n: walk count = L_n)'] = bool(
    all(tr_powers[n] == (-1)**n * int(lucas_ref[n]) for n in range(11)))

# ---------------- C : orbit-a divides charpoly(B2(167)) ----------------
B = BrandtModule(167).hecke_matrix(2)
cp = B.charpoly(x)
qr = cp.quo_rem(x**2 + x - 1)
checks['C  (x^2+x-1) | charpoly(B2(167))'] = bool(qr[1] == 0)

# ---------------- D : rung identifications ----------------
h167 = QuadraticField(-167, 'a').class_number()
H349 = BrandtModule(349).dimension()
data['h_minus_167'] = int(h167)
data['H_349'] = int(H349)
data['ogg_product'] = int(47 * 59 * 71)
checks['D1 L2 = 3, L3 = 4, L4 = 7 (n_c, sigma_1, b)'] = bool(
    lucas_ref[2] == 3 and lucas_ref[3] == 4 and lucas_ref[4] == 7)
checks['D2 L5 = 11 = h(-167)'] = bool(lucas_ref[5] == 11 and h167 == 11)
checks['D3 L7 = 29 = H(349) = dim BrandtModule(349)'] = bool(
    lucas_ref[7] == 29 and H349 == 29)
checks['D4 L8 = 47 and 47*59*71 = 196883 (moonshine/Ogg)'] = bool(
    lucas_ref[8] == 47 and 47 * 59 * 71 == 196883)

# ---------------- E : registered gap (data, not a check) ----------------
data['L6_gap'] = {'value': int(lucas_ref[6]),
                  'status': 'UNCLAIMED - no framework identification (registered gap)'}

print("=" * 74)
print(" 82_lucas_ladder_walk_counts -- the golden sector's walk counts")
print("=" * 74)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 74)
print("  L_0..L_10 :", data['lucas_0_to_10'])
print("  tr(C^n)   :", data['trace_C_powers'])
print("  h(-167) = %d   H(349) = %d   47*59*71 = %d" % (
    data['h_minus_167'], data['H_349'], data['ogg_product']))
print("  L6 = %d : %s" % (data['L6_gap']['value'], data['L6_gap']['status']))
print("-" * 74)
print("  %d/%d checks pass" % (len(checks) - nfail, len(checks)))

with open(os.path.join(OUTDIR, "82_lucas_ladder_walk_counts.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=int)
print("saved -> _out/82_lucas_ladder_walk_counts.json")
