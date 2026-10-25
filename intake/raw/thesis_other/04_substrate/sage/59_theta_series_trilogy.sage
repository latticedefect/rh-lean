# =============================================================================
# 59_theta_series_trilogy.sage
# Grab the ACTUAL theta series (shell counts by norm^2) of A2, D4, E8 by direct
# enumeration, and read off the divisor-sum trilogy of schmidt2026 (4.4.4):
#     kappa(n,d) = |unit group| * (divisor sum),  exponents 0,1,3.
# Leading factors 6 (A2), 24 (D4), 240 (E8). Candidate divisor forms:
#     A2 (exp 0): 6 * sum_{d|n} chi3(d)            (chi3 = character mod 3)
#     D4 (exp 1): 24 * sigma_1(odd part of n)      (2-adic Hurwitz correction)
#     E8 (exp 3): 240 * sigma_3(n)                 (Theta_E8 = E4)
# READ which candidate fits; do not assume.
#
# No Ricci flow involved -- this is classical lattice shell-counting.
# Raw -> _out/59_theta_series_trilogy.json.
# DATE: 2026-07-01
# =============================================================================

from sage.all import *
from itertools import product
from collections import Counter
import json, os

def shell_counts(vec_iter, max_norm2):
    c = Counter()
    for v in vec_iter:
        N = sum(x*x for x in v)
        if 0 < N <= max_norm2:
            c[Integer(N)] += 1
    return c

# --- coordinate models -------------------------------------------------------
def A2_vecs(B):                        # sum-zero in Z^3 (hexagonal)
    for x in product(range(-B, B+1), repeat=3):
        if sum(x) == 0:
            yield x
def D4_vecs(B):                        # even coordinate-sum in Z^4
    for x in product(range(-B, B+1), repeat=4):
        if sum(x) % 2 == 0:
            yield x
def E8_vecs(B):                        # Z^8 even-sum  +  (Z+1/2)^8 even-sum
    for x in product(range(-B, B+1), repeat=8):
        if sum(x) % 2 == 0:
            yield tuple(Integer(t) for t in x)
    half = [QQ(a) + QQ(1)/2 for a in range(-B-1, B+1)]
    for x in product(half, repeat=8):
        if sum(x) in ZZ and Integer(sum(x)) % 2 == 0:
            yield x

# --- candidate divisor forms -------------------------------------------------
def chi3(d):  return [0, 1, -1][d % 3]
def A2_form(n): return sum(chi3(d) for d in divisors(n))
def odd_part(n):
    m = Integer(n)
    while m % 2 == 0: m //= 2
    return m
def D4_form(n): return sigma(odd_part(n), 1)
def E8_form(n): return sigma(n, 3)

# --- grab the thetas ---------------------------------------------------------
cA2 = shell_counts(A2_vecs(7),  48)     # norm^2 up to 48  -> n up to 24
cD4 = shell_counts(D4_vecs(5),  32)     # norm^2 up to 32  -> n up to 16
cE8 = shell_counts(E8_vecs(2),  4)      # norm^2 2,4 (kissing 240, shell-2 2160)

def theta_by_index(counter, nmax):
    return [(n, int(counter.get(2*n, 0))) for n in range(1, nmax+1)]

thA2 = theta_by_index(cA2, 20)
thD4 = theta_by_index(cD4, 12)
thE8 = theta_by_index(cE8, 2)

print("n :  A2 r(2n)  /6   6*chi3sum   |  D4 r(2n)  /24  24*sig1(odd)  |  E8 r(2n)   240*sig3")
print("-"*96)
okA2 = okD4 = okE8 = True
for n in range(1, 13):
    rA2 = int(cA2.get(2*n, 0)); rD4 = int(cD4.get(2*n, 0)); rE8 = int(cE8.get(2*n, 0))
    fA2, fD4, fE8 = 6*A2_form(n), 24*D4_form(n), 240*E8_form(n)
    if rA2 != fA2: okA2 = False
    if rD4 != fD4: okD4 = False
    if n <= 2 and rE8 != fE8: okE8 = False
    e8cell = ("%8d  %8d" % (rE8, fE8)) if n <= 2 else "     -         -"
    print("%2d:  %8d  %3d   %8d   |  %8d  %3d   %9d    | %s" %
          (n, rA2, rA2//6 if rA2 else 0, fA2, rD4, rD4//24 if rD4 else 0, fD4, e8cell))

print("\nA2  r(2n) == 6 * sum chi3(d)        (exp 0) : %s" % okA2)
print("D4  r(2n) == 24 * sigma_1(odd part)  (exp 1) : %s" % okD4)
print("E8  r(2n) == 240 * sigma_3(n)        (exp 3) : %s  [kissing+shell2 only; full via E4 in script 58]" % okE8)
print("\nkissing (n=1): A2=%d  D4=%d  E8=%d" %
      (int(cA2.get(2,0)), int(cD4.get(2,0)), int(cE8.get(2,0))))

# --- save raw ---------------------------------------------------------------
outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
raw = {
    "A2_theta_r2n":  {int(n): int(r) for n, r in thA2},
    "D4_theta_r2n":  {int(n): int(r) for n, r in thD4},
    "E8_theta_r2n":  {int(n): int(r) for n, r in thE8},
    "A2_form_6_chi3sum": {int(n): int(6*A2_form(n)) for n in range(1, 21)},
    "D4_form_24_sig1odd":{int(n): int(24*D4_form(n)) for n in range(1, 13)},
    "E8_form_240_sig3":  {int(n): int(240*E8_form(n)) for n in range(1, 6)},
    "A2_matches_exp0": bool(okA2),
    "D4_matches_exp1": bool(okD4),
    "E8_matches_exp3": bool(okE8),
    "kissing": {"A2": int(cA2.get(2,0)), "D4": int(cD4.get(2,0)), "E8": int(cE8.get(2,0))},
}
with open(os.path.join(outdir, "59_theta_series_trilogy.json"), "w") as f:
    json.dump(raw, f, indent=2, default=int)
print("\nsaved -> _out/59_theta_series_trilogy.json")
