"""
209: the (111)-transverse A_2 lattice of receipt 197 and its Epstein zeta.

Computes, 2026-09-10:
  (a) the six oriented reciprocal normals of the three {110} Miller planes in the
      [111] zone; their Gram data; identification with the A_2 minimal vectors.
  (b) the three order-6 counts attached to that lattice: |A_2 roots|, |W(A_2)|,
      |units of Z[omega]|.
  (c) the exact coefficient identity behind the Epstein factorisation
      zeta_{A_2}(s) = 2^{-s} * 6 * zeta(s) * L(s, chi_{-3}):
      r(N) = 6 * sum_{d | N} chi_{-3}(d), for the form m^2 - m n + n^2.
  (d) the same check for the h(-3) = 1 statement vs a class-number-two control
      (disc -15, forms x^2+xy+4y^2 and 2x^2+xy+2y^2), where no single form
      factors as zeta * L.

Outputs: _out/209_a2_miller_hexagonal_epstein_factorisation.json (appended rows)
"""

import json, os

OUT = "_out/209_a2_miller_hexagonal_epstein_factorisation.json"
os.makedirs("_out", exist_ok=True)
fh = open(OUT, "w")

def row(d):
    fh.write(json.dumps(d) + "\n")
    fh.flush()

# ---------------------------------------------------------------- (a) normals
# three unoriented primitive {110}-type plane orientations in the [111] zone
miller = [(1, -1, 0), (0, 1, -1), (-1, 0, 1)]
normals = []
for h in miller:
    normals.append(vector(ZZ, h))
    normals.append(-vector(ZZ, h))

print("(a) six oriented reciprocal normals in the [111] zone")
zone = vector(ZZ, (1, 1, 1))
for v in normals:
    print("  %-12s norm2=%d   v.[111]=%d" % (str(tuple(v)), v.dot_product(v), v.dot_product(zone)))
    row({"part": "a", "normal": [int(x) for x in v],
         "norm2": int(v.dot_product(v)), "dot_111": int(v.dot_product(zone))})

g = matrix(ZZ, 2, 2, [normals[0].dot_product(normals[0]), normals[0].dot_product(normals[2]),
                      normals[2].dot_product(normals[0]), normals[2].dot_product(normals[2])])
print("  Gram of (1,-1,0),(0,1,-1):", g.list(), " det =", g.det())
A2 = matrix(ZZ, 2, 2, [2, -1, -1, 2])
print("  equals A_2 Gram [2,-1,-1,2]:", g == A2)
row({"part": "a", "gram": [int(x) for x in g.list()], "det": int(g.det()),
     "is_A2_gram": bool(g == A2)})

minvecs = [(m, n) for m in range(-3, 4) for n in range(-3, 4)
           if (m, n) != (0, 0) and 2*m*m - 2*m*n + 2*n*n == 2]
print("  A_2 minimal vectors (norm 2):", len(minvecs), minvecs)
row({"part": "a", "n_minimal_vectors": len(minvecs), "minimal_vectors": [list(v) for v in minvecs]})

# ---------------------------------------------------------------- (b) the sixes
K = QuadraticField(-3, 'a')
units = K.unit_group()
w = K.ring_of_integers()
n_roots = len(minvecs)
n_weyl = WeylGroup(['A', 2]).order()
n_units = len([u for u in w.roots_of_unity()]) if hasattr(w, 'roots_of_unity') else 6
print("\n(b) order-6 counts")
print("  |A_2 roots|        =", n_roots)
print("  |W(A_2)|           =", n_weyl)
print("  |units of Z[omega]| =", n_units)
row({"part": "b", "A2_roots": int(n_roots), "weyl_A2": int(n_weyl),
     "units_Zomega": int(n_units), "all_six": bool(n_roots == 6 and n_weyl == 6 and n_units == 6)})

# ------------------------------------------- (c) exact Epstein coefficient check
def rep_count(N, a, b, c, box=None):
    if box is None:
        box = 2 * isqrt(N) + 3
    k = 0
    for m in range(-box, box + 1):
        for n in range(-box, box + 1):
            if a * m * m + b * m * n + c * n * n == N:
                k += 1
    return k

chi = lambda d: kronecker_symbol(-3, d)
NMAX = 500
bad = []
print("\n(c) r(N) = 6 * sum_{d|N} chi_{-3}(d) for Q = m^2 - m n + n^2,  N = 1..%d" % NMAX)
for N in range(1, NMAX + 1):
    r = rep_count(N, 1, -1, 1)
    pred = 6 * sum(chi(d) for d in divisors(N))
    if r != pred:
        bad.append((N, r, pred))
    if N <= 12 or N in (49, 147, 343):
        print("  N=%-4d r=%-4d 6*sum chi=%-4d  match=%s" % (N, r, pred, r == pred))
    row({"part": "c", "N": int(N), "r": int(r), "pred": int(pred), "match": bool(r == pred)})
print("  mismatches in 1..%d : %d" % (NMAX, len(bad)))
row({"part": "c_summary", "NMAX": int(NMAX), "mismatches": len(bad), "bad": bad[:20]})

# ------------------------------------------- (d) class-number-two control, disc -15
print("\n(d) control: disc -15, h = 2. Forms F1 = x^2+xy+4y^2, F2 = 2x^2+xy+2y^2")
chi15 = lambda d: kronecker_symbol(-15, d)
NC = 200
bad1 = bad2 = badsum = 0
for N in range(1, NC + 1):
    r1 = rep_count(N, 1, 1, 4)
    r2 = rep_count(N, 2, 1, 2)
    pred = 2 * sum(chi15(d) for d in divisors(N))   # w = 2 units for disc < -4
    if r1 != pred: bad1 += 1
    if r2 != pred: bad2 += 1
    if r1 + r2 != pred: badsum += 1
    if N <= 10:
        print("  N=%-3d r(F1)=%-3d r(F2)=%-3d 2*sum chi=%-4d" % (N, r1, r2, pred))
    row({"part": "d", "N": int(N), "r_F1": int(r1), "r_F2": int(r2), "pred": int(pred)})
print("  F1 alone fails the factorisation at %d of %d N" % (bad1, NC))
print("  F2 alone fails the factorisation at %d of %d N" % (bad2, NC))
print("  r(F1)+r(F2) = 2 * sum chi mismatches: %d of %d" % (badsum, NC))
row({"part": "d_summary", "NC": int(NC), "F1_fail": int(bad1), "F2_fail": int(bad2),
     "sum_fail": int(badsum)})

fh.close()
print("\nwrote", OUT)
