r"""
76_leech_order5_and_fold.sage

The d = 24 test, completed.

A golden operator on Leech needs M^2 + M - I = 0. If sigma in Aut(Leech) = Co_0
has order 5 and is FIXED-POINT-FREE, then M = sigma + sigma^-1 has eigenvalues
2cos(2 pi k/5) = {1/phi, -phi} and satisfies it. Fixed-point-freeness on the
24-dimensional representation is equivalent to trace(sigma) = 6*(-1) = -6.

  1. rebuild Leech (norm-32 model) with a correct Z-basis; check det = 8^24.
  2. build generators of Aut: Golay sign changes, M_24 permutations, and
     Conway's tetrad map xi (2I - J)/2 per tetrad; verify each preserves Leech.
  3. random search: take g, let n = order(g); if 5 | n then sigma = g^(n/5) has
     order 5. Collect the traces that occur.
  4. if a trace -6 element appears: M = sigma + sigma^-1, verify M^2 + M - I = 0,
     build P = (M + phi I)/sqrt5 and compute ||Pv||^2 (||v||^2 - ||Pv||^2) over
     ALL 196560 minimal vectors. Is it constant, and is it 16/5 after rescaling?

2026-09-04.
"""

import json, numpy as np
from itertools import combinations
out = {}
R = RealField(120)

# ---------------------------------------------------------- 1. Leech
Gc = codes.GolayCode(GF(2), extended=True)
golay = set(tuple(int(b) for b in c) for c in Gc)
octads = [c for c in golay if sum(c) == 8]

def in_leech(x):
    par = set(xi % 2 for xi in x)
    if len(par) != 1:
        return False
    m = par.pop()
    if tuple(1 if (xi - m - 2) % 4 == 0 else 0 for xi in x) not in golay:
        return False
    return sum(x) % 8 == (4 * m) % 8

mins = []
for i, j in combinations(range(24), 2):
    for si in [4, -4]:
        for sj in [4, -4]:
            v = [0] * 24; v[i] = si; v[j] = sj
            mins.append(tuple(v))
for oc in octads:
    idx = [i for i in range(24) if oc[i]]
    for bits in range(128):
        sg = [(bits >> t) & 1 for t in range(7)]; sg.append(sum(sg) % 2)
        v = [0] * 24
        for t, i in enumerate(idx):
            v[i] = -2 if sg[t] else 2
        mins.append(tuple(v))
for k in range(24):
    for c in golay:
        v = [-1 if c[i] else 1 for i in range(24)]
        v[k] = -3 * v[k]
        if in_leech(v):
            mins.append(tuple(v))
print("=== 1. Leech ===")
print("  minimal vectors :", len(mins), "  distinct :", len(set(mins)) == len(mins))
Lset = set(mins)
step = max(1, len(mins) // 2000)
Bm = matrix(ZZ, [list(v) for v in mins[::step]]).hermite_form(include_zero_rows=False)
print("  basis rank :", Bm.nrows(), "  det(Gram) = 8^24 :",
      (Bm * Bm.transpose()).det() == 8**24)
out['leech'] = {'n_min': int(len(mins)), 'basis_rank': int(Bm.nrows()),
                'det_ok': bool((Bm * Bm.transpose()).det() == 8**24)}

# ------------------------------------------------------ 2. automorphisms
print()
print("=== 2. generators of Aut(Leech) ===")
def preserves(A, k=6007):
    for v in mins[::k]:
        w = A * vector(QQ, v)
        if any(x not in ZZ for x in w):
            return False
        if tuple(ZZ(x) for x in w) not in Lset:
            return False
    return True

gens = []
for oc in octads[:3]:
    S = diagonal_matrix(QQ, [-1 if oc[i] else 1 for i in range(24)])
    if preserves(S):
        gens.append(S)
print("  Golay sign-changes accepted :", len(gens))
Paut = Gc.permutation_automorphism_group()
npm = 0
for _ in range(3):
    g = Paut.random_element()
    P = matrix(QQ, 24, 24, 0)
    for i in range(24):
        P[g(i + 1) - 1, i] = 1
    if preserves(P):
        gens.append(P); npm += 1
print("  M_24 permutations accepted  :", npm)

# Conway's tetrad map: eta = (2I - J)/2 with J the ALL-ONES 4x4
J4 = matrix(QQ, 4, 4, [1] * 16)
eta = (2 * identity_matrix(QQ, 4) - J4) / 2
print("  eta^2 = I :", eta * eta == identity_matrix(QQ, 4),
      "  orthogonal :", eta * eta.transpose() == identity_matrix(QQ, 4))
# find a sextet: a tetrad and the 5 tetrads completing it (each pair an octad)
tet0 = [0, 1, 2, 3]
partners = []
for oc in octads:
    if all(oc[i] for i in tet0):
        rest = sorted(i for i in range(24) if oc[i] and i not in tet0)
        if len(rest) == 4:
            partners.append(rest)
sextet = [tet0]
used = set(tet0)
for pr in partners:
    if not (set(pr) & used):
        sextet.append(pr); used |= set(pr)
    if len(used) == 24:
        break
print("  sextet found :", len(sextet) == 6, sextet if len(sextet) == 6 else "")
if len(sextet) == 6:
    for flip in range(2):
        X = matrix(QQ, 24, 24, 0)
        for t, tet in enumerate(sextet):
            blk = -eta if (flip and t == 0) else eta
            for r in range(4):
                for c in range(4):
                    X[tet[r], tet[c]] = blk[r, c]
        okX = preserves(X, 20011)
        print("  xi (flip=%d) preserves Leech : %s" % (flip, okX))
        if okX:
            gens.append(X); break
print("  total generators :", len(gens))
out['gens'] = int(len(gens))

# ----------------------------------------------- 3. hunt for order 5, trace -6
print()
print("=== 3. searching for a fixed-point-free order-5 isometry ===")
import random
random.seed(int(1))
Id = identity_matrix(QQ, 24)
found = None
traces = {}
tries = 0
while tries < int(4000) and found is None:
    tries += 1
    g = Id
    for _ in range(random.randint(int(3), int(9))):
        g = g * random.choice(gens)
    n = 1; h = g
    while h != Id and n < 200:
        h = h * g; n += 1
    if n >= 200 or n % 5 != 0:
        continue
    s = g**(n // 5)
    if s == Id:
        continue
    t = s.trace()
    traces[t] = traces.get(t, 0) + 1
    if t == -6:
        found = s
print("  random words tried :", tries)
print("  traces of order-5 elements seen :", dict(sorted(traces.items())))
print("  fixed-point-free (trace -6) found :", found is not None)
out['search'] = {'tries': int(tries), 'traces': {int(k): int(v) for k, v in traces.items()},
                 'found': bool(found is not None)}

# ------------------------------------------------- 4. the golden operator
if found is not None:
    print()
    print("=== 4. the golden operator on Leech ===")
    s = found
    M = s + s**(-1)
    print("  order of sigma      :", 5, "  trace :", s.trace())
    print("  M = s + s^-1, M^2 + M - I = 0 :", M * M + M - Id == 0)
    print("  charpoly(M) :", M.charpoly().factor())
    phi = (1 + R(5).sqrt()) / 2
    P = (M.change_ring(R) + phi * identity_matrix(R, 24)) / R(5).sqrt()
    print("  P idempotent :", R((P * P - P).norm()).str(digits=3),
          "  rank :", R(P.trace()).str(digits=10))
    Pn = np.array([[float(P[i, j]) for j in range(24)] for i in range(24)])
    V = np.array(mins, dtype=float)
    Wp = V @ Pn.T
    xp = (Wp * Wp).sum(axis=1)
    xq = 32.0 - xp
    prod = xp * xq
    print("  ||x_par||^2 : min %.12f  max %.12f" % (xp.min(), xp.max()))
    print("  product     : min %.10f  max %.10f  spread %.3e" %
          (prod.min(), prod.max(), prod.max() - prod.min()))
    print("  rescaled to norm 4 (divide by 8): shells %.10f , %.10f ; product %.10f" %
          (xp.min() / 8, xp.max() / 8, prod.min() / 64))
    print("  predicted shells 2 -+ 2/sqrt5 : %.10f , %.10f ; product 16/5 = 3.2" %
          (2 - 2 / 5**0.5, 2 + 2 / 5**0.5))
    vals, cnts = np.unique(np.round(xp, 6), return_counts=True)
    print("  distinct ||x_par||^2 values and multiplicities :", list(zip(vals, cnts))[:8])
    out['fold24'] = {'golden_eq': bool(M * M + M - Id == 0),
                     'product_min': float(prod.min()), 'product_max': float(prod.max()),
                     'product_rescaled': float(prod.min() / 64),
                     'shell_values': [float(v) for v in vals[:8]],
                     'shell_counts': [int(c) for c in cnts[:8]]}

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/76_leech_order5_and_fold.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
