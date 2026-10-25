r"""
72_cascade_fold_at_16.sage

At d = 8 the Elser-Sloane fold gives, for all 240 roots,
    ||x_par||^2 + ||x_perp||^2 = 2      (Pythagoras)
    ||x_par||^2 * ||x_perp||^2 = 4/5    (a single RATIONAL: the Galois pairing)
so every parallel norm solves one fixed quadratic over Q.

Dimension 16 carries TWO even unimodular lattices. This asks whether both, one,
or neither continues that structure.

  1. E_8 + E_8 : the fold is the direct sum of two E_8 folds (no new construction).
  2. D_16^+    : build it, verify its Coxeter element, then SCAN every rank-8
                 splitting into Coxeter eigenplanes and test whether ANY of them
                 makes the product constant.
  3. verdict.

2026-09-04.
"""

import json
from itertools import product as iproduct, combinations
out = {}
prec = 140
C = ComplexField(prec); R = RealField(prec)
TOL = R(10)**(-30)

def e8_roots():
    rs = []
    for i in range(8):
        for j in range(i + 1, 8):
            for si in [1, -1]:
                for sj in [1, -1]:
                    v = [0] * 8; v[i] = si; v[j] = sj
                    rs.append(vector(QQ, v))
    for sg in iproduct([1, -1], repeat=8):
        if prod(sg) == 1:
            rs.append(vector(QQ, [s / 2 for s in sg]))
    return rs

def refl(v, n):
    M = identity_matrix(QQ, n)
    for i in range(n):
        e = vector(QQ, [1 if k == i else 0 for k in range(n)])
        M[:, i] = (e - 2 * v.dot_product(e) / v.dot_product(v) * v).column()
    return M

def coxeter(simples, n):
    M = identity_matrix(QQ, n)
    for v in simples:
        M = M * refl(v, n)
    return M

def eigenplanes(Cox, n, h):
    """Projector onto the zeta_h^m eigenspace, P_m = (1/h) sum_k zeta^{-mk} C^k.
    Exact in construction and immune to repeated eigenvalues."""
    Cc = Cox.change_ring(C)
    zeta = C(exp(2 * C.pi() * C(0, 1) / h))
    pows = [identity_matrix(C, n)]
    for k in range(1, h):
        pows.append(pows[-1] * Cc)
    planes = {}
    for m in range(h):
        P = matrix(C, n, n, 0)
        for k in range(h):
            P += zeta**(-m * k) * pows[k]
        P = P / h
        if R(P.trace().real()) > R(0.5):
            planes[m] = P
    return planes

def invariants(roots, P, n):
    Pp = identity_matrix(C, n) - P
    tr, nm = [], []
    for r in roots:
        rc = vector(C, r)
        xp = R((P * rc).norm()**2); xq = R((Pp * rc).norm()**2)
        tr.append(xp + xq); nm.append(xp * xq)
    return (min(tr), max(tr), min(nm), max(nm))

# ------------------------------------------------------- 1. E_8 (baseline)
print("=== d = 8 : E_8 (baseline) ===")
r8 = e8_roots()
s8 = [vector(QQ, [1, -1, -1, -1, -1, -1, -1, 1]) / 2, vector(QQ, [1, 1, 0, 0, 0, 0, 0, 0])]
for k in range(6):
    v = [0] * 8; v[k] = -1; v[k + 1] = 1
    s8.append(vector(QQ, v))
C8 = coxeter(s8, 8)
print("  Coxeter order 30 :", C8**30 == identity_matrix(QQ, 8), "  charpoly = Phi_30 :",
      C8.charpoly() == cyclotomic_polynomial(30))
pl8 = eigenplanes(C8, 8, 30)
P8 = sum((pl8[m] for m in [1, 11, 19, 29]), matrix(C, 8, 8, 0))
t0, t1, n0, n1 = invariants(r8, P8, 8)
print("  240 roots: trace [%s, %s]  product [%s, %s]" %
      (t0.str(digits=12), t1.str(digits=12), n0.str(digits=12), n1.str(digits=12)))
print("  product constant :", (n1 - n0) < TOL, "  value 4/5 :", abs(n0 - R(4) / 5) < TOL)
out['d8'] = {'product': n0.str(digits=20), 'constant': bool((n1 - n0) < TOL)}

# --------------------------------------------------- 2a. E_8 + E_8 at d=16
print()
print("=== d = 16 : E_8 + E_8 ===")
r16a = [vector(QQ, list(r) + [0] * 8) for r in r8] + [vector(QQ, [0] * 8 + list(r)) for r in r8]
print("  roots :", len(r16a))
P16a = matrix(C, 16, 16, 0)
P16a[0:8, 0:8] = P8
P16a[8:16, 8:16] = P8
print("  parallel rank :", R(P16a.trace().real()).str(digits=6))
t0, t1, n0, n1 = invariants(r16a, P16a, 16)
print("  trace   [%s, %s]" % (t0.str(digits=12), t1.str(digits=12)))
print("  product [%s, %s]" % (n0.str(digits=12), n1.str(digits=12)))
ok_a = (n1 - n0) < TOL
print("  product CONSTANT :", ok_a, "  = 4/5 :", abs(n0 - R(4) / 5) < TOL)
out['d16_E8E8'] = {'product_min': n0.str(digits=20), 'product_max': n1.str(digits=20),
                   'constant': bool(ok_a)}

# ------------------------------------------------------- 2b. D_16^+ at d=16
print()
print("=== d = 16 : D_16^+ ===")
r16b = []
for i in range(16):
    for j in range(i + 1, 16):
        for si in [1, -1]:
            for sj in [1, -1]:
                v = [0] * 16; v[i] = si; v[j] = sj
                r16b.append(vector(QQ, v))
print("  roots (norm^2 = 2) :", len(r16b))
s16 = []
for k in range(15):
    v = [0] * 16; v[k] = 1; v[k + 1] = -1
    s16.append(vector(QQ, v))
v = [0] * 16; v[14] = 1; v[15] = 1
s16.append(vector(QQ, v))
C16 = coxeter(s16, 16)
h16 = min(k for k in range(1, 80) if C16**k == identity_matrix(QQ, 16))
print("  Coxeter element order :", h16, " (D_16 has h = 2n-2 = 30)")
pl16 = eigenplanes(C16, 16, h16)
exps = sorted(pl16.keys())
print("  exponents present :", exps)
pairs = sorted({tuple(sorted((m, (h16 - m) % h16))) for m in exps if m != 0})
print("  conjugate plane-pairs :", pairs)

print()
print("  scanning every rank-8 union of eigenplanes for a constant product ...")
found = []
tested = 0
for k in range(1, len(pairs) + 1):
    for combo in combinations(pairs, k):
        P = matrix(C, 16, 16, 0)
        for (m1, m2) in combo:
            P += pl16[m1]
            if m2 != m1:
                P += pl16[m2]
        rk = R(P.trace().real())
        if abs(rk - 8) > R(0.5):
            continue
        tested += 1
        t0, t1, n0, n1 = invariants(r16b, P, 16)
        if (n1 - n0) < TOL:
            found.append((combo, n0))
print("  rank-8 candidates tested :", tested)
print("  candidates with a CONSTANT product :", len(found))
for combo, val in found[:10]:
    print("     planes", combo, " product =", val.str(digits=15))
out['d16_D16'] = {'coxeter_order': int(h16), 'exponents': [int(e) for e in exps],
                  'rank8_tested': int(tested), 'n_constant': int(len(found)),
                  'values': [f[1].str(digits=20) for f in found[:10]]}

# ---------------------------------------------------------- 3. the verdict
print()
print("=== 3. verdict at d = 16 ===")
print("  E_8 + E_8 : product constant ?", ok_a)
print("  D_16^+    : rank-8 splittings with constant product :", len(found), "of", tested)
if ok_a and len(found) == 0:
    print("  -> the golden pairing continues on E_8+E_8 and BREAKS on D_16^+.")
    print("     d = 16 is where the tower bifurcates: one branch carries the fold, one does not.")
elif ok_a and len(found) > 0:
    print("  -> BOTH lattices admit a constant-product rank-8 splitting.")
    print("     16 does not separate them by this invariant.")
else:
    print("  -> reported as computed; see the numbers above.")
out['verdict'] = {'E8E8_constant': bool(ok_a), 'D16_constant_count': int(len(found))}

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/72_cascade_fold_at_16.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
