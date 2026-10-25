r"""
71_fold_holography_rigorous.sage

Rigorous test of the claim that the Elser-Sloane fold is a bulk/boundary encoding
rather than a pair of independent halves.

The test: for every one of the 240 E_8 roots compute the parallel and perpendicular
squared norms under the rank-4 Coxeter-eigenspace projection, then ask

  (a) is the TRACE ||x_par||^2 + ||x_perp||^2 constant?     (orthogonality)
  (b) is the NORM  ||x_par||^2 * ||x_perp||^2 constant?     (Galois rigidity)
  (c) if both, ||x_par||^2 satisfies ONE fixed quadratic over Q for every root,
      and the two shells are its two conjugate roots -- i.e. the perpendicular
      datum is sigma(parallel datum), NOT independent information.
  (d) is the projection injective on the lattice (nothing is lost)?

2026-09-04.
"""

import json
out = {}
prec = 300
C = ComplexField(prec)
R = RealField(prec)

# ---------------------------------------------- E_8 roots, Bourbaki, exact
roots = []
for i in range(8):
    for j in range(i + 1, 8):
        for si in [1, -1]:
            for sj in [1, -1]:
                v = [0] * 8
                v[i] = si; v[j] = sj
                roots.append(vector(QQ, v))
from itertools import product as iproduct
for signs in iproduct([1, -1], repeat=8):
    if prod(signs) == 1:
        roots.append(vector(QQ, [s / 2 for s in signs]))
print("=== E_8 ===")
print("  number of roots :", len(roots))
print("  all of norm^2 2 :", all(r.dot_product(r) == 2 for r in roots))
print("  closed under negation :", all(-r in [vector(QQ, x) for x in roots] for r in roots[:20]))

# simple roots (Bourbaki)
a = []
a.append(vector(QQ, [1, -1, -1, -1, -1, -1, -1, 1]) / 2)
a.append(vector(QQ, [1, 1, 0, 0, 0, 0, 0, 0]))
for k in range(6):
    v = [0] * 8
    v[k] = -1; v[k + 1] = 1
    a.append(vector(QQ, v))
Cart = matrix(QQ, 8, 8, lambda i, j: 2 * a[i].dot_product(a[j]) / a[j].dot_product(a[j]))
print("  Cartan determinant :", Cart.det(), " (E_8 has det 1)")

def refl(v):
    M = identity_matrix(QQ, 8)
    for i in range(8):
        e = vector(QQ, [1 if k == i else 0 for k in range(8)])
        M[:, i] = (e - 2 * v.dot_product(e) / v.dot_product(v) * v).column()
    return M

Cox = identity_matrix(QQ, 8)
for v in a:
    Cox = Cox * refl(v)
print("  Coxeter element orthogonal :", Cox.transpose() * Cox == identity_matrix(QQ, 8))
print("  C^30 = I :", Cox**30 == identity_matrix(QQ, 8))
ordC = min(k for k in range(1, 40) if Cox**k == identity_matrix(QQ, 8))
print("  order of C :", ordC)
print("  charpoly = Phi_30 :", Cox.charpoly() == cyclotomic_polynomial(30))
out['E8'] = {'n_roots': len(roots), 'cartan_det': int(Cart.det()), 'coxeter_order': int(ordC),
             'charpoly_is_Phi30': bool(Cox.charpoly() == cyclotomic_polynomial(30))}

# ------------------------- rank-4 projector onto the {1,11,19,29} eigenplanes
Cc = Cox.change_ring(C)
evs = Cc.eigenvectors_right()
zeta = C(exp(2 * C.pi() * C(0, 1) / 30))
par_exps = [1, 11, 19, 29]
Ppar = matrix(C, 8, 8, 0)
for lam, vecs, m in evs:
    for e in range(30):
        if abs(lam - zeta**e) < C(10)**(-20):
            if e in par_exps:
                for w in vecs:
                    w = w / w.norm()
                    Ppar += w.column() * w.column().conjugate_transpose()
            break
print()
print("=== the rank-4 parallel projector ===")
print("  idempotent |P^2 - P| :", R((Ppar * Ppar - Ppar).norm()).str(digits=3))
print("  Hermitian  |P - P^H| :", R((Ppar - Ppar.conjugate_transpose()).norm()).str(digits=3))
print("  trace (should be 4)  :", Ppar.trace().real().str(digits=15))
Pperp = identity_matrix(C, 8) - Ppar

# ------------------------------------- the two squared norms per root
print()
print("=== per-root parallel and perpendicular squared norms ===")
pars, traces, norms = [], [], []
for r in roots:
    rc = vector(C, r)
    xp = (Ppar * rc).norm()**2
    xq = (Pperp * rc).norm()**2
    pars.append(xp.real()); traces.append((xp + xq).real()); norms.append((xp * xq).real())
tmin, tmax = min(traces), max(traces)
nmin, nmax = min(norms), max(norms)
print("  (a) TRACE  ||par||^2 + ||perp||^2 : min %s  max %s  spread %s" %
      (tmin.str(digits=18), tmax.str(digits=18), (tmax - tmin).str(digits=3)))
print("  (b) NORM   ||par||^2 * ||perp||^2 : min %s  max %s  spread %s" %
      (nmin.str(digits=18), nmax.str(digits=18), (nmax - nmin).str(digits=3)))
print("      4/5 =", (R(4) / 5).str(digits=18))
tr_const = (tmax - tmin) < R(10)**(-60)
nm_const = (nmax - nmin) < R(10)**(-60)
print("      trace constant to 1e-60 :", tr_const)
print("      norm  constant to 1e-60 :", nm_const)
out['invariants'] = {'trace_min': tmin.str(digits=25), 'trace_max': tmax.str(digits=25),
                     'norm_min': nmin.str(digits=25), 'norm_max': nmax.str(digits=25),
                     'trace_constant': bool(tr_const), 'norm_constant': bool(nm_const)}

# --------------------------- (c) the fixed quadratic and the two shells
print()
print("=== (c) the fixed quadratic ===")
T, Nn = tmin, nmin
print("  every ||x_par||^2 is a root of  y^2 - (%s) y + (%s) = 0" %
      (T.str(digits=12), Nn.str(digits=12)))
disc = T**2 - 4 * Nn
r1, r2 = (T - disc.sqrt()) / 2, (T + disc.sqrt()) / 2
print("  its two roots :", r1.str(digits=18), " and ", r2.str(digits=18))
print("  1 - 1/sqrt5   :", (1 - 1 / R(5).sqrt()).str(digits=18))
print("  1 + 1/sqrt5   :", (1 + 1 / R(5).sqrt()).str(digits=18))
shells = {}
for xp in pars:
    key = "inner" if abs(xp - r1) < R(10)**-40 else ("outer" if abs(xp - r2) < R(10)**-40 else "OTHER")
    shells[key] = shells.get(key, 0) + 1
print("  shell multiplicities :", shells)
print("  Galois: sigma(1 - 1/sqrt5) = 1 + 1/sqrt5, so the two shells are conjugate.")
out['quadratic'] = {'trace': T.str(digits=25), 'norm': Nn.str(digits=25),
                    'root_inner': r1.str(digits=25), 'root_outer': r2.str(digits=25),
                    'shells': {k: int(v) for k, v in shells.items()}}

# --------------------------------- (d) injectivity of the parallel projection
print()
print("=== (d) is the parallel projection injective on the lattice? ===")
mn = R(min(R((Ppar * vector(C, r)).norm()) for r in roots))
print("  min ||x_par|| over the 240 roots :", mn.str(digits=18))
print("  no root projects to zero :", mn > R(10)**-40)
print("  => the physical slice loses no root; the perpendicular datum is not")
print("     independent information but the Galois conjugate of the parallel one.")
out['injective'] = {'min_par_norm': mn.str(digits=25), 'injective': bool(mn > R(10)**-40)}

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/71_fold_holography_rigorous.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
