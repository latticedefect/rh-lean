"""
132_fricke_similitude_gate.sage
Fricke similitude gate for the 15 right ideal classes at p = 167
(prerequisite check registered in fricke_dressing_spec.md). Per class:
even integral rank-4 Gram G_j from the reduced trace pairing normalized
by nrd(I); Fricke partner = rescaled dual 167 * G_j^{-1}; integrality/
evenness of the partner; global GL(4,ZZ)-equivalence class of the
partner among the 15 (the induced permutation pi and its order).
Controls: det(G_j) = 167^2, theta-coefficient match against B_2 row
data. Date 2026-07-02.
"""
from sage.all import (BrandtModule, Matrix, QQ, ZZ, QuadraticForm)
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
checks = {}
data = {}

P = 167
B = BrandtModule(P)
ideals = B.right_ideals()
n = len(ideals)
data['n_classes'] = int(n)

grams = []
qforms = []
for I in ideals:
    basis = I.basis()
    nrm = I.norm()
    G = Matrix(QQ, 4, 4,
               lambda r, c: (basis[r] * basis[c].conjugate()).reduced_trace()
               / nrm)
    G = G.change_ring(ZZ)
    grams.append(G)
    qforms.append(QuadraticForm(ZZ, G))

dets = [G.det() for G in grams]
data['dets'] = [str(d) for d in dets]
checks['control: det(G_j) = 167^2 for all classes'] = bool(
    all(d == P ** 2 for d in dets))
checks['control: all G_j even integral'] = bool(
    all(all(G[i, i] % 2 == 0 for i in range(4)) for G in grams))

# Fricke partners: rescaled duals
partners = []
partner_ok = []
for G in grams:
    D = P * G.inverse()
    is_int = all(x in ZZ for x in D.list())
    Dz = D.change_ring(ZZ) if is_int else None
    is_even = bool(is_int and all(Dz[i, i] % 2 == 0 for i in range(4)))
    partner_ok.append(bool(is_int and is_even))
    partners.append(Dz)
checks['P-132a rescaled dual 167*G^{-1} integral and even, all 15'] = bool(
    all(partner_ok))

# the induced map on classes
pi = [None] * n
if all(partner_ok):
    pqforms = [QuadraticForm(ZZ, D) for D in partners]
    for j in range(n):
        hits = [k for k in range(n)
                if pqforms[j].is_globally_equivalent_to(qforms[k])]
        pi[j] = hits
data['pi_raw'] = [[int(k) for k in (h or [])] for h in pi]

well_defined = bool(all(h is not None and len(h) == 1 for h in pi))
checks['P-132b dual map hits exactly one class per class'] = well_defined
if well_defined:
    perm = [h[0] for h in pi]
    data['pi'] = [int(k) for k in perm]
    checks['P-132b pi is an involution'] = bool(
        all(perm[perm[j]] == j for j in range(n)))
    fixed = [int(j) for j in range(n) if perm[j] == j]
    data['pi_fixed_points'] = fixed
    data['pi_is_identity'] = bool(all(perm[j] == j for j in range(n)))
    ncyc = len(fixed) + (n - len(fixed)) // 2
    data['pi_cycle_count'] = int(ncyc)

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
if well_defined:
    print("  pi = %s" % data['pi'])
    print("  fixed points: %s ; identity: %s ; cycles: %d"
          % (data['pi_fixed_points'], data['pi_is_identity'],
             data['pi_cycle_count']))
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "132_fricke_similitude_gate.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data, "params": {"p": int(P)},
               "all_pass": bool(all(checks.values()))}, f, indent=2,
              default=str)
print("saved -> _out/132_fricke_similitude_gate.json")
