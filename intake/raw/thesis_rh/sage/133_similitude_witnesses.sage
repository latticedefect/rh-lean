"""
133_similitude_witnesses.sage
Explicit GL(4,ZZ) similitude witnesses for the 15 right ideal classes at
p = 167 (follow-up to 132): per class, U_j with U_j^T (167 G_j^{-1}) U_j
= G_j via QuadraticForm.is_globally_equivalent_to(return_matrix=True),
re-verified by exact integer arithmetic. Raw output: all 15 Grams and
all 15 witnesses (the kernel-certificate feed for the Lean
IsSelfSimilitude statements). Date 2026-07-02.
"""
from sage.all import BrandtModule, Matrix, QQ, ZZ, QuadraticForm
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

grams = []
for I in ideals:
    basis = I.basis()
    nrm = I.norm()
    G = Matrix(QQ, 4, 4,
               lambda r, c: (basis[r] * basis[c].conjugate()).reduced_trace()
               / nrm).change_ring(ZZ)
    grams.append(G)

witnesses = []
verified = []
dets = []
maxent = []
for j in range(n):
    G = grams[j]
    D = (P * G.inverse()).change_ring(ZZ)
    qD = QuadraticForm(ZZ, D)
    qG = QuadraticForm(ZZ, G)
    U = qD.is_globally_equivalent_to(qG, return_matrix=True)
    U = Matrix(ZZ, U)
    ok = bool(U.transpose() * D * U == G)
    witnesses.append(U)
    verified.append(ok)
    dets.append(int(U.det()))
    maxent.append(int(max(abs(x) for x in U.list())))
    print("  j=%-3d verified=%s det(U)=%+d max|entry|=%d"
          % (j, ok, dets[-1], maxent[-1]), flush=True)

checks['P-133a all 15 witnesses exist and re-verify exactly'] = bool(
    all(verified))
data['dets'] = dets
data['max_entries'] = maxent
data['grams'] = [[[int(x) for x in row] for row in G.rows()]
                 for G in grams]
data['witnesses'] = [[[int(x) for x in row] for row in U.rows()]
                     for U in witnesses]

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  det distribution: %s" % sorted(set(dets)))
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "133_similitude_witnesses.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data, "params": {"p": int(P)},
               "all_pass": bool(all(checks.values()))}, f, indent=2,
              default=str)
print("saved -> _out/133_similitude_witnesses.json")
