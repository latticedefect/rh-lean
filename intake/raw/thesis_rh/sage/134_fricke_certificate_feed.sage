"""
134_fricke_certificate_feed.sage
Certificate feed for the Lean Fricke witnesses (replaces a discarded
untracked draft; extension of 133). Per right-ideal class j at p = 167:
Gram G_j (trace pairing / nrd), rescaled dual D_j = 167 * G_j^{-1}
(computed exactly in Sage), witness U_j (via is_globally_equivalent_to).
Exact checks: D_j integral even; G_j*D_j = D_j*G_j = 167*I;
U_j^T D_j U_j = G_j; det U_j = 1. Receipt saves all three families as
integer arrays AND as Lean matrix-literal strings (pure data for
transcription into FrickeWitness.lean). Date 2026-07-02.
"""
from sage.all import (BrandtModule, Matrix, QQ, ZZ, QuadraticForm,
                      identity_matrix)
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
I4 = identity_matrix(ZZ, 4)


def lean_lit(M):
    return "!![" + "; ".join(", ".join(str(x) for x in row)
                             for row in M.rows()) + "]"


Gs, Ds, Us = [], [], []
ok_int_even, ok_gd, ok_dg, ok_sim, ok_det = [], [], [], [], []
for j in range(n):
    I = ideals[j]
    basis = I.basis()
    nrm = I.norm()
    G = Matrix(QQ, 4, 4,
               lambda r, c: (basis[r] * basis[c].conjugate()).reduced_trace()
               / nrm).change_ring(ZZ)
    Dq = P * G.change_ring(QQ).inverse()
    is_int = all(x in ZZ for x in Dq.list())
    D = Dq.change_ring(ZZ) if is_int else None
    U = Matrix(ZZ, QuadraticForm(ZZ, D).is_globally_equivalent_to(
        QuadraticForm(ZZ, G), return_matrix=True))
    ok_int_even.append(bool(is_int and all(D[i, i] % 2 == 0
                                           for i in range(4))))
    ok_gd.append(bool(G * D == P * I4))
    ok_dg.append(bool(D * G == P * I4))
    ok_sim.append(bool(U.transpose() * D * U == G))
    ok_det.append(bool(U.det() == 1))
    Gs.append(G)
    Ds.append(D)
    Us.append(U)
    print("  j=%-3d D_int_even=%s GD=%s DG=%s sim=%s detU1=%s"
          % (j, ok_int_even[-1], ok_gd[-1], ok_dg[-1], ok_sim[-1],
             ok_det[-1]), flush=True)

checks['P-134a D integral even, GD = DG = 167*I, all 15'] = bool(
    all(ok_int_even) and all(ok_gd) and all(ok_dg))
checks['P-134b similitude + det 1 re-verified, all 15'] = bool(
    all(ok_sim) and all(ok_det))

data['grams'] = [[[int(x) for x in row] for row in G.rows()] for G in Gs]
data['duals'] = [[[int(x) for x in row] for row in D.rows()] for D in Ds]
data['witnesses'] = [[[int(x) for x in row] for row in U.rows()]
                     for U in Us]
data['lean_literals'] = [{'G': lean_lit(Gs[j]), 'D': lean_lit(Ds[j]),
                          'U': lean_lit(Us[j])} for j in range(n)]

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "134_fricke_certificate_feed.json"),
          "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data, "params": {"p": int(P)},
               "all_pass": bool(all(checks.values()))}, f, indent=2,
              default=str)
print("saved -> _out/134_fricke_certificate_feed.json")
