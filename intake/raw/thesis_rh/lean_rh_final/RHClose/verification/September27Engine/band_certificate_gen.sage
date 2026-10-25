"""
band_certificate_gen.sage (2026-09-27)
Exact mirror of the planned RHClose/BandPencil definitions: entry centre E0 and radius Er (rationals) for i <= l from
the panel totals (band_totals.json), the h_i windows (hLo/hHi, q = 192, J = 20), mu, a and pi windows; integer lists
M = fl(E0 * 2^100), R = fl(Er * 2^100) + 2 (symmetric 45 x 45). Then the congruence certificate for
ListPSDCertificate.quadForm_nonneg_of_lists: VT (rows of V^T, eigenvectors of M scaled by 2^60), U = adj(VT)^T-type
exact inverse with s = det, WT = (M V)^T, C = V^T M V, WabsT, E = |V|^T R |V|, and every row check, all in exact
integers. Writes band_certificate.json.
"""
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import engine_mirror as e
from sage.all import matrix, ZZ, QQ, RealField, identity_matrix
def F(a, b=1): return QQ(a) / QQ(b)
J = 45
tot = {tuple(map(int, k.split(","))): (int(v[0]), int(v[1])) for k, v in json.load(open(os.path.join(HERE, "band_totals.json"))).items()}
hLo = [e.hLo(192, i, 20) for i in range(J)]; hHi = [e.hHi(192, i, 20) for i in range(J)]
hm = [F(hLo[i] + hHi[i], 2 ** 201) for i in range(J)]
hr = [F(hHi[i] - hLo[i] + 2, 2 ** 201) for i in range(J)]
PILO, PIHI = 314159265358979323846, 314159265358979323847
rlo, rhi = F(10 ** 20, PIHI), F(10 ** 20, PILO); rm, rr = (rlo + rhi) / 2, (rhi - rlo) / 2
mulo, muhi = F(988506701981765, 10 ** 15), F(988506701982093, 10 ** 15)
lam = F(2437, 10 ** 11)
alo, ahi = F(e.ALOh, 10 ** 24), F(e.AHIh, 10 ** 24)
def E0Er(i, d):
    l = i + d
    Tc, Tr = tot[(i, l)]
    Im = F(Tc, 2 ** 100); Ir = F(Tr, 2 ** 100) + F(3, 10 ** 14)
    e0 = 2 * hm[i] * hm[l] + rm * Im
    er = 2 * (abs(hm[i]) * hr[l] + abs(hm[l]) * hr[i] + hr[i] * hr[l]) + (abs(rm) * Ir + abs(Im) * rr + rr * Ir)
    if d == 0:
        Dlo = (mulo - lam) * 2 * alo / (4 * i + 1); Dhi = (muhi - lam) * 2 * ahi / (4 * i + 1)
        e0 += (Dlo + Dhi) / 2; er += (Dhi - Dlo) / 2
    return e0, er
def fl(q): return ZZ(QQ(q).floor())
S = 2 ** 100
Mi = [[0] * J for _ in range(J)]; Ri = [[0] * J for _ in range(J)]
for i in range(J):
    for d in range(J - i):
        e0, er = E0Er(i, d)
        Mi[i][i + d] = Mi[i + d][i] = fl(e0 * S); Ri[i][i + d] = Ri[i + d][i] = fl(er * S) + 2
print("max R (units 2^-100):", max(max(r) for r in Ri), "=", float(F(max(max(r) for r in Ri), S)), flush=True)
import mpmath
mpmath.mp.prec = 400
Mmp = mpmath.matrix(int(J), int(J))
for a in range(J):
    for b in range(J):
        Mmp[a, b] = mpmath.ldexp(mpmath.mpf(int(Mi[a][b])), -100)
evals, Q = mpmath.eigsy(Mmp)
order = sorted(range(J), key=lambda k: evals[k])
print("lambda_min:", mpmath.nstr(evals[order[0]], 30), "next", mpmath.nstr(evals[order[1]], 30), flush=True)
SV = 2 ** 60
VT = [[int(mpmath.nint(mpmath.ldexp(Q[a, k], 60))) for a in range(J)] for k in order]
VTm = matrix(ZZ, VT)
s = VTm.det()
U = VTm.adjugate().transpose()   # U * VT^T ... we need dot(U[i], VT[j]) = s [i=j]: rows of U against rows of VT
# dot(U_i, VT_j) = (U * VT^T)_{ij}; with U = (VT^T)^{-1} * s = adj(VT^T)... choose U = (VT^{-1})^T * s
U = (VTm.inverse().transpose() * s).change_ring(ZZ)
assert U * VTm.transpose() == s * identity_matrix(ZZ, J)
Mz = matrix(ZZ, Mi); Rz = matrix(ZZ, Ri)
Vcols = VTm.transpose()
WT = (Mz * Vcols).transpose()
C = VTm * Mz * Vcols
absV = matrix(ZZ, [[abs(x) for x in row] for row in Vcols.rows()])
WabsT = (Rz * absV).transpose()
E = absV.transpose() * Rz * absV
worst = None
for i in range(J):
    lhs = sum(abs(C[i, j]) + E[i, j] for j in range(J)); rhs = 2 * (C[i, i] - E[i, i])
    sl = rhs - lhs
    worst = sl if worst is None or sl < worst else worst
print("dominance: worst row slack (integer units):", worst, "passes:", worst >= 0, flush=True)
json.dump({"M": [[str(x) for x in r] for r in Mi], "R": [[str(x) for x in r] for r in Ri],
           "VT": [[str(x) for x in r] for r in VT], "U": [[str(x) for x in r] for r in U.rows()], "s": str(s),
           "WT": [[str(x) for x in r] for r in WT.rows()], "C": [[str(x) for x in r] for r in C.rows()],
           "WabsT": [[str(x) for x in r] for r in WabsT.rows()], "E": [[str(x) for x in r] for r in E.rows()],
           "worst_slack": str(worst)}, open(os.path.join(HERE, "band_certificate.json"), "w"))
print("written", flush=True)
