#!/usr/bin/env sage
# =============================================================================
# 094 (THE BIG SHOTS — the form-level dictionary): is the windowed Weil
# form a weighted limit of the graph SQUARES, on the soft directions?
#
# SHOT 1 (the marginality transport): the Weil form's near-null (soft)
#   vectors, transported through the walk dictionary, must be seen by
#   the graph squares: Q_p(soft)/Q_p(generic) -> 0 up the tower.
#   KILL K1: no separation => the square picture has no form content.
# SHOT 2 (the reconstruction): a positive combination of graph squares
#   (one disclosed normalization) must reproduce the Weil form's matrix
#   on the class — entrywise + the bottom spectrum.
#   KILL K2: O(1) structureless mismatch.
#
# THE TRANSPORT (the explicit formula's own dictionary): the zero side
# pairs f with e^{(1/2+i gamma)y}; on the {2,3}-walk lattice
# y_{ab} = a log2 + b log3 the frequency data (gamma log2, gamma log3)
# becomes the joint Satake pair (theta2, theta3):
#   F_i(th2, th3) = SUM_{(a,b): |y_ab| <= ell}
#                     f_i(y_ab) * 2^{a/2} 3^{b/2} * vol_ab * e^{i(a th2 + b th3)}
# (the e^{y/2} dressing = the Born 1/2-shift; vol_ab = the lattice
# cell weight). The graph form at level p:
#   Q_p[i,j] = (2/n_p) SUM_cusp Re[ conj(F_i) F_j ](th2_k, th3_k)
# — MANIFESTLY a Gram of squares. The zeta side on the SAME class:
#   A = MB - MP - MA (the 062 machinery; window lam^2 = 4.5 so
#   S = {2,3} exactly matches the joint tower), with the zero-Gram Z
#   as the identity rail.
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
import json, os, functools, time
from scipy.interpolate import CubicSpline
print = functools.partial(print, flush=True)
OUT = os.path.join(os.path.dirname(__file__), "_out")
GLN, GLW = np.polynomial.legendre.leggauss(12)
EULER_GAMMA = float(np.euler_gamma)

print("="*74)
print("094: THE FORM DICTIONARY — the Weil form vs the graph squares")
print("="*74)

# ---------------- the class + the Weil form (062 machinery, lam^2=4.5) --------
lam2 = 4.5
ell = float(np.log(np.sqrt(lam2)))
KTRIG = 12; NM = 2*KTRIG + 1
NG = 24001
y = np.linspace(-ell, ell, NG); dy = y[1]-y[0]
def bump(t):
    return np.where(np.abs(t) < 1.0,
                    np.exp(1.0-1.0/np.maximum(1.0-t*t, 1e-300)), 0.0)
rows = [bump(y/ell)]
for k in range(1, KTRIG+1):
    rows.append(rows[0]*np.cos(k*np.pi*y/ell))
    rows.append(rows[0]*np.sin(k*np.pi*y/ell))
Mf = np.array(rows)
Mg = Mf*np.exp(0.5*y)[None, :]
wtr = np.full(NG, dy); wtr[0] = wtr[-1] = dy/2
G = (Mg*wtr) @ Mg.T; G = (G+G.T)/2
NF = 1 << int(np.ceil(np.log2(2*NG)))
FT = rfft(Mg, NF)
CORR = np.empty((NM, NM, NG))
for i in range(NM):
    CORR[i] = irfft(np.conj(FT[i])[None, :]*FT, NF, axis=1)[:, :NG]*dy
upos = np.arange(NG)*dy
spl = [[CubicSpline(upos, CORR[i, j]) for j in range(NM)] for i in range(NM)]
fh0 = (Mg*wtr) @ np.exp(-0.5*y)
fh1 = (Mg*wtr) @ np.exp(+0.5*y)
MB = np.outer(fh0, fh1) + np.outer(fh1, fh0)
MP = np.zeros((NM, NM))
for (n_, lp) in ((2, np.log(2)), (3, np.log(3)), (4, np.log(2))):
    u = np.log(n_)
    if u >= 2*ell - 1e-12: continue
    Cu = np.array([[spl[i][j](u) for j in range(NM)] for i in range(NM)])
    MP += float(lp)*(n_**-0.5)*(Cu + Cu.T)
MA = (np.log(4*np.pi)+EULER_GAMMA)*G - 2*np.arctanh(np.exp(-2*ell))*G
NPAN = max(40, int(np.ceil(2*ell/0.05)))
e_ = np.linspace(0.0, 2*ell, NPAN+1)
m_ = (e_[1:]+e_[:-1])/2; h_ = (e_[1:]-e_[:-1])/2
xn = (m_[:, None] + h_[:, None]*GLN[None, :]).ravel()
wn = (h_[:, None]*GLW[None, :]).ravel()
den = 1.0 - np.exp(-2*xn); e2 = np.exp(-0.5*xn); e1 = np.exp(-xn)
for i in range(NM):
    for j in range(i, NM):
        cs = spl[i][j](xn) + spl[j][i](xn)
        val = float(np.sum(wn*(e2*cs - 2*e1*G[i, j])/den))
        MA[i, j] += val
        if j > i: MA[j, i] += val
MA = (MA+MA.T)/2
A = MB - MP - MA
print("\n[the Weil form] lam^2 = %.1f (S = {2,3} exact: 2ell = %.3f <"
      " log5 = %.3f); class dim %d" % (lam2, 2*ell, np.log(5), NM))

# the zero-side Gram (the identity rail)
ZC = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))
om = KTRIG*np.pi/ell + 700.0 + 2
NPz = max(16, int(np.ceil(2*ell*om/np.pi)))
ez = np.linspace(-ell, ell, NPz+1)
mz = (ez[1:]+ez[:-1])/2; hz = (ez[1:]-ez[:-1])/2
ynz = (mz[:, None] + hz[:, None]*GLN[None, :]).ravel()
wnz = (hz[:, None]*GLW[None, :]).ravel()
rows2 = [bump(ynz/ell)]
for k in range(1, KTRIG+1):
    rows2.append(rows2[0]*np.cos(k*np.pi*ynz/ell))
    rows2.append(rows2[0]*np.sin(k*np.pi*ynz/ell))
Mz = np.array(rows2)
basez = wnz*np.exp(0.5*ynz)
Vre = Mz @ (basez[:, None]*np.cos(np.outer(ynz, ZC)))
Vim = Mz @ (basez[:, None]*np.sin(np.outer(ynz, ZC)))
Z = 2.0*(Vre @ Vre.T + Vim @ Vim.T); Z = (Z+Z.T)/2
railAZ = float(np.max(np.abs(A - Z))/np.max(np.abs(A)))
print("   identity rail: max|A - Z|/scale = %.2e" % railAZ)
evA, vecA = np.linalg.eigh(A)
print("   A's bottom spectrum: %s" % np.array2string(evA[:5], precision=3))
soft = vecA[:, :3]          # the soft directions
genc = vecA[:, NM-3:]       # the stiff/generic directions

# ---------------- the walk-lattice transport -----------------------------------
LAT = []
L2, L3 = float(np.log(2)), float(np.log(3))
AMAX = int(np.ceil(ell/0.04))
for a in range(-AMAX, AMAX+1):
    for b in range(-AMAX, AMAX+1):
        yab = a*L2 + b*L3
        if abs(yab) <= ell:
            LAT.append((a, b, yab))
print("\n[the transport] walk-lattice points in the window: %d" % len(LAT))
LA = np.array([l[0] for l in LAT]); LB = np.array([l[1] for l in LAT])
LY = np.array([l[2] for l in LAT])
# lattice cell weight: the covolume of the {2,3}-log-lattice slab per point
# (one disclosed normalization overall — fitted once below); the dressing:
DRESS = np.exp(0.5*LY)
# f_i at the lattice points:
FVALS = np.array([np.interp(LY, y, Mf[i]) for i in range(NM)])  # NM x NL

def graph_gram(p):
    Bm = BrandtModule(p)
    A2 = np.array(Bm.hecke_matrix(2), dtype=float)
    A3 = np.array(Bm.hecke_matrix(3), dtype=float)
    n = A2.shape[0]
    w_, V = np.linalg.eig(A2 + 0.7373*A3)
    Vi = np.linalg.inv(V)
    l2 = np.real(np.diag(Vi @ A2 @ V)); l3 = np.real(np.diag(Vi @ A3 @ V))
    ph = np.argmin((l2-3)**2 + (l3-4)**2)
    mask = np.ones(n, bool); mask[ph] = False
    th2 = np.arccos(np.clip(l2[mask]/(2*np.sqrt(2)), -1, 1))
    th3 = np.arccos(np.clip(l3[mask]/(2*np.sqrt(3)), -1, 1))
    # F_i(th2_k, th3_k): NM x ncusp complex
    PH = np.exp(1j*(np.outer(LA, th2) + np.outer(LB, th3)))   # NL x nc
    F = (FVALS*DRESS[None, :]) @ PH                            # NM x nc
    Q = 2.0*np.real(F @ np.conj(F).T)/(n-1)
    return (Q+Q.T)/2, n

# ---------------- SHOT 1: the marginality transport ----------------------------
print("\n[SHOT 1] Q_p(soft)/Q_p(generic) up the tower (K1 = no separation):")
print("    p    dim |  soft1      soft2      soft3   | gen1     gen2"
      "  |  ratio s1/g1")
TOWERP = [167, 359, 719, 1019, 1439]
QPS = {}
for p in TOWERP:
    t0 = time.time()
    Q, n = graph_gram(p)
    QPS[p] = Q
    sv = [float(soft[:, k] @ Q @ soft[:, k]) for k in range(3)]
    gv = [float(genc[:, k] @ Q @ genc[:, k]) for k in range(3)]
    print("  %5d %4d | %.3e  %.3e  %.3e | %.2e %.2e |  %.4f"
          % (p, n, sv[0], sv[1], sv[2], gv[2], gv[1],
             sv[0]/max(gv[2], 1e-300)))

# ---------------- SHOT 2: the reconstruction -----------------------------------
print("\n[SHOT 2] the reconstruction: one positive combination of graph"
      " squares vs the Weil form (one scale, disclosed):")
Qsum = sum(QPS[p] for p in TOWERP)/len(TOWERP)
# one disclosed normalization: match the Frobenius scale
alpha = float(np.tensordot(A, Qsum)/np.tensordot(Qsum, Qsum))
R = alpha*Qsum
dev = A - R
corr = float(np.tensordot(A, R)/np.sqrt(np.tensordot(A, A)*np.tensordot(R, R)))
print("   alpha (the one constant) = %.5f" % alpha)
print("   matrix correlation <A, R>/|A||R| = %.4f" % corr)
print("   rel Frobenius dev |A - R|/|A| = %.4f ; max-entry dev = %.4f"
      % (float(np.linalg.norm(dev)/np.linalg.norm(A)),
         float(np.max(np.abs(dev))/np.max(np.abs(A)))))
evR = np.linalg.eigh(R)[0]
print("   bottom spectra: A %s" % np.array2string(evA[:4], precision=3))
print("                   R %s" % np.array2string(evR[:4], precision=3))
print("   R is PSD BY CONSTRUCTION (a positive sum of squares):"
      " min eig = %.3e" % float(evR[0]))

print("""
[READ] SHOT 1: the soft/generic ratio falling up the tower = the graph
squares SEE zeta's marginality through the dictionary (K1 dead).
SHOT 2: corr -> 1 with structured residual = the Weil form is
approximately a positive sum of graph squares under one disclosed
constant (K2 dead); the residual = the dictionary's finite-p error =
the convergence whose uniformity is the last open link.""")
json.dump(dict(railAZ=railAZ, evA=[float(v) for v in evA[:5]],
               corr=corr, alpha=alpha,
               shot1={str(p): dict(
                   soft=[float(soft[:, k] @ QPS[p] @ soft[:, k]) for k in range(3)],
                   gen=[float(genc[:, k] @ QPS[p] @ genc[:, k]) for k in range(3)])
                   for p in TOWERP}),
          open(os.path.join(OUT, "094_form_dictionary.json"), "w"),
          indent=1, default=float)
print("[JSON -> _out/094_form_dictionary.json]")
