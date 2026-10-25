#!/usr/bin/env sage
# =============================================================================
# 077c-pre: THE D-TERM SHAPE TEST — is the 077 cross-entry residual a
# rank-2 pole-evaluation pairing? (The ansatz check BEFORE the analytic
# derivation; fits here are DIAGNOSTIC and disclosed — the final 077c
# constants must be derived, not fitted.)
#
# ANSATZ (the session note, from the three-source rank-2 slot — Connes
# C ⊕ C(1) / BF a⁺(0,0)·Ω / 033's pole 2×2): the finite-Λ boundary
# dressing for cross-profiles is a symmetric pairing on the pole
# evaluations (f̂(0), f̂(1)) ⊗ (ĝ(0), ĝ(1)) — basis matrices
#   M00 = fh0⊗fh0,  M11 = fh1⊗fh1,  M01 = sym(fh0⊗fh1),  + F0G
# (the κ-shadow direction) — with Λ-dependent coefficients.
#
# REGISTERED:
#   P-1: the residual R(Λ) = Q(Λ) − Z is captured by the 4-basis at
#        ≥ ~99% (Frobenius), leftover max-entry at the ~2e-3 scalar
#        grade — the rank-2 shape confirmed, 077c's derivation target
#        fixed.
#   P-2: the fitted coefficients converge in Λ (approach ~Λ⁻², the 059
#        Si-tail rate) — the prediction that the DERIVED dressing
#        removes the residual with Λ⁻² decay, not a floor. A Λ-stable
#        leftover AFTER the 4-basis would be structural information
#        (a fresh 058C falsifiable instance), not bookkeeping.
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
import json, os
from scipy.special import sici
from scipy.interpolate import CubicSpline

OUT = os.path.join(os.path.dirname(__file__), "_out")
GLN, GLW = np.polynomial.legendre.leggauss(12)
LOG2 = float(np.log(2.0))
ELL = 0.52
KTRIG = 12
NM = 2*KTRIG + 1
KAPPA = 0.0218
NFOLD = 4.0

def bump(t):
    return np.where(np.abs(t) < 1.0,
                    np.exp(1.0 - 1.0/np.maximum(1.0 - t*t, 1e-300)), 0.0)

def Si(x):
    return sici(x)[0]

JCAP = 34; WCAP = 44
def ladder_xint(c, A, Lam, omega):
    small = c < 1e-13
    cs = np.where(small, 1.0, c)
    out = np.zeros_like(c)
    for w in range(-omega, WCAP+1):
        arg = 2*np.pi*Lam*(2.0**w)*cs*A
        out += (2.0**(-w-1))*np.where(small, 2*np.pi*Lam*(2.0**w)*A, Si(arg)/cs)
    argm = 2*np.pi*Lam*(2.0**(-omega-1))*cs*A
    out -= (2.0**omega)*np.where(small, 2*np.pi*Lam*(2.0**(-omega-1))*A, Si(argm)/cs)
    out += np.where(small, 0.0, (np.pi/2)*(2.0**(-WCAP-1))/cs)
    return out/np.pi

def T2_density(u, Lam, KMAX=14):
    eu = np.exp(u); A = Lam*np.exp(-u)
    tot = np.zeros_like(u)
    for k in range(-KMAX, KMAX+1):
        for s in (+1.0, -1.0):
            c = np.abs((2.0**k) - s*eu)
            if k != 0:
                om = 0 if k > 0 else k
                tot += 2.0*ladder_xint(c, A, Lam, om)
            else:
                for j in range(1, JCAP+1):
                    tot += 2.0*(2.0**(-j))*ladder_xint(c, A, Lam, j)
    return eu*tot

def panels(lo, hi, base, centers, depth=33):
    pts = set([lo, hi])
    for bpt in np.arange(lo, hi+1e-12, base):
        pts.add(float(bpt))
    for c0 in centers:
        for i in range(1, depth+1):
            d = base*(0.5**i)
            for sgn in (+1, -1):
                p = c0 + sgn*d
                if lo < p < hi:
                    pts.add(float(p))
            if d < 1e-10:
                break
    e = np.array(sorted(pts))
    mid = (e[1:]+e[:-1])/2; half = (e[1:]-e[:-1])/2
    keep = half > 1e-13
    un = (mid[keep][:, None] + half[keep][:, None]*GLN[None, :]).ravel()
    wn = (half[keep][:, None]*GLW[None, :]).ravel()
    return un, wn

print("="*74)
print("077c-pre: THE D-TERM SHAPE TEST (rank-2 pole-evaluation ansatz)")
print("="*74)

NG = 8001
y = np.linspace(-ELL, ELL, NG); dy = y[1]-y[0]
rows = [bump(y/ELL)]
for k in range(1, KTRIG+1):
    rows += [rows[0]*np.cos(k*np.pi*y/ELL), rows[0]*np.sin(k*np.pi*y/ELL)]
Mf = np.array(rows)
wtr = np.full(NG, dy); wtr[0] = wtr[-1] = dy/2
NF = 1 << int(np.ceil(np.log2(2*NG)))
FT = rfft(Mf, NF)
CORRf = np.empty((NM, NM, NG))
for i in range(NM):
    cci = irfft(np.conj(FT[i])[None, :]*FT, NF, axis=1)*dy
    CORRf[i] = cci[:, :NG]
upos = np.arange(NG)*dy
splf = [[CubicSpline(upos, CORRf[i, j]) for j in range(NM)] for i in range(NM)]
F0G = (CORRf[:, :, 0] + CORRf[:, :, 0].T)/2.0
fh0 = Mf @ wtr
fh1 = (Mf*np.exp(y)[None, :]) @ wtr
MB = np.outer(fh0, fh1) + np.outer(fh1, fh0)

def paired_matrix(UN, WN, T):
    au = np.abs(UN); ins = au <= 2*ELL - 1e-12
    P = np.zeros((NM, NM))
    for i in range(NM):
        for j in range(i, NM):
            v = np.zeros(len(UN))
            v[ins] = 0.5*(splf[i][j](au[ins]) + splf[j][i](au[ins]))
            val = float(np.sum(WN*v*T))
            P[i, j] = val
            if j > i: P[j, i] = val
    return P

ZS = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))
zs = ZS[ZS <= 700.0]
om = 700.0 + KTRIG*np.pi/ELL + 2.0
NPz = max(16, int(np.ceil(2*ELL*om/np.pi)))
ez = np.linspace(-ELL, ELL, NPz+1)
mz = (ez[1:]+ez[:-1])/2; hz = (ez[1:]-ez[:-1])/2
ynz = (mz[:, None] + hz[:, None]*GLN[None, :]).ravel()
wnz = (hz[:, None]*GLW[None, :]).ravel()
rows2 = [bump(ynz/ELL)]
for k in range(1, KTRIG+1):
    rows2 += [rows2[0]*np.cos(k*np.pi*ynz/ELL), rows2[0]*np.sin(k*np.pi*ynz/ELL)]
Mz = np.array(rows2)
basez = wnz*np.exp(0.5*ynz)
Vre = Mz @ (basez[:, None]*np.cos(np.outer(ynz, zs)))
Vim = Mz @ (basez[:, None]*np.sin(np.outer(ynz, zs)))
Zg = 2.0*(Vre @ Vre.T + Vim @ Vim.T); Zg = (Zg + Zg.T)/2

# the 4-basis
M00 = np.outer(fh0, fh0)
M11 = np.outer(fh1, fh1)
M01 = np.outer(fh0, fh1) + np.outer(fh1, fh0)
BASIS = [M00, M11, M01, F0G]
BN = ["fh0xfh0", "fh1xfh1", "sym01", "F0G"]

UN, WN = panels(-1.10, 1.10, 0.02, [0.0, LOG2, -LOG2])
iu = np.triu_indices(NM)
A_ = np.vstack([Bm[iu] for Bm in BASIS]).T
print("\n   Lam |  ||R||_F   capture%%   leftover_F   leftover_max | coeffs"
      " (00, 11, 01, F0G)")
RES = {}
prev_co = None
for Lam in (8.0, 16.0, 32.0):
    T2 = T2_density(UN, Lam)
    P = paired_matrix(UN, WN, T2)
    Q = MB + (2.0*np.log(Lam) + KAPPA)*F0G - P/NFOLD
    Q = (Q + Q.T)/2
    R = Q - Zg
    sol, _, _, _ = np.linalg.lstsq(A_, R[iu], rcond=None)
    fit = sum(c*Bm for c, Bm in zip(sol, BASIS))
    L = R - fit
    nR = float(np.linalg.norm(R)); nL = float(np.linalg.norm(L))
    cap = 100.0*(1.0 - nL/nR)
    RES[Lam] = dict(normR=nR, leftF=nL, leftMax=float(np.max(np.abs(L))),
                    capture=cap, coeffs=[float(c) for c in sol])
    drift = ""
    if prev_co is not None:
        d = np.max(np.abs(np.array(sol) - prev_co))
        drift = "  max-coeff-drift %.2e" % d
    print("   %3.0f | %.4e   %6.2f%%   %.4e   %.4e | %+.4f %+.4f %+.4f %+.4f%s"
          % (Lam, nR, cap, nL, float(np.max(np.abs(L))),
             sol[0], sol[1], sol[2], sol[3], drift))
    prev_co = np.array(sol)

c8 = np.array(RES[8.0]["coeffs"]); c16 = np.array(RES[16.0]["coeffs"])
c32 = np.array(RES[32.0]["coeffs"])
r1 = np.abs(c16 - c32); r0 = np.abs(c8 - c16)
print("\n   coefficient convergence: |c(8)-c(16)| vs |c(16)-c(32)| per entry:")
for i in range(4):
    rate = (np.log(r0[i]/max(r1[i], 1e-300))/np.log(2.0)) if r1[i] > 0 else float('inf')
    print("     %-8s : %.3e -> %.3e   (order ~ %.2f; Lam^-2 pred = 2)"
          % (BN[i], r0[i], r1[i], rate))
json.dump({str(int(k)): v for k, v in RES.items()},
          open(os.path.join(OUT, "077c_shape_test.json"), "w"),
          indent=1, default=float)
print("\n[JSON -> _out/077c_shape_test.json]")
print("""
READING: capture >= ~99%% with leftover at the ~2e-3 scalar grade = the
rank-2 pole-evaluation ansatz CONFIRMED — 077c's derivation target is
fixed (derive the four coefficients from Connes §VIII's B_Lam/B_{Lam,0}
passage; bullseyes = these fitted values + their Lam-convergence).
Lower capture or structured leftover = the ansatz is incomplete; read
the leftover's anatomy before deriving.""")
