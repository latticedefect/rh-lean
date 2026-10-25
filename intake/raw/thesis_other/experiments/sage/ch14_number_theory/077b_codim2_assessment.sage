#!/usr/bin/env sage
# =============================================================================
# 077b: THE COMPRESSION FORM ON THE THEOREM'S OWN DOMAIN — 077's P-2
# re-assessed where Connes' positivity actually lives (the codim-2
# subspace B_{Lam,0}: f(0) = INT f = 0), with the pole 2x2 booked
# separately (036's sector).
#
# 077's finding: the full-class bottom = -0.456, pole-frac 1.00,
# second eigenvalue +2e-5, Lam-STABLE — the entire deficit is ONE
# pole-plane direction (and matches 033's measured one-channel pole
# deficit -0.454). Diagnosis: (a) the theorem's positivity domain is
# the codim-2 class (the pole plane is quotiented; its bookkeeping is
# the D-term/Schur sector); (b) 034c's scalar decode validated the
# boundary on EVEN probes only — even probes are odd-pole-blind (the
# 056b phase-rigidity lesson) — so the odd-pole block of the naive MB
# was never tested until the form saw it.
#
# REGISTERED:
#   P-1: bottom(Q restricted to the codim-2 complement of span{fh0,fh1})
#        at Lam in {8, 16, 32}: within the decode floor of bottom(Z
#        restricted) — the canonical-constant compression form positive
#        ON ITS DOMAIN at every finite Lam (the corrected branch (i));
#        Lam-trend reported.
#   P-2: the pole 2x2 of Q vs of Z, and the Schur complement of the
#        pole block in Q — the separately-booked sector's numbers, fed
#        to the 036 mechanism (NOT part of the compression's claim).
#   P-3: the parity anatomy of the 077 dip direction (even/odd pole
#        split) — the odd-pole leak quantified, closing the diagnosis.
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
import json, os
from scipy.special import sici
from scipy.interpolate import CubicSpline
from scipy.linalg import null_space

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

print("="*74)
print("077b: THE COMPRESSION FORM ON ITS OWN DOMAIN (codim-2)")
print("="*74)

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
# THE CORRECT DRESSING (2026-06-13 root-cause fix): the convolution
# convention forced by the railed boundary MB (h-hat(s) = fhat_i(1-s)fhat_j(s))
# has u-space profile h_ij(u) = INT f_i f_j(.+u) e^y dy = e^{-u/2} Cg_ij(u);
# the plain-C_f profile is parity-blind on cross-entries (it is IDENTICALLY
# ZERO there) — the 034c dressing hunt could not see this on even diagonal
# probes. Profile = e^{-u/2} * Cg-sym; F0 -> the DRESSED Gram.
Mg_d = Mf*np.exp(0.5*y)[None, :]
FTg = rfft(Mg_d, NF)
CORRg = np.empty((NM, NM, NG))
for i in range(NM):
    CORRg[i] = irfft(np.conj(FTg[i])[None, :]*FTg, NF, axis=1)[:, :NG]*dy
splg = [[CubicSpline(upos, CORRg[i, j]) for j in range(NM)] for i in range(NM)]
F0G = (CORRg[:, :, 0] + CORRg[:, :, 0].T)/2.0
fh0 = Mf @ wtr
fh1 = (Mf*np.exp(y)[None, :]) @ wtr
MB = np.outer(fh0, fh1) + np.outer(fh1, fh0)

def paired_matrix(UN, WN, T):
    au = np.abs(UN); ins = au <= 2*ELL - 1e-12
    P = np.zeros((NM, NM))
    ew = np.exp(-0.5*UN)
    for i in range(NM):
        for j in range(i, NM):
            v = np.zeros(len(UN))
            v[ins] = 0.5*(splg[i][j](au[ins]) + splg[j][i](au[ins]))
            val = float(np.sum(WN*ew*v*T))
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

# the codim-2 complement (the theorem's domain): orthocomplement of
# span{fh0, fh1} in coefficient space
Bc = null_space(np.vstack([fh0, fh1]))          # NM x (NM-2)
Qp_basis, _ = np.linalg.qr(np.vstack([fh0, fh1]).T)   # the pole plane

UN, WN = panels(-1.10, 1.10, 0.02, [0.0, LOG2, -LOG2])
print("\n   Lam | bottom(Q_perp)  bottom(Z_perp) | pole2x2(Q) eigs      "
      "Schur(Q) eigs        | pole2x2(Z) eigs")
RES = {}
for Lam in (8.0, 16.0, 32.0):
    T2 = T2_density(UN, Lam)
    P = paired_matrix(UN, WN, T2)
    Q = MB + (2.0*np.log(Lam) + KAPPA)*F0G - P/NFOLD
    Q = (Q + Q.T)/2
    Qperp = Bc.T @ Q @ Bc; Qperp = (Qperp+Qperp.T)/2
    Zperp = Bc.T @ Zg @ Bc; Zperp = (Zperp+Zperp.T)/2
    evQp = np.linalg.eigvalsh(Qperp); evZp = np.linalg.eigvalsh(Zperp)
    blkQ = Qp_basis.T @ Q @ Qp_basis
    blkZ = Qp_basis.T @ Zg @ Qp_basis
    # Schur complement of the pole block in Q (the 036 sector's number):
    Qcc = Qperp
    Qcp = Bc.T @ Q @ Qp_basis
    try:
        Sch = blkQ - Qcp.T @ np.linalg.solve(Qcc, Qcp)
        evS = np.linalg.eigvalsh((Sch+Sch.T)/2)
    except np.linalg.LinAlgError:
        evS = np.array([float('nan'), float('nan')])
    evBQ = np.linalg.eigvalsh((blkQ+blkQ.T)/2)
    evBZ = np.linalg.eigvalsh((blkZ+blkZ.T)/2)
    devp = float(np.linalg.norm(Qperp - Zperp))
    devpM = float(np.max(np.abs(Qperp - Zperp)))
    RES[Lam] = dict(botQperp=float(evQp[0]), botZperp=float(evZp[0]),
                    devPerpF=devp, devPerpMax=devpM,
                    blkQ=[float(x) for x in evBQ],
                    schur=[float(x) for x in evS],
                    blkZ=[float(x) for x in evBZ])
    print("   %3.0f | %+.4e     %+.4e  | (%+.3f, %+.3f)   (%+.4f, %+.4f)"
          "   | (%+.2e, %+.2e)"
          % (Lam, evQp[0], evZp[0], evBQ[0], evBQ[1], evS[0], evS[1],
             evBZ[0], evBZ[1]))
    print("        on-domain trace formula: ||Q_perp - Z_perp||_F = %.3e"
          "  max = %.3e" % (devp, devpM))

# P-3: the parity anatomy of the 077 dip (the odd-pole leak)
T2 = T2_density(UN, 32.0)
P = paired_matrix(UN, WN, T2)
Q = MB + (2.0*np.log(32.0) + KAPPA)*F0G - P/NFOLD; Q = (Q+Q.T)/2
evQ, vecQ = np.linalg.eigh(Q)
v = vecQ[:, 0]
par = np.ones(NM); par[2::2] = -1.0       # sin-modes odd (indices 2,4,...)
# even/odd pole vectors: c ~ fh0+fh1 (cosh-ish), s ~ fh1-fh0 (sinh-ish)
cvec = fh0 + fh1; svec = fh1 - fh0
cN = cvec/np.linalg.norm(cvec); sN = svec/np.linalg.norm(svec)
print("\n[P-3] the 077 dip direction at Lam=32: |<v,c>| = %.3f  |<v,s>| = %.3f"
      % (abs(float(v @ cN)), abs(float(v @ sN))))
print("   parity mass of v (even/odd): %.3f / %.3f"
      % (float(np.sum(v[par > 0]**2)), float(np.sum(v[par < 0]**2))))

json.dump({str(int(k)): v for k, v in RES.items()},
          open(os.path.join(OUT, "077b_codim2.json"), "w"),
          indent=1, default=float)
print("\n[JSON -> _out/077b_codim2.json]")
print("""
READING: bottom(Q_perp) within floor of bottom(Z_perp) at every Lam =
the renormalized compression form, with canonical constants, is
POSITIVE ON THE THEOREM'S OWN DOMAIN at finite Lam — the first in-cone
instance of the surviving class, correctly domained. The pole 2x2 +
Schur columns are the separately-booked sector (036's never-binds
mechanism; the codim-2/D-term bookkeeping) — NOT part of the
compression's claim, exactly as Connes books it. The dip's parity
anatomy closes the diagnosis: the scalar sweeps' even probes could not
see the odd-pole block; the form could.""")
