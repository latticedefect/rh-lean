#!/usr/bin/env sage
# =============================================================================
# 042g: THE NO-PRIME CONTROL — is the Kepler 3/2 archimedean geometry?
#
# 042e killed the two-sector-sum; 042f killed the ledger-action class (the
# measured lnS decays SMOOTHLY between channel entries — it cannot be a
# function of the discrete ledger). Remaining candidate class: continuous
# window geometry. THE DISCRIMINATOR: recompute the golden 2x2 sweep with
# the prime operator REMOVED (A_0 = B + log5*G - 2*A_inf; no T_P). If the
# soft eigenvalue still obeys ln S = a - c*lambda^p with p ~ 3/2, the
# mechanism is pure archimedean/window geometry (the BPT orbital clock —
# a geometric candidate — strengthens, and the analytic target becomes
# the much simpler no-prime operator). If the no-prime law differs
# qualitatively, the smooth prime-arch interplay carries the exponent.
# NOTE: with T_P dropped this is NOT any L-function's windowed form — no
# zero-side identity applies; it is an exactly-computable operator
# question about the same Schur object. Machinery = 042's, minus MPK.
# =============================================================================
import numpy as np, json, os
from scipy.linalg import null_space
from scipy.interpolate import CubicSpline
OUT = os.path.join(os.path.dirname(__file__), "_out")
EULER_GAMMA = float(euler_gamma); KTRIG = 12; NM = 2*KTRIG+1
GLN, GLW = np.polynomial.legendre.leggauss(12)

def modes_on(y, ell):
    t = y/ell
    bu = np.where(np.abs(t) < 1.0, np.exp(1.0-1.0/np.maximum(1.0-t*t, 1e-300)), 0.0)
    out = [bu]
    for k in range(1, KTRIG+1):
        out.append(bu*np.cos(k*np.pi*y/ell)); out.append(bu*np.sin(k*np.pi*y/ell))
    return np.array(out)

print("042g: NO-PRIME CONTROL — the golden 2x2 with T_P = 0\n")
LAM2 = [2.5, 3.5, 4.5, 6.0, 7.5, 9.5, 12.0, 14.0, 16.0, 18.0]
rows = []
for lam2 in LAM2:
    ell = float(np.log(np.sqrt(float(lam2)))); NG = 24001
    y = np.linspace(-ell, ell, NG); dy = y[1]-y[0]
    Mg = modes_on(y, ell)*np.exp(0.5*y)[None, :]
    wtr = np.full(NG, dy); wtr[0] = wtr[-1] = dy/2
    G = (Mg*wtr) @ Mg.T; G = (G+G.T)/2
    NF = int(2**np.ceil(np.log2(2*NG))); FT = np.fft.rfft(Mg, NF)
    CORR = np.empty((NM, NM, NG)); upos = np.arange(NG)*dy
    for i in range(NM):
        cc = np.fft.irfft(np.conj(FT[i])[None, :]*FT, NF, axis=1)*dy
        CORR[i] = cc[:, :NG]
    spl = [[CubicSpline(upos, CORR[i, j]) for j in range(NM)] for i in range(NM)]
    MA = (np.log(4*np.pi)+EULER_GAMMA)*G - 2*np.arctanh(np.exp(-2*ell))*G
    NPAN = max(40, int(np.ceil(2*ell/0.05)))
    e = np.linspace(0.0, 2*ell, NPAN+1); mid = (e[1:]+e[:-1])/2; ha = (e[1:]-e[:-1])/2
    xn = (mid[:, None]+ha[:, None]*GLN[None, :]).ravel()
    wn = (ha[:, None]*GLW[None, :]).ravel()
    den = 1.0-np.exp(-2*xn); e2 = np.exp(-0.5*xn); e1 = np.exp(-xn)
    for i in range(NM):
        for j in range(i, NM):
            cs = spl[i][j](xn)+spl[j][i](xn)
            v = float(np.sum(wn*(e2*cs-2*e1*G[i, j])/den))
            MA[i, j] += v
            if j > i: MA[j, i] += v
    MA = (MA+MA.T)/2
    fh0 = (Mg*wtr) @ np.exp(-0.5*y); fh1 = (Mg*wtr) @ np.exp(0.5*y)
    A0 = np.outer(fh0, fh1)+np.outer(fh1, fh0)+np.log(5.0)*G-2.0*MA   # NO T_P
    Lc = np.linalg.inv(np.linalg.cholesky(G)); H = Lc @ A0 @ Lc.T; H = (H+H.T)/2
    c0 = Lc @ fh0; c1 = Lc @ fh1
    Qp, _ = np.linalg.qr(np.vstack([c0, c1]).T)
    Bc = null_space(np.vstack([c0, c1]))
    Hpp = Qp.T @ H @ Qp; Hpc = Qp.T @ H @ Bc; Hcc = Bc.T @ H @ Bc
    S = Hpp - Hpc @ np.linalg.pinv((Hcc+Hcc.T)/2, rcond=1e-10) @ Hpc.T
    evS = np.linalg.eigvalsh((S+S.T)/2)
    rows.append((lam2, float(evS[0]), float(evS[1])))
    print("  lam2=%5.1f  S_soft=%+.5e   S_hard=%+.5e" % (lam2, evS[0], evS[1]))

ok = [(l, s) for (l, s, _) in rows if abs(s) > 1e-12 and s > 0]
print("\nFITS on the no-prime soft eigenvalue (%d resolvable, positive):" % len(ok))
if len(ok) >= 5:
    lam = np.array([np.sqrt(l) for (l, s) in ok])
    lnS = np.log(np.array([s for (l, s) in ok]))
    best = None
    for p in np.arange(0.6, 2.41, 0.05):
        X = np.vstack([np.ones_like(lam), -lam**p]).T
        coef, _, _, _ = np.linalg.lstsq(X, lnS, rcond=None)
        sse = float(np.sum((lnS - X@coef)**2))
        if best is None or sse < best[0]: best = (sse, p, coef)
    print("  best p = %.2f   c = %.4f   a = %.4f   SSE = %.4f"
          % (best[1], best[2][1], best[2][0], best[0]))
    for p in [1.0, 1.5, 2.0]:
        X = np.vstack([np.ones_like(lam), -lam**p]).T
        coef, _, _, _ = np.linalg.lstsq(X, lnS, rcond=None)
        sse = float(np.sum((lnS - X@coef)**2))
        print("  p=%.1f: c=%.4f a=%.4f SSE=%.4f" % (p, coef[1], coef[0], sse))
else:
    print("  (no-prime soft eigenvalue not positive-resolvable across the sweep —")
    print("   report the raw values above; the sign/structure IS the result)")
json.dump({"rows": [[float(a) for a in r] for r in rows]},
          open(os.path.join(OUT, "042g_noprime_control.json"), "w"))
print("""
READING: same lambda^{3/2} law without primes => the Kepler exponent is
archimedean window geometry (boundary-conductor-arch), the BPT clock
candidate strengthens, and the analytic problem simplifies to a no-prime
operator. A qualitatively different law => the smooth prime-arch
interplay carries the exponent and the derivation must track both.""")
