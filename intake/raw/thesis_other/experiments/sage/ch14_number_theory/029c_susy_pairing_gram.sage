#!/usr/bin/env sage
# =============================================================================
# 029c: THE SUSY-PAIRING RATES, RE-TESTED AT PRECISION (the 032-audit flag).
#
# 029b measured delta(lambda) = E0_even - E0_odd for the FULL windowed audit
# with the float engine (W_arch sliver) and reported delta ~ 1e-3 -> 1e-4
# closing ~1/lambda. The 032 audit flagged every sub-1e-3 windowed number
# from that engine as engine-limited (the ~5.5e-4 arch quadrature floor).
# THIS receipt recomputes the SAME family bottoms by the zero-side Gram
# (032c method: Q[i,j] = SUM_gamma 2 Re[conj(fhat_i) fhat_j](1/2+i gamma),
# manifestly the true windowed form over verified zeros, float64 GL panels,
# the 033 V_modes_at convention) and re-measures delta.
#
# EXPECTATION ON RECORD (from 032c): these low-frequency families (mode
# freqs <= 6 pi/ell < gamma_1 at every tested window) evaluate at the zeros
# with exponential Vandermonde-type grading — BOTH parities' bottoms should
# be float-noise-tiny, making the "delta -> 1e-4 closing ~ 1/lambda" RATE
# unresolvable on the verified-zero side. If so, the 029b rate claim is
# completed-retracted (the O(1) finding — bare arch badly split, primes
# restore pairing — stands; it lives at O(1), above any engine floor).
# =============================================================================
import numpy as np
import json, os

OUT = os.path.join(os.path.dirname(__file__), "_out")
GLN, GLW = np.polynomial.legendre.leggauss(12)
ZS = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))
K = 6

def bump(t):
    return np.where(np.abs(t) < 1.0,
                    np.exp(1.0 - 1.0/np.maximum(1.0 - t*t, 1e-300)), 0.0)

def fam_on(y, ell, parity):
    b = bump(y/ell)
    if parity == 'even':
        return np.array([b] + [b*np.cos(k*np.pi*y/ell) for k in range(1, K+1)])
    return np.array([b*np.sin(k*np.pi*y/ell) for k in range(1, K+1)])

def V_at(gam, ell, parity):
    """fhat_i(1/2 + i gam) by GL panels (033 convention: weight e^{y/2})."""
    om = gam + K*np.pi/ell + 2.0
    NP = max(8, int(np.ceil(2*ell*om/np.pi)))
    e = np.linspace(-ell, ell, NP+1)
    mid = (e[1:]+e[:-1])/2; half = (e[1:]-e[:-1])/2
    yn = (mid[:, None] + half[:, None]*GLN[None, :]).ravel()
    wn = (half[:, None]*GLW[None, :]).ravel()
    M = fam_on(yn, ell, parity)
    base = wn*np.exp(0.5*yn)
    return (M @ (base*np.cos(gam*yn))) + 1j*(M @ (base*np.sin(gam*yn)))

def gram_bottom(ell, parity):
    n = K+1 if parity == 'even' else K
    Q = np.zeros((n, n)); quiet = 0; used = 0; scale = 1e-300
    for g in ZS:
        Vk = V_at(float(g), ell, parity)
        T = 2.0*np.real(np.outer(np.conj(Vk), Vk))
        Q += T; used += 1
        scale = max(scale, float(np.max(np.abs(Q))))
        quiet = quiet+1 if float(np.max(np.abs(T))) < 1e-15*scale else 0
        if quiet >= 8:
            break
    # metric
    NG = 6001
    y = np.linspace(-ell, ell, NG); dy = y[1]-y[0]
    w = np.full(NG, dy); w[0] = w[-1] = dy/2
    M = fam_on(y, ell, parity)
    G = (M*w) @ M.T
    L = np.linalg.inv(np.linalg.cholesky(G))
    H = L @ Q @ L.T
    ev = np.linalg.eigvalsh((H+H.T)/2)
    return float(ev[0]), used, float(np.max(np.abs(Q)))

print("029c: SUSY pairing via the zero-side Gram (true windowed form)")
print("029b engine values for comparison: delta(full) was +2e-3 .. ~1e-4\n")
print("  lam^2 |   E0even(Gram)   E0odd(Gram)   delta(Gram)   | zeros  scale")
print("-"*74)
rows = {}
for lam2 in [4, 13, 36, 100, 400]:
    ell = float(np.log(np.sqrt(float(lam2))))
    ee, ue, se = gram_bottom(ell, 'even')
    eo, uo, so = gram_bottom(ell, 'odd')
    rows[str(lam2)] = {"E0e": ee, "E0o": eo, "delta": ee-eo}
    print("  %5d | %+0.3e   %+0.3e   %+0.3e  | %d/%d  %0.2e"
          % (lam2, ee, eo, ee-eo, ue, uo, max(se, so)))
json.dump(rows, open(os.path.join(OUT, "029c_susy_pairing_gram.json"), "w"))
print("""
READING: the zero-side Gram is PSD by construction — bottoms at float-noise
mean the families cannot resolve any margin at verified heights (032c
mechanism: exponential evaluation grading below gamma_1). If delta(Gram)
sits at noise for every window, 029b's sub-1e-3 closure RATES are
completed-retracted as engine artifacts; the O(1) structural finding
(primes restore the even/odd pairing that boundary-arch alone breaks)
stands unchanged — it lives three orders above any floor.""")
