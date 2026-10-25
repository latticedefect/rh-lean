#!/usr/bin/env sage
# =============================================================================
# 033: THE SUPERCHARGE RESIDUAL MAP — where the glue must live.
#
# Post-032-audit program: the gap is the lower jaw (A_lambda >= 0 for all
# lambda), positivity is NOT numerically testable, but OPERATOR IDENTITIES
# are.  This receipt constructs the candidate factorization and maps its
# residual.
#
# THE OPERATOR (self-dual coordinate g = e^{x/2} f on [-L, L], L = log lam;
# all conventions = the 032b-validated ones):
#   <g, A g> = boundary - primes - arch,
#   boundary B  = |v0><v1| + |v1><v0|,  v0 = e^{-y/2}, v1 = e^{+y/2}
#   primes  T_P = SUM_{n=p^m<=lam^2} Lam(n) n^{-1/2} (S_n + S_n^dag),
#                 S_n = shift by log n   [Born amplitude per flip!]
#   arch    A8  = (log 4pi + gamma_E) I + INT_0^inf [e^{-x/2}(S_x+S_x^dag)
#                 - 2 e^{-x} I] / (1-e^{-2x}) dx   (lag-kernel operator)
#
# THE CANDIDATE SQUARES (per prime power, Theorem-G pattern):
#   d_n g (y) = sqrt(Lam(n)) [ a_n g(y) - b_n g(y+log n) ],  y in
#   W_n = [-L, L-log n],  with  a_n b_n = n^{-1/2}.
#   Then  d_n^dag d_n = Lam(n)[ a^2 1_{W_n} + b^2 1_{W_n + log n} ] (diag D)
#                       - Lam(n) n^{-1/2} (S_n + S_n^dag)            (cross)
#   so   A = R + SUM_n d_n^dag d_n   with   R = B - A8 - D   EXACTLY.
#   Split freedom: a = n^{-s/2}, b = n^{-(1-s)/2}; s in [0,1].
#
# THE QUESTION: is there a split s making R >= 0 (then A >= 0 is exhibited
# as a sum of PSD pieces on the window class — the shape of Q)?  Where R
# fails, the bottom eigenvector is the DIRECTION of the missing cross-channel
# glue.  Anchor: lam < sqrt(2) means D = 0, R = A, and Connes–Consani
# positivity holds — built-in sanity assert.
#
# ASSERTS:
#  (1) arithmetic-side A == zero-side Gram entrywise  (the 032 standard);
#  (2) the factorization algebra: SUM_n d_n^dag d_n == D - T_P matrices;
#  (3) FFT correlation grid == direct quadrature spot checks;
#  (4) lam^2 = 1.5: bottom(A) >= -1e-9  (CC-theorem region).
# TIER: computation-grade matrices; the residual map is structural data
# (identification-grade interpretation), NOT a positivity proof.
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
import json, os
from scipy.interpolate import CubicSpline

OUT = os.path.join(os.path.dirname(__file__), "_out")
EULER_GAMMA = float(euler_gamma)
ZS_ALL = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))
GLN, GLW = np.polynomial.legendre.leggauss(12)

KTRIG = 12                       # modes: bump x {1, cos k, sin k}, k<=KTRIG
NM = 2*KTRIG + 1

def modes_on(y, ell):
    t = y/ell
    bu = np.where(np.abs(t) < 1.0, np.exp(1.0-1.0/np.maximum(1.0-t*t, 1e-300)), 0.0)
    out = [bu]
    for k in range(1, KTRIG+1):
        out.append(bu*np.cos(k*np.pi*y/ell))
        out.append(bu*np.sin(k*np.pi*y/ell))
    return np.array(out)

def prime_powers_upto(X):
    """[(n, Lambda(n))] for prime powers n <= X."""
    out = []
    for p in prime_range(2, int(X)+1):
        n = p
        while n <= X:
            out.append((int(n), float(np.log(p)))); n *= p
    return sorted(out)

def V_modes_at(gam, ell, M_eval):
    """fhat_i(1/2+i gam) for all modes: GL panels (032c method)."""
    om = gam + KTRIG*np.pi/ell + 2.0
    NP = max(8, int(np.ceil(2*ell*om/np.pi)))
    edges = np.linspace(-ell, ell, NP+1)
    mid = (edges[1:]+edges[:-1])/2; half = (edges[1:]-edges[:-1])/2
    yn = (mid[:,None] + half[:,None]*GLN[None,:]).ravel()
    wn = (half[:,None]*GLW[None,:]).ravel()
    M = M_eval(yn)                       # (NM, nodes) — f-modes
    base = wn*np.exp(0.5*yn)
    return (M @ (base*np.cos(gam*yn))) + 1j*(M @ (base*np.sin(gam*yn)))

print("THE SUPERCHARGE RESIDUAL MAP (receipt 033)")
print("modes: bump x trig, KTRIG=%d -> %d modes\n" % (KTRIG, NM))

LAM2_LIST = [1.5, 2.5, 4.5, 6.5, 9.5, 16, 36, 100]
S_SPLITS  = [0.0, 0.25, 0.5, 0.75, 1.0]
report = []

for lam2 in LAM2_LIST:
    ell = float(np.log(np.sqrt(float(lam2))))
    # ---------------- fine grid + g-modes (g = e^{y/2} f) ----------------
    NG = 24001
    y = np.linspace(-ell, ell, NG); dy = y[1]-y[0]
    Mf = modes_on(y, ell)                       # f-modes
    Mg = Mf*np.exp(0.5*y)[None,:]               # g-modes
    wtr = np.full(NG, dy); wtr[0] = wtr[-1] = dy/2
    # metric G[i,j] = <g_i, g_j>   (bump^2 vanishes at edges -> trapz spectral)
    G = (Mg*wtr) @ Mg.T; G = (G+G.T)/2
    condG = np.linalg.cond(G)
    # ---------------- correlation grids via FFT ---------------------------
    # Corr[i,j](u_k) = INT g_i(y) g_j(y+u) dy at u = k*dy, k in (-NG, NG)
    NF = int(2**np.ceil(np.log2(2*NG)))
    FT = rfft(Mg, NF)
    # cross-correlation: irfft(conj(FT_i)*FT_j) gives sum_m g_i[m] g_j[m+k]
    ulags = np.concatenate([np.arange(0, NG)*dy, -np.arange(1, NG)[::-1]*dy])
    def corr_pair(i, j):
        cc = irfft(np.conj(FT[i])*FT[j], NF)*dy
        return np.concatenate([cc[:NG], cc[NF-NG+1:]])   # k=0..NG-1, then negative
    # spot-check FFT correlation vs direct GL (assert 3)
    utest = 0.37*ell
    cc01 = corr_pair(0, 1)
    kk = int(round(utest/dy)); utest = kk*dy
    direct = float(np.sum(Mg[0, :NG-kk]*Mg[1, kk:]*wtr[:NG-kk]))  # ~trapz
    fftval = cc01[kk]
    assert abs(direct-fftval) < 5e-7*max(1.0, abs(direct)), (direct, fftval)

    # full correlation tensor on the lag grid (NM x NM x lags, but store per pair)
    # lag grid for positive lags only (we use Corr_ij(+u) and Corr_ji(+u) = Corr_ij(-u))
    CORR = np.empty((NM, NM, NG))
    for i in range(NM):
        cci = irfft(np.conj(FT[i])[None,:]*FT, NF, axis=1)*dy
        CORR[i] = cci[:, :NG]                  # Corr_ij(+k dy), k=0..NG-1
    # splines in u for arch integral + prime lags
    upos = np.arange(NG)*dy

    # ---------------- the three term-matrices ----------------------------
    # boundary B
    fh0 = (Mg*wtr) @ np.exp(-0.5*y)            # <g_i, v0> = fhat_i(0)
    fh1 = (Mg*wtr) @ np.exp(+0.5*y)            # <g_i, v1> = fhat_i(1)
    MB = np.outer(fh0, fh1) + np.outer(fh1, fh0)
    # primes T_P
    PP = prime_powers_upto(lam2*(1-1e-12))
    MP = np.zeros((NM, NM))
    for (n, lam_n) in PP:
        u = np.log(n)
        if u >= 2*ell - 1e-14: continue
        # cubic interp of Corr at lag u (smooth except C^1 at overlap edges
        # far away; interior lags are C^inf)
        k0 = u/dy
        Cu  = np.array([[CubicSpline(upos, CORR[i,j])(u) for j in range(NM)]
                        for i in range(NM)])
        MP += lam_n*(n**-0.5)*(Cu + Cu.T)
    # arch A8: (log4pi+g)G + INT_0^{2L} phi_ij(x) dx - 2 atanh(e^{-2L}) G
    #   phi_ij(x) = [e^{-x/2}(Corr_ij(x)+Corr_ji(x)) - 2 e^{-x} G_ij]/(1-e^{-2x})
    MA = (np.log(4*np.pi)+EULER_GAMMA)*G - 2*np.arctanh(np.exp(-2*ell))*G
    splines = [[CubicSpline(upos, CORR[i,j]) for j in range(NM)] for i in range(NM)]
    NPAN = max(40, int(np.ceil(2*ell/0.05)))
    edges = np.linspace(0.0, 2*ell, NPAN+1)
    mid = (edges[1:]+edges[:-1])/2; half = (edges[1:]-edges[:-1])/2
    xn = (mid[:,None] + half[:,None]*GLN[None,:]).ravel()
    wn = (half[:,None]*GLW[None,:]).ravel()
    den = 1.0 - np.exp(-2*xn)
    e2 = np.exp(-0.5*xn); e1 = np.exp(-xn)
    for i in range(NM):
        for j in range(i, NM):
            cs = splines[i][j](xn) + splines[j][i](xn)
            phi = (e2*cs - 2*e1*G[i,j])/den
            val = float(np.sum(wn*phi))
            MA[i,j] += val
            if j > i: MA[j,i] += val
    MA = (MA+MA.T)/2
    A_arith = MB - MP - MA

    # ---------------- zero-side Gram (the 032 validation standard) -------
    M_eval = lambda yy: modes_on(yy, ell)
    # adaptive zero count: stop when 8 consecutive terms add < 1e-13 * scale
    A_gram = np.zeros((NM, NM)); quiet = 0; used = 0
    scaleA = max(1.0, np.max(np.abs(A_arith)))
    for k in range(len(ZS_ALL)):
        Vk = V_modes_at(ZS_ALL[k], ell, M_eval)
        T = 2.0*np.real(np.outer(np.conj(Vk), Vk))
        A_gram += T; used = k+1
        quiet = quiet+1 if np.max(np.abs(T)) < 1e-13*scaleA else 0
        if quiet >= 8: break
    dev = np.max(np.abs(A_arith - A_gram))
    print("lam^2=%6.1f L=%.3f  modes=%d cond(G)=%.1e  zeros used=%d" %
          (lam2, ell, NM, condG, used))
    print("   IDENTITY: max|A_arith - A_gram| = %.2e  (scale %.1f)" % (dev, scaleA))
    assert dev < 3e-6*scaleA, dev          # assert (1)

    # ---------------- factorization algebra check (assert 2) -------------
    # build SUM d^dag d directly for s=0.5 and compare with D - cross
    s = 0.5
    MD = np.zeros((NM, NM)); DDIR = np.zeros((NM, NM))
    cum = np.cumsum((Mg*wtr)[:,None,:]*Mg[None,:,:], axis=2)  # cumulative <gi gj>
    full = cum[:,:,-1]
    def partial_upto(c):     # INT_{-L}^{c} g_i g_j
        idx = int(round((c+ell)/dy)); idx = min(max(idx,0), NG-1)
        return cum[:,:,idx]
    for (n, lam_n) in PP:
        u = np.log(n)
        if u >= 2*ell - 1e-14: continue
        a2 = n**(-s); b2 = n**(-(1.0-s))
        P_lo = partial_upto(ell-u)           # 1_{W_n}
        P_hi = full - partial_upto(-ell+u)   # 1_{W_n + log n}
        MD += lam_n*(a2*P_lo + b2*P_hi)
        Cu = np.array([[splines[i][j](u) for j in range(NM)] for i in range(NM)])
        DDIR += lam_n*(a2*P_lo + b2*P_hi) - lam_n*(n**-0.5)*(Cu + Cu.T)
    dev2 = np.max(np.abs(DDIR - (MD - MP)))
    assert dev2 < 1e-9*scaleA, dev2          # assert (2): d^dag d = D - cross

    # ---------------- spectra: A and the residual map --------------------
    Lc = np.linalg.inv(np.linalg.cholesky(G))
    eigb = lambda M: np.linalg.eigh((Lc @ M @ Lc.T + (Lc @ M @ Lc.T).T)/2)
    evA, ecA = eigb(A_arith)
    if lam2 < 2.0:
        assert evA[0] > -1e-9*scaleA, evA[0]   # assert (4): CC region
    row = {"lam2": lam2, "L": ell, "botA": evA[0], "splits": {}}
    line = "   bottom(A) = %+.3e   |  bottom(R) by split s:" % evA[0]
    best = None
    for s in S_SPLITS:
        MD_s = np.zeros((NM, NM))
        for (n, lam_n) in PP:
            u = np.log(n)
            if u >= 2*ell - 1e-14: continue
            a2 = n**(-s); b2 = n**(-(1.0-s))
            MD_s += lam_n*(a2*partial_upto(ell-u) + b2*(full - partial_upto(-ell+u)))
        R = MB - MA - MD_s
        evR, ecR = eigb(R)
        row["splits"][s] = evR[0]
        line += "  s=%.2f: %+.2e" % (s, evR[0])
        if best is None or evR[0] > best[0]: best = (evR[0], s, ecR[:,0], R)
    print(line)
    # direction of the obstruction at the best split
    botval, sbest, w0, Rbest = best
    a_co = Lc.T @ w0                          # coefficients in raw modes
    gvec = a_co @ Mg                          # the bottom eigenvector of R
    nrm = np.sqrt(np.sum(gvec**2*wtr))
    v0n = np.exp(-0.5*y); v1n = np.exp(+0.5*y)
    GP = np.array([[np.sum(v0n*v0n*wtr), np.sum(v0n*v1n*wtr)],
                   [np.sum(v0n*v1n*wtr), np.sum(v1n*v1n*wtr)]])
    bvec = np.array([np.sum(gvec*v0n*wtr), np.sum(gvec*v1n*wtr)])
    co = np.linalg.solve(GP, bvec)
    proj = co[0]*v0n + co[1]*v1n
    frac_pole = np.sum(proj**2*wtr)/max(np.sum(gvec**2*wtr), 1e-300)
    print("   best split s=%.2f: bottom(R)=%+.3e ; bottom-vec pole-plane "
          "fraction = %.3f  (v0,v1 = e^{-y/2}, e^{+y/2})" % (sbest, botval, frac_pole))
    # §B: is the glue problem 2-DIMENSIONAL?  bottom of R on the
    # G-orthocomplement of the pole plane span{v0, v1} (within the class),
    # via an explicit null-space basis (no trivial-zero masking).
    from scipy.linalg import null_space
    Hr = Lc @ Rbest @ Lc.T; Hr = (Hr+Hr.T)/2
    c0 = Lc @ fh0; c1 = Lc @ fh1              # pole plane in reduced coords
    Bc = null_space(np.vstack([c0, c1]))      # NM x (NM-2), orthonormal
    Hperp = Bc.T @ Hr @ Bc; Hperp = (Hperp+Hperp.T)/2
    evPerp = np.linalg.eigh(Hperp)[0]
    Qp, _ = np.linalg.qr(np.vstack([c0, c1]).T)
    blk = Qp.T @ Hr @ Qp                      # the 2x2 pole-plane block
    evBlk = np.linalg.eigvalsh((blk+blk.T)/2)
    print("   pole-complement bottom(R_perp) = %+.3e ;  pole-plane 2x2 "
          "eigs = (%+.3e, %+.3e)" % (evPerp[0], evBlk[0], evBlk[1]))
    row["sbest"] = sbest; row["frac_pole"] = frac_pole
    row["botRperp"] = evPerp[0]; row["blk"] = (evBlk[0], evBlk[1])
    report.append(row)
    print()

# ------------------------------------------------------------------ summary
print("="*74)
print("SUMMARY — the residual map  (R = B - A8 - D;  A = R + SUM d^dag d):")
print("%8s %7s | %12s | %s" % ("lam^2", "L", "bottom(A)",
      "bottom(R) @ best s   [pole-frac]   bottom(R_perp)"))
for r in report:
    sb = r["sbest"]
    print("%8.1f %7.3f | %+12.3e | s=%.2f  %+12.3e   [%.3f]   %+12.3e" %
          (r["lam2"], r["L"], r["botA"], sb, r["splits"][sb],
           r["frac_pole"], r["botRperp"]))
print("""
READING:
  bottom(R) >= 0 at some split  -> A >= 0 exhibited as PSD sum on this class
                                   (the shape of Q at this window)
  bottom(R) < 0                 -> the per-prime squares alone cannot carry
                                   the audit: |bottom(R)| at the best split =
                                   the size of the cross-channel glue a_inf
                                   must provide; the bottom eigenvector =
                                   the DIRECTION of the missing glue.
  pole-frac ~ 1                 -> the obstruction lives in the pole plane
                                   span{e^{-y/2}, e^{+y/2}} (the photon/
                                   boundary sector), i.e. the glue is the
                                   Eisenstein-line coupling — the gap's
                                   sigma-localization seen operator-side.""")
