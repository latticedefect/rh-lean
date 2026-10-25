#!/usr/bin/env sage
# =============================================================================
# 075: THE RUNG CERTIFICATE, FIRST INSTANCE — the additive squares on the
# merged lattice at the first spectral rung; the rung margin measured
# against the EM prediction; the zeta-baseline on the same class.
#
# THE ARCHITECTURE (from 073/074b): certificates live at FIXED q per
# spectral rung; the floor gives the rung q* - 1 <= 6/(nu+1/2)^2 at cap
# nu. THIS RECEIPT: cap NUMAX = 18 (comoving class), rung q* = 2^{1/50}
# (q*-1 = 0.013959, at/under the measured floor 0.01398) — chosen
# COMMENSURATE: log 2 = 50 h, so the 2-power prime atoms sit EXACTLY on
# the q-ladder. At windows with reach < log 3 (lam^2 <= 3) EVERY negative
# channel of A^q lives on the single module h*N — the function-field
# window, the cleanest survival test for the additive d*d construction
# whose zeta-version 033 measured failing (the cross-channel overdraft).
#
# THE BOOKKEEPING (derived before the run; asserted in-run):
#   A^q = B - T_P - MA_q
#       = B + (d_arch - C0) G  -  SUM_c cw_c (S_c + S_c^dag),   where
#   C0 = log 4pi + gamma; d_arch = the q-ladder's own diagonal
#   (2 SUM_k wgt_k q^{-k} + tail — POSITIVE, full-rank: the rung's NEW
#   budget beyond 033's rank-2 B); channels c = lattice rungs k*h with
#   cw = wgt_k q^{-k/2} (+ Lambda(2) 2^{-m/2} merged at k = 50m) plus
#   off-lattice primes (3, 5, ...) in mixed windows. Squares (033
#   pattern): d_c g = sqrt(cw_c)[a g(y) - b g(y + u_c)], ab = 1,
#   a^2 = e^{(1-2s)u_c/2}; d^dag d = cw[a^2 P_lo + b^2 P_hi] - cw(S+S^dag)
#   => A^q = R^q + SUM d^dag d,  R^q = B + (d_arch - C0) G - D_s. EXACT.
#
# REGISTERED (before the run):
#   P-1 (rail): arithmetic A (continuum MA) == zero-side Gram on the
#       capped class at <= 3e-6*scale per window (the 032/033 standard;
#       100 zeros, NO adaptive stop — the 036 bug class — tail asserted).
#   P-2 (rail): the factorization closure A^q == R^q + SUM d^dag d
#       entrywise at 1e-9*scale (the 033 assert-2 discipline).
#   P-3 (rung margin): bottom(A^q) > 0 STRICTLY at every (q, window) on
#       the capped class, growing ~ h across q in {1.005, q*, 1.03}
#       (the 19.2 lift, arithmetic-side — meeting 073/074b's geometry
#       from the independent pipeline).
#   P-4 (THE EXPERIMENT — branches registered):
#       (i) hope: R^q >= 0 at the pure window lam^2 = 2.5 — the first
#           working certificate instance anywhere in this program;
#       (ii) honest middle: R^q < 0 but the deficit is SMALLER than the
#           zeta-baseline R = B - MA - D on the SAME class/window — the
#           rung's G-budget + merged lattice measurably help; record
#           the improvement factor and its pole anatomy;
#       (iii) kill: no improvement — the additive route fails at the
#           rung exactly as at q = 1; the function-field mechanism does
#           NOT rescue additive squares (then 075b goes orbit-sum/
#           compression, the 034c machinery, as the only standing shape).
#   P-5 (mixed windows): the off-lattice channels' marginal cost
#       measured at lam^2 = 4.5/6.5/9.5/16 — the incommensurability
#       price in the rung coordinate.
# TIER: computation-grade matrices, identity-railed; no positivity
# evidence claimed (032 method point); the certificate question is
# structural (does a manifestly-PSD assembly exhibit A^q on this class).
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
import json, os
from scipy.interpolate import CubicSpline
from scipy.linalg import null_space

OUT = os.path.join(os.path.dirname(__file__), "_out")
EULER_GAMMA = float(euler_gamma)
C0 = float(np.log(4*np.pi) + EULER_GAMMA)
GLN, GLW = np.polynomial.legendre.leggauss(12)
NUMAX = 18.0
NRUNG = 50
QSTAR = float(2.0**(1.0/NRUNG))
ZS = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))),
              dtype=float)[:100]

print("="*74)
print("075: THE RUNG CERTIFICATE — merged-lattice squares at q* = 2^{1/%d}"
      % NRUNG)
print("     (q* - 1 = %.6f, floor-consistent at cap %.0f)" % (QSTAR-1, NUMAX))
print("="*74)

def modes_on(yv, l, K):
    t = yv/l
    bu = np.where(np.abs(t) < 1.0, np.exp(1.0-1.0/np.maximum(1.0-t*t, 1e-300)), 0.0)
    out = [bu]
    for k in range(1, K+1):
        out.append(bu*np.cos(k*np.pi*yv/l))
        out.append(bu*np.sin(k*np.pi*yv/l))
    return np.array(out)

def prime_powers_upto(X):
    out = []
    for p in prime_range(2, int(X)+1):
        n = p
        while n <= X:
            out.append((int(n), float(np.log(p)))); n *= p
    return sorted(out)

REPORT = {}
for lam2 in (2.5, 4.5, 6.5, 9.5, 16.0):
    ell = float(np.log(np.sqrt(lam2)))
    K = max(2, int(np.floor(NUMAX*ell/np.pi)))
    NM = 2*K+1
    NG = 24001
    y = np.linspace(-ell, ell, NG); dy = y[1]-y[0]
    Mf = modes_on(y, ell, K)
    Mg = Mf*np.exp(0.5*y)[None, :]
    wtr = np.full(NG, dy); wtr[0] = wtr[-1] = dy/2
    G = (Mg*wtr) @ Mg.T; G = (G+G.T)/2
    NF = 1 << int(np.ceil(np.log2(2*NG))); FT = rfft(Mg, NF)
    CORR = np.empty((NM, NM, NG))
    for i in range(NM):
        cci = irfft(np.conj(FT[i])[None, :]*FT, NF, axis=1)*dy
        CORR[i] = cci[:, :NG]
    upos = np.arange(NG)*dy
    spl = [[CubicSpline(upos, CORR[i, j]) for j in range(NM)] for i in range(NM)]
    cum = np.cumsum((Mg*wtr)[:, None, :]*Mg[None, :, :], axis=2)
    full = cum[:, :, -1]
    def partial_upto(c):
        idx = int(round((c+ell)/dy)); idx = min(max(idx, 0), NG-1)
        return cum[:, :, idx]
    def corr_at(u):
        return np.array([[spl[i][j](u) for j in range(NM)] for i in range(NM)])

    # ---------------- the term matrices --------------------------------------
    fh0 = (Mg*wtr) @ np.exp(-0.5*y)
    fh1 = (Mg*wtr) @ np.exp(+0.5*y)
    MB = np.outer(fh0, fh1) + np.outer(fh1, fh0)
    PP = [(n, ln) for (n, ln) in prime_powers_upto(lam2*(1-1e-12))
          if np.log(n) < 2*ell - 1e-14]
    MP = np.zeros((NM, NM))
    for (n, ln) in PP:
        Cu = corr_at(np.log(n))
        MP += ln*(n**-0.5)*(Cu + Cu.T)
    # continuum arch (zeta reference)
    NPAN = max(40, int(np.ceil(2*ell/0.05)))
    e = np.linspace(0.0, 2*ell, NPAN+1)
    m_ = (e[1:]+e[:-1])/2; h_ = (e[1:]-e[:-1])/2
    xn = (m_[:, None] + h_[:, None]*GLN[None, :]).ravel()
    wn = (h_[:, None]*GLW[None, :]).ravel()
    den = 1.0 - np.exp(-2*xn); e2 = np.exp(-0.5*xn); e1 = np.exp(-xn)
    MA = C0*G - 2*np.arctanh(np.exp(-2*ell))*G
    for i in range(NM):
        for j in range(i, NM):
            cs = spl[i][j](xn) + spl[j][i](xn)
            v = float(np.sum(wn*(e2*cs - 2*e1*G[i, j])/den))
            MA[i, j] += v
            if j > i: MA[j, i] += v
    MA = (MA+MA.T)/2
    A = MB - MP - MA

    # ---------------- P-1: the identity rail ---------------------------------
    om = float(ZS.max()) + NUMAX + 4.0
    NPy = max(8, int(np.ceil(2*ell*om/np.pi)))
    ey = np.linspace(-ell, ell, NPy+1)
    my = (ey[1:]+ey[:-1])/2; hy = (ey[1:]-ey[:-1])/2
    yn = (my[:, None] + hy[:, None]*GLN[None, :]).ravel()
    wy = (hy[:, None]*GLW[None, :]).ravel()
    Mn = modes_on(yn, ell, K)
    base = wy*np.exp(0.5*yn)
    Vre = Mn @ (base[:, None]*np.cos(np.outer(yn, ZS)))
    Vim = Mn @ (base[:, None]*np.sin(np.outer(yn, ZS)))
    Agram = 2.0*(Vre @ Vre.T + Vim @ Vim.T)
    tailz = 2.0*(Vre[:, -10:] @ Vre[:, -10:].T + Vim[:, -10:] @ Vim[:, -10:].T)
    scale = max(1.0, float(np.max(np.abs(A))))
    # truncation guard: last-10 block small vs the 3e-6 rail AND the per-zero
    # terms decaying steeply (so the beyond-cache remainder is bounded by it)
    t50 = float(np.max(np.abs(Vre[:, 50]))**2 + np.max(np.abs(Vim[:, 50]))**2)
    t99 = float(np.max(np.abs(Vre[:, 99]))**2 + np.max(np.abs(Vim[:, 99]))**2)
    assert np.max(np.abs(tailz)) < 1e-9*scale, "zero-tail not negligible"
    assert t99 < 0.2*t50 + 1e-300, "zero-term decay not steep"
    dev = float(np.max(np.abs(A - Agram)))
    print("\nlam^2=%5.1f  L=%.3f  K=%2d (dim %2d)  |A_arith - A_gram| = %.2e"
          "  (scale %.2f)" % (lam2, ell, K, NM, dev, scale))
    assert dev < 3e-6*scale, dev

    # ---------------- the q-ladder arch + its diagonal -----------------------
    def MAq_terms(q):
        """returns (cross-channel list [(u, cw)], d_arch_total) for MA_q,
        exactly mirroring the 070b/073 ladder bookkeeping."""
        lq = float(np.log(q))
        Kk = int(np.ceil(2*ell/lq)) - 1
        while (Kk+1)*lq < 2*ell: Kk += 1
        ks = np.arange(1, Kk+1, dtype=float)
        wgt = lq/(1.0 - q**(-2.0*ks))
        chans = [(float(k*lq), float(w*q**(-0.5*k)))
                 for k, w in zip(ks, wgt)]
        d_arch = 2.0*float(np.sum(wgt*q**(-1.0*ks)))
        tail = 0.0; mq = 0
        while True:
            tm = q**(-(Kk+1)*(1.0+2*mq))/(1.0 - q**(-(1.0+2*mq)))
            tail += tm
            if tm < 1e-18: break
            mq += 1
        d_arch += 2.0*lq*tail
        return chans, d_arch

    def MAq_matrix(q):
        chans, d_arch = MAq_terms(q)
        M = (C0 - d_arch)*G
        for (u, cw) in chans:
            Cu = corr_at(u)
            M += cw*(Cu + Cu.T)
        return (M+M.T)/2

    # ---------------- P-3: the rung margins ----------------------------------
    line = "   rung margins bottom(A^q):"
    margins = {}
    Lc = np.linalg.inv(np.linalg.cholesky(G))
    eigb = lambda M: np.linalg.eigh((Lc @ M @ Lc.T + (Lc @ M @ Lc.T).T)/2)
    evA = eigb(A)[0]
    for q in (1.005, QSTAR, 1.03):
        Aq = MB - MP - MAq_matrix(q)
        evq = eigb(Aq)[0]
        margins[q] = float(evq[0])
        line += "  q=%.4f: %+.3e" % (q, evq[0])
    print(line + "   [bottom(A) = %+.2e]" % evA[0])

    # ---------------- P-4/P-5: the squares at the rung ------------------------
    chans, d_arch = MAq_terms(QSTAR)
    Aq = MB - MP - MAq_matrix(QSTAR)
    # merge: 2-powers sit ON the lattice (log 2 = NRUNG*h): fold their cw in
    h = float(np.log(QSTAR))
    merged = {}
    for (u, cw) in chans:
        merged[round(u/h)] = [u, cw]
    off_lattice = []
    for (n, ln) in PP:
        u = float(np.log(n))
        kk = u/h
        if abs(kk - round(kk)) < 1e-9 and round(kk) in merged:
            merged[round(kk)][1] += ln*(n**-0.5)
        else:
            off_lattice.append((u, ln*(n**-0.5)))
    channels = [tuple(v) for v in merged.values()] + off_lattice
    n_lat = len(merged); n_off = len(off_lattice)

    def D_of(s, chan_list):
        D = np.zeros((NM, NM))
        for (u, cw) in chan_list:
            a2 = float(np.exp((1.0-2.0*s)*u/2.0))
            b2 = 1.0/a2
            D += cw*(a2*partial_upto(ell-u) + b2*(full - partial_upto(-ell+u)))
        return (D+D.T)/2

    best = None
    for s in (0.25, 0.5, 0.75):
        D = D_of(s, channels)
        Rq = MB + (d_arch - C0)*G - D
        # P-2: factorization closure (squares algebra): A^q = R^q + SUM d^dag d
        # SUM d^dag d = D - SUM cw(S+S^dag); the cross sum is exactly
        # MP + (MA_q cross part) = MP + (MAq_matrix - (C0-d_arch)G):
        closure = Rq + D - (MP + (MAq_matrix(QSTAR) - (C0-d_arch)*G)) - Aq
        assert np.max(np.abs(closure)) < 1e-9*scale, np.max(np.abs(closure))
        evR, ecR = eigb(Rq)
        if best is None or evR[0] > best[0]:
            best = (float(evR[0]), s, Rq)
    botR, sbest, Rbest = best
    # zeta-baseline on the SAME class: R_z = B - MA - D(primes only)
    bestz = None
    for s in (0.25, 0.5, 0.75):
        Dz = D_of(s, [(float(np.log(n)), ln*(n**-0.5)) for (n, ln) in PP])
        Rz = MB - MA - Dz
        evz = eigb(Rz)[0]
        if bestz is None or evz[0] > bestz[0]:
            bestz = (float(evz[0]), s)
    botRz, szb = bestz
    # pole anatomy of the rung residual
    c0v = Lc @ fh0; c1v = Lc @ fh1
    Hr = Lc @ Rbest @ Lc.T; Hr = (Hr+Hr.T)/2
    Bc = null_space(np.vstack([c0v, c1v]))
    evPerp = np.linalg.eigh((Bc.T @ Hr @ Bc + (Bc.T @ Hr @ Bc).T)/2)[0]
    print("   SQUARES: %3d lattice + %d off-lattice channels; budget"
          " (d_arch - C0) = %+.4f" % (n_lat, n_off, d_arch - C0))
    print("   bottom(R^q) = %+.4e (s=%.2f)   vs zeta-baseline bottom(R) ="
          " %+.4e (s=%.2f)" % (botR, sbest, botRz, szb))
    print("   improvement factor %.2f ; off-pole bottom(R^q_perp) = %+.4e"
          % (botRz/botR if botR != 0 else float('inf'), evPerp[0]))
    REPORT[lam2] = dict(K=K, dim=NM, identity_dev=dev,
                        margins={str(k): v for k, v in margins.items()},
                        botA=float(evA[0]), botRq=botR, s_best=sbest,
                        botRz=botRz, n_lat=n_lat, n_off=n_off,
                        budget=float(d_arch - C0),
                        botRperp=float(evPerp[0]))

print("\n" + "="*74)
print("SUMMARY — the rung-certificate map at q* = 2^{1/50}:")
print("%7s %4s | %11s | %12s %12s | %8s | %s" %
      ("lam^2", "dim", "bot(A^q*)", "bot(R^q)", "bot(R_zeta)", "improve",
       "off-pole R^q"))
for l2, r in REPORT.items():
    impr = r["botRz"]/r["botRq"] if r["botRq"] != 0 else float('inf')
    print("%7.1f %4d | %+11.3e | %+12.4e %+12.4e | %8.2f | %+.3e" %
          (l2, r["dim"], r["margins"][str(QSTAR)], r["botRq"], r["botRz"],
           impr, r["botRperp"]))
json.dump({str(k): v for k, v in REPORT.items()},
          open(os.path.join(OUT, "075_rung_certificate.json"), "w"),
          indent=1, default=float)
print("\n[JSON -> _out/075_rung_certificate.json]")
print("""
READING RULE (registered): R^q >= 0 anywhere = the first working
certificate instance; R^q < 0 with |R^q| < |R_zeta| = the rung's budget
helps, measure the factor and its pole anatomy; no improvement = the
additive route dies at the rung too and 075b goes orbit-sum/compression.""")
