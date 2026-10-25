#!/usr/bin/env sage
# =============================================================================
# 050: THE FRAMEWORK PAYS THE DILUTION — per-prime budget vs the YM gap ladder.
#
# THE CLAIM UNDER TEST (task #13; the light-triptych sharpening): the photon
# line's balance under the S-tower dilution (N_S Mertens-divergent, receipt
# 034f) is paid CHANNEL-BY-CHANNEL by the Yang-Mills gaps — matter's
# inequality-protected margins hold the symmetry-protected photon line.
# Exact-coefficient prediction on record BEFORE this run (README, triptych
# block): per-channel budget ordered as (sqrt(q)-1)^2 = 0.172 / 0.536 / 1.528
# at q = 2 / 3 / 5.
#
# THE DISCRIMINATING GEOMETRY. Two candidate ladders point OPPOSITE ways:
#   YM gap floor  (sqrt q - 1)^2          : 0.172 : 0.536 : 1.528  (RISES in q)
#   at-167 gaps   (q+1) - max cusp eig    : ch9 gives 0.361/0.635/1.793 (RISES)
#   bare Weil     2 log q * q^{-1/2} * C(log q): FALLS in q (correlation decays
#                 with lag) — what a generic window puts there with no
#                 framework content.
#   Euler volume  (1-1/q)^{-1}            : 2 : 1.5 : 1.25 (FALLS) — the
#                 dilution normalization direction (034f).
# A measured per-prime ordering can match at most one family.
#
# DESIGN (everything on the 032/033-validated machinery — zero-side Gram
# identity-checked per window; no float-engine W_arch):
#  Part 0  Brandt exact layer at 167: B_q (q=2,3,5,7) pure-Sage BrandtModule;
#          photon row sums q+1 EXACT; Deligne band; per-channel gaps; BOTH
#          ladders; Satake angles + power-sum rail (matrix recursion vs
#          Chebyshev, 1e-9).
#  Part A  The windowed audit A = B - T_P - A_inf on the 25-mode class at
#          lam^2 in {2.5, 4.5, 6.5, 6.9} — prime sets {2} / {2,3,4} /
#          {2,3,4,5} / {2,3,4,5} by the support trick. Identity A == Z
#          (zero-side Gram) at every window. At 6.5/6.9 this is the
#          THREE-PRIME support trick — one prime deeper than 034d's rail.
#  Part B  THE PAYMENTS: the canonical soft direction (pole-plane Schur soft
#          vector lifted to the class, 036/042e convention) x; per-prime
#          payment P_q = <x| T_P^{(q)} |x>, plus boundary/arch/zero-side
#          shares (028d budget at these windows). Null control: the same
#          payments on the bare bump mode. Ratio tables vs the four ladders.
#  Part C  LEAVE-ONE-OUT: bottom(A + T_P^{(q)}) per q (the audit with prime
#          q's restoring term removed) + the no-prime control (042g's object
#          for zeta) — who holds the line, measured at the bottom.
#  Part D  The verdict synthesis: which ladder (if any) is channel-uniform.
#
# TIER: computation-grade measurements on identity-checked matrices; the
# budget claim is the hypothesis being tested, not assumed. A kill is a
# finding (042e/f/g pattern).
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
import json, os
from scipy.interpolate import CubicSpline
from scipy.linalg import null_space

OUT = os.path.join(os.path.dirname(__file__), "_out")
EULER_GAMMA = float(euler_gamma)
ZS_ALL = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))
GLN, GLW = np.polynomial.legendre.leggauss(12)

KTRIG = 12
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
    out = []
    for p in prime_range(2, int(X)+1):
        n = p
        while n <= X:
            out.append((int(n), int(p), float(np.log(p)))); n *= p
    return sorted(out)

def V_modes_at(gam, ell, M_eval):
    om = gam + KTRIG*np.pi/ell + 2.0
    NP = max(8, int(np.ceil(2*ell*om/np.pi)))
    edges = np.linspace(-ell, ell, NP+1)
    mid = (edges[1:]+edges[:-1])/2; half = (edges[1:]-edges[:-1])/2
    yn = (mid[:,None] + half[:,None]*GLN[None,:]).ravel()
    wn = (half[:,None]*GLW[None,:]).ravel()
    M = M_eval(yn)
    base = wn*np.exp(0.5*yn)
    return (M @ (base*np.cos(gam*yn))) + 1j*(M @ (base*np.sin(gam*yn)))

print("="*74)
print("050: THE FRAMEWORK PAYS THE DILUTION — per-prime budget vs YM gaps")
print("="*74)

# =====================================================================
# PART 0 — the Brandt exact layer at 167
# =====================================================================
print("\nPART 0 — Brandt channels at level 167 (pure Sage, receipt-001 conv):")
B167 = BrandtModule(167)
QLIST = [int(2), int(3), int(5), int(7), int(11), int(13), int(17), int(19), int(23)]
gap_floor = {}; gap_167 = {}; euler_vol = {}; satake = {}
for q in QLIST:
    Tq = B167.hecke_matrix(q)
    M = np.array([[float(Tq[i, j]) for j in range(15)] for i in range(15)])
    rs = M.sum(axis=1); cs = M.sum(axis=0)
    # photon = constant vector: row or column sums = q+1 exactly (Goldstone)
    row_ok = np.allclose(rs, q+1); col_ok = np.allclose(cs, q+1)
    assert row_ok or col_ok, (q, rs, cs)
    ev = np.linalg.eigvals(M)
    assert np.max(np.abs(ev.imag)) < 1e-9
    ev = np.sort(ev.real)
    iph = int(np.argmin(np.abs(ev - (q+1))))
    assert abs(ev[iph] - (q+1)) < 1e-9          # Perron photon eigenvalue
    cusp = np.delete(ev, iph)
    assert np.max(np.abs(cusp)) <= 2*np.sqrt(q) + 1e-9   # Deligne band
    gap_floor[q] = float((np.sqrt(q)-1.0)**2)
    gap_167[q] = float((q+1) - np.max(cusp))
    euler_vol[q] = float(1.0/(1.0-1.0/q))
    satake[q] = cusp/ (2*np.sqrt(q))            # cos(theta_i), 14 values
    if q <= 7:
        print("  q=%d: photon=%d EXACT  max|cusp|=%.4f (2sqrt q=%.4f)  "
              "gap_167=%.4f  floor=(sqrt q-1)^2=%.4f" %
              (q, q+1, float(np.max(np.abs(cusp))), 2*np.sqrt(q),
               gap_167[q], gap_floor[q]))
print("  ch9 SS9.3.7 quoted gaps {0.361, 0.635, 1.793, 3.194}:",
      " ".join("%.3f" % gap_167[q] for q in QLIST[:4]))

# Satake power-sum rail: matrix recursion S_m = (B/sqrt q)S_{m-1} - S_{m-2}
# vs eigenvalue Chebyshev p_m = p_1 p_{m-1} - p_{m-2}  (all 15 channels)
for q in [2, 3, 5]:
    Tq = B167.hecke_matrix(q)
    M = np.array([[float(Tq[i, j]) for j in range(15)] for i in range(15)])
    ev = np.sort(np.linalg.eigvals(M).real)
    S0 = 2*np.eye(15); S1 = M/np.sqrt(q)
    p0 = 2*np.ones(15); p1 = ev/np.sqrt(q)
    Sm_prev, Sm = S0, S1; pm_prev, pm = p0, p1
    for m in range(2, 4):
        Sm_prev, Sm = Sm, (M/np.sqrt(q)) @ Sm - Sm_prev
        pm_prev, pm = pm, p1*pm - pm_prev
        assert abs(np.trace(Sm) - pm.sum()) < 1e-7, (q, m)
print("  Satake power-sum rail (matrix recursion == Chebyshev, m<=3): OK")

# =====================================================================
# windowed audit machinery (033 conventions, verbatim code path)
# =====================================================================
# 2.5/4.5/6.5/6.9 = the support-trick tower ({2}/{2,3}/{2,3,5} exactly);
# 12 and 25 = the MATURE windows (lags log 5, log 7 well inside the support
# — the leave-one-out ladder where every prime's protection has ramped in;
# the identity rail holds regardless of channel count).
LAM2_LIST = [2.5, 4.5, 6.5, 6.9, 12.0, 25.0]
RESULTS = {}

for lam2 in LAM2_LIST:
    ell = float(np.log(np.sqrt(float(lam2))))
    NG = 24001
    y = np.linspace(-ell, ell, NG); dy = y[1]-y[0]
    Mf = modes_on(y, ell)
    Mg = Mf*np.exp(0.5*y)[None,:]
    wtr = np.full(NG, dy); wtr[0] = wtr[-1] = dy/2
    G = (Mg*wtr) @ Mg.T; G = (G+G.T)/2
    NF = int(2**np.ceil(np.log2(2*NG)))
    FT = rfft(Mg, NF)
    CORR = np.empty((NM, NM, NG))
    for i in range(NM):
        cci = irfft(np.conj(FT[i])[None,:]*FT, NF, axis=1)*dy
        CORR[i] = cci[:, :NG]
    upos = np.arange(NG)*dy
    splines = [[CubicSpline(upos, CORR[i,j]) for j in range(NM)] for i in range(NM)]

    fh0 = (Mg*wtr) @ np.exp(-0.5*y)
    fh1 = (Mg*wtr) @ np.exp(+0.5*y)
    MB = np.outer(fh0, fh1) + np.outer(fh1, fh0)

    PP = prime_powers_upto(lam2*(1-1e-12))
    MPq = {}           # per-PRIME term matrices (powers folded into their prime)
    LAGS = []
    for (n, p, lam_n) in PP:
        u = np.log(n)
        if u >= 2*ell - 1e-14: continue
        Cu = np.array([[splines[i][j](u) for j in range(NM)] for i in range(NM)])
        MPq.setdefault(p, np.zeros((NM, NM)))
        MPq[p] += lam_n*(n**-0.5)*(Cu + Cu.T)
        LAGS.append((n, p, lam_n))
    MP = sum(MPq.values()) if MPq else np.zeros((NM, NM))
    qset = sorted(MPq.keys())

    MA = (np.log(4*np.pi)+EULER_GAMMA)*G - 2*np.arctanh(np.exp(-2*ell))*G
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

    # ---------------- PART A: the identity rail --------------------------
    M_eval = lambda yy: modes_on(yy, ell)
    A_gram = np.zeros((NM, NM)); quiet = 0; used = 0
    scaleA = max(1.0, np.max(np.abs(A_arith)))
    for k in range(len(ZS_ALL)):
        Vk = V_modes_at(ZS_ALL[k], ell, M_eval)
        T = 2.0*np.real(np.outer(np.conj(Vk), Vk))
        A_gram += T; used = k+1
        quiet = quiet+1 if np.max(np.abs(T)) < 1e-13*scaleA else 0
        if quiet >= 8: break
    dev = np.max(np.abs(A_arith - A_gram))
    print("\n" + "-"*74)
    print("lam^2 = %.1f  (2L = %.3f)   prime channels in reach: %s" %
          (lam2, 2*ell, "{" + ",".join(str(n) for (n,_,_) in LAGS) + "}"))
    print("PART A   IDENTITY: max|A_arith - A_gram| = %.2e  (%d zeros)  %s" %
          (dev, used, "<- THREE-prime support trick" if 5 in qset else ""))
    assert dev < 3e-6*scaleA, dev

    # ---------------- PART B: the payments -------------------------------
    Lc = np.linalg.inv(np.linalg.cholesky(G))
    def eigb(M):
        H = Lc @ M @ Lc.T
        return np.linalg.eigh((H+H.T)/2)
    H_A = Lc @ A_arith @ Lc.T; H_A = (H_A+H_A.T)/2
    evA, _ = np.linalg.eigh(H_A)
    botA = float(evA[0])

    # canonical soft direction: pole-plane Schur soft vector, lifted
    c0 = Lc @ fh0; c1 = Lc @ fh1
    Qp, _ = np.linalg.qr(np.vstack([c0, c1]).T)      # NM x 2
    Bc = null_space(np.vstack([c0, c1]))             # NM x (NM-2)
    App = Qp.T @ H_A @ Qp
    Apc = Qp.T @ H_A @ Bc
    Acc = Bc.T @ H_A @ Bc; Acc = (Acc+Acc.T)/2
    sol = np.linalg.lstsq(Acc, Apc.T, rcond=None)[0]  # (NM-2) x 2
    S2 = App - Apc @ sol; S2 = (S2+S2.T)/2
    evS, ecS = np.linalg.eigh(S2)
    w = ecS[:, 0]
    x_red = Qp @ w - Bc @ (sol @ w)
    x_red /= np.linalg.norm(x_red)

    def pay(xr, Mterm):
        H = Lc @ Mterm @ Lc.T
        return float(xr @ ((H+H.T)/2) @ xr)

    # null control: the bare bump (raw mode 0), G-normalized, in reduced coords
    a_bump = np.zeros(NM); a_bump[0] = 1.0/np.sqrt(G[0, 0])
    x_bump = np.linalg.cholesky(G).T @ a_bump        # reduced coords, unit norm
    x_bump /= np.linalg.norm(x_bump)

    rows = {}
    for (lbl, xr) in [("soft", x_red), ("bump", x_bump)]:
        Pb = pay(xr, MB); Pa = pay(xr, MA); Pz = pay(xr, A_arith)
        Pq = {q: pay(xr, MPq[q]) for q in qset}
        rows[lbl] = {"B": Pb, "arch": Pa, "Z": Pz, "P": Pq}
        tot = sum(Pq.values())
        print("PART B   [%s] boundary = %+.5f  arch = %+.5f  zeroside = %+.4e" %
              (lbl, Pb, Pa, Pz))
        for q in qset:
            print("           P_%d = %+.6f   (share of prime total: %.3f)" %
                  (q, Pq[q], Pq[q]/tot if abs(tot) > 1e-300 else float('nan')))
        if Pb > 1e-6:
            print("           028d shares of boundary: primes %.3f  arch %.3f" %
                  (tot/Pb, Pa/Pb))
    # per-(q,m) breakdown on the soft mode
    a_soft = Lc.T @ x_red
    brk = {}
    for (n, p, lam_n) in LAGS:
        u = np.log(n)
        Cu = np.array([[splines[i][j](u) for j in range(NM)] for i in range(NM)])
        brk[n] = float(lam_n*(n**-0.5)*(a_soft @ (Cu+Cu.T) @ a_soft))
    print("           per-lag payments (soft): " +
          "  ".join("n=%d: %+.5f" % (n, brk[n]) for n in sorted(brk)))

    # ---------------- PART C: leave-one-out ------------------------------
    loo = {}
    for q in qset:
        evq, _ = eigb(A_arith + MPq[q])
        loo[q] = float(evq[0])
    ev_nop, _ = eigb(MB - MA)
    print("PART C   bottom(A) = %+.4e ;  drop-q bottoms:  %s ;  no-prime: %+.4e"
          % (botA, "  ".join("q=%d: %+.4e" % (q, loo[q]) for q in qset),
             float(ev_nop[0])))
    dq = {q: botA - loo[q] for q in qset}   # negative = dropping q LOWERS bottom
    print("         d_q = bottom(A) - bottom(A+P_q)  (q's protection): " +
          "  ".join("q=%d: %+.4e" % (q, dq[q]) for q in qset))

    RESULTS[str(lam2)] = {"dev": float(dev), "botA": botA, "pay": rows,
                          "brk": brk, "loo": loo, "dq": dq,
                          "noprime": float(ev_nop[0]),
                          "S2_eigs": [float(v) for v in evS]}

# =====================================================================
# PART D — the verdict: ratio tables at the three-prime windows
# =====================================================================
print("\n" + "="*74)
print("PART D — THE LADDER TEST (ratios normalized at q=2)")
LADDERS = [("YM floor (sqrt q-1)^2", gap_floor),
           ("at-167 gap (q+1)-max", gap_167),
           ("Euler vol (1-1/q)^-1", euler_vol)]
for (name, lad) in LADDERS:
    print("  %-24s : " % name +
          "  ".join("q=%d: %.3f" % (q, lad[q]/lad[2]) for q in [2, 3, 5]))
for lam2 in [6.5, 6.9, 12.0, 25.0]:
    r = RESULTS[str(lam2)]
    qs = sorted(r["dq"].keys())
    for lbl in ["soft", "bump"]:
        P = r["pay"][lbl]["P"]
        if 5 not in P: continue
        print("  lam^2=%4.1f measured P_q [%s]: " % (lam2, lbl) +
              "  ".join("q=%d: %.3f" % (q, P[q]/P[2]) for q in qs))
    D = r["dq"]
    if 5 in D and abs(D[2]) > 1e-300:
        print("  lam^2=%4.1f measured d_q [loo] : " % lam2 +
              "  ".join("q=%d: %.3f" % (q, D[q]/D[2]) for q in qs))
        # channel-uniformity columns: budget-per-gap (constant <=> uniform)
        print("           d_q/(sqrt q-1)^2 : " +
              "  ".join("q=%d: %.3f" % (q, D[q]/gap_floor[q]) for q in qs))
        print("           d_q/gap_167(q)   : " +
              "  ".join("q=%d: %.3f" % (q, D[q]/gap_167[q]) for q in qs))

def _keyfix(d):
    return {str(k): (_keyfix(v) if isinstance(v, dict) else v)
            for k, v in d.items()}
json.dump(_keyfix({"gap_floor": gap_floor, "gap_167": gap_167,
                   "euler_vol": euler_vol, "windows": RESULTS}),
          open(os.path.join(OUT, "050_ym_budget_vs_dilution.json"), "w"),
          default=float, indent=1)
print("\n[JSON -> _out/050_ym_budget_vs_dilution.json]")
print("""
READING RULE (registered): the budget claim survives iff the measured
per-prime quantities (P_q on the soft mode, or d_q at the bottom) are
channel-uniform against ONE of the gap ladders — i.e. RISE with q at the
gap ratios — and the bump control does NOT (else it's generic window
geometry, not framework structure). If the measured ratios FALL with q
(tracking the bare Weil weights / Euler volumes), the per-channel-gap
budget mechanism is killed at these windows and the dilution is paid by
the prime tower's aggregate, not channel-by-channel.""")
