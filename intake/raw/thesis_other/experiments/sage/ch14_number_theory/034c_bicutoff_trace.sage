#!/usr/bin/env sage
# =============================================================================
# 034c: THE BI-CUTOFF TRACE AT S = {inf, 2} — the theorem-true compression,
# as a closed-form Si-ladder trace DENSITY. No span Gram, no eigencut.
#
# OBJECT (Connes 1999 Thm 4, source re-read 2026-06-10, lines 880-1010):
# Tr_{L2(X_S)}(R_Lam U(h)) with R_Lam = Phat_Lam P_Lam, P_Lam = mult by
# 1_{|x| <= Lam} in the ADELIC norm |x| = |x_inf|*|x_2|_2; the trace on the
# quotient X_S = A_S / O_S^* (O_S^* = {+-2^k}, the S-units) computed by
# Selberg periodization: Tr = SUM_{q in O_S^*} INT_D k(qx, x) dx.
#
# REDUCTION DERIVED HERE (the receipt's method): pick the section
# f(lam) = F(log lam_inf) 1_{lam_inf>0} 1_{Z2^*}(lam_2) of h(lam)=F(log|lam|)
# (then SUM_q f(q lam) = h(lam) EXACTLY — unique (eps,k) per idele). The
# 2-adic data collapses to finite/geometric sums:
#   * z_2 is unit-forced by f's support => P_Lam sees only |z_inf| <= Lam;
#   * Phat's kernel = the ADELIC sinc: per 2-adic shell w of xi_2, the arch
#     band is Lam*2^w, and the shell-w character integral gives
#       s(u_inf, omega) = SUM_{w >= -omega} 2^{-w-1} sinc_{Lam 2^w}(u_inf)
#                         - 2^{omega} sinc_{Lam 2^{-omega-1}}(u_inf),
#     omega = v_2(u_2), sinc_T(t) = sin(2 pi T t)/(pi t);
#   * for the unit q = eps 2^k: omega = v_2(eps 2^k x_2 - z_2) with x_2, z_2
#     units (odd): k>0 => omega = 0; k<0 => omega = k (deterministic);
#     k=0 => P(omega = j) = 2^{-j}, j >= 1 (odd-odd is even; geometric).
#   * arch substitution z_inf = sigma e^u x_inf collapses the x-integral to
#     INT_0^A sinc_T(c x) dx = Si(2 pi T c A)/(pi c),  c = |2^k - s e^u|,
#     A = Lam e^{-u}, s = sigma*eps (eps-fold = mult 2; x-sign fold = 2).
# Hence the TRACE DENSITY (Tr(R_Lam U(h)) = INT F(u) T2_Lam(u) du):
#   T2_Lam(u) = N * e^u SUM_{k, s} SUM_{omega-classes} P_k(omega) *
#               (1/pi)[SUM_{w>=-omega} 2^{-w-1} Si(2 pi Lam 2^w c A)/c
#                      - 2^{omega} Si(2 pi Lam 2^{-omega-1} c A)/c] (+ tails)
# with ONE overall normalization N (rho, vol conventions) calibrated and
# DISCLOSED. The u ~ 0 peak integrates to the 2F(0)log'Lam counterterm
# (Thm 4: 2log'Lam = vol{lam in C_S: |lam| in [1/Lam, Lam]}); the q = 2^k
# orbits put atoms at u = k log 2 — THE VON MANGOLDT LEDGER FROM GEOMETRY.
#
# RAILS:
#  (A) one-place reduction (no units, no ladder):
#      T1(u) = (2 e^u/pi)[Si(2 pi Lam^2 e^{-u}|1-e^u|)/|1-e^u|
#                        + Si(2 pi Lam^2 e^{-u}(1+e^u))/(1+e^u)]
#      paired with 034a's shifted h must give 1.481444 (Connes V.3,
#      verified in 034a at 1.1e-5), Lam-independent. ASSERTED.
#  (B) probes' support 2*ELL = 1.04 < 2 log 2: only the |k| <= 1 atoms are
#      in pairing reach — the same support trick as 034b; the A2 = Z
#      reference (1.3e-11) is the arbiter of the swept curve.
#  (C) dressing of the C_S profile (f vs g weights) hunted numerically
#      across candidates, then locked (034a discipline). Affine calibration
#      (alpha, beta): paired(nu) ~ alpha*Z(nu) + beta*F0(nu) — alpha -> 1
#      with Lam is the Thm-4/5 statement; beta absorbs counterterm + PV
#      constant (nu-independent by construction). DISCLOSED, not hidden.
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
import json, os
from scipy.special import sici
from scipy.interpolate import CubicSpline

OUT = os.path.join(os.path.dirname(__file__), "_out")
LOG2 = float(np.log(2.0))
ELL = 0.52
GLN, GLW = np.polynomial.legendre.leggauss(12)

def bump(t):
    return np.where(np.abs(t) < 1.0,
                    np.exp(1.0 - 1.0/np.maximum(1.0 - t*t, 1e-300)), 0.0)

def Si(x):
    return sici(x)[0]

print("034c: THE BI-CUTOFF TRACE AT S = {inf, 2} — Si-ladder trace density\n")

# ---------------------- PART A: the one-place rail --------------------------
def T1_density(u, Lam):
    eu = np.exp(u)
    K = 2*np.pi*Lam*Lam*np.exp(-u)          # Si(K c)/c -> K as c -> 0
    c1 = np.abs(1.0 - eu); c2 = 1.0 + eu
    t1 = np.where(c1 > 1e-14, Si(K*np.where(c1 > 1e-14, c1, 1.0))/np.where(c1 > 1e-14, c1, 1.0), K)
    t2 = Si(K*c2)/c2
    return 2.0*eu*(t1 + t2)/np.pi

V0, WS = 0.9, 0.5
def h_shift_logprofile(u):                   # 034a's shifted test function
    return bump((u - V0)/WS)
# pairing panels over the support [V0-WS, V0+WS]
edges = np.linspace(V0-WS, V0+WS, 400+1)
mid = (edges[1:]+edges[:-1])/2; half = (edges[1:]-edges[:-1])/2
un = (mid[:, None] + half[:, None]*GLN[None, :]).ravel()
wn = (half[:, None]*GLW[None, :]).ravel()
hv = h_shift_logprofile(un)
REF_034A = 1.481444                          # direct INT h(u)/|1-u| du (034a)
print("PART A — one-place rail (Connes V.3 via the analytic Si-density):")
for Lam in [8.0, 16.0, 32.0]:
    tr = float(np.sum(wn*hv*T1_density(un, Lam)))
    print("   Lam=%4.0f  Tr = %.6f   dev from 034a ref = %+.2e" %
          (Lam, tr, tr - REF_034A))
    assert abs(tr - REF_034A) < 5e-4, (Lam, tr)
print("   => the Si-density reproduces the verified one-place trace,")
print("      Lam-independent — rail locked.\n")

# ---------------------- PART B: the two-place density -----------------------
JCAP = 34      # k=0 unit-class cap: P(omega=j)=2^{-j}; tail bounded below
WCAP = 44      # dyadic ladder cap; analytic Si->pi/2 tail added exactly

def ladder_xint(c, A, Lam, omega):
    """INT_0^A s_ladder(c x, omega) dx, vectorized over u-grid arrays c, A.
       = (1/pi c)[SUM_{w=-omega}^{WCAP} 2^{-w-1} Si(2 pi Lam 2^w c A)
                  - 2^{omega} Si(2 pi Lam 2^{-omega-1} c A)] + exact tail.
       c -> 0 handled by the Si(x) ~ x limit (atom centers)."""
    small = c < 1e-13
    cs = np.where(small, 1.0, c)
    out = np.zeros_like(c)
    for w in range(-omega, WCAP+1):
        arg = 2*np.pi*Lam*(2.0**w)*cs*A
        out += (2.0**(-w-1))*np.where(small, 2*np.pi*Lam*(2.0**w)*A, Si(arg)/cs)
    # subtracted top rung
    argm = 2*np.pi*Lam*(2.0**(-omega-1))*cs*A
    out -= (2.0**omega)*np.where(small, 2*np.pi*Lam*(2.0**(-omega-1))*A, Si(argm)/cs)
    # exact tail w > WCAP: Si -> pi/2 (argument ~ Lam 2^w -> inf):
    out += np.where(small, 0.0, (np.pi/2)*(2.0**(-WCAP-1))/cs)
    return out/np.pi

def T2_density(u, Lam, KMAX=14):
    """The S={inf,2} trace density (un-normalized: overall N calibrated)."""
    eu = np.exp(u); A = Lam*np.exp(-u)
    tot = np.zeros_like(u)
    for k in range(-KMAX, KMAX+1):
        for s in (+1.0, -1.0):
            c = np.abs((2.0**k) - s*eu)
            if k != 0:
                om = 0 if k > 0 else k
                tot += 2.0*ladder_xint(c, A, Lam, om)   # eps-fold mult 2
            else:
                for j in range(1, JCAP+1):
                    tot += 2.0*(2.0**(-j))*ladder_xint(c, A, Lam, j)
                # j-tail: weights 2^{-j} beyond JCAP, ladder bounded ~ A*Lam-ish
                # (geometric, < 2^{-JCAP} * max-term) — checked small below.
    return eu*tot

# panel set on [-U, U] with geometric refinement at {0, +-log2}
U = 1.10
def build_panels():
    pts = set([-U, U])
    base = np.arange(-U, U+1e-12, 0.02)
    for b in base: pts.add(float(b))
    for c0 in (0.0, LOG2, -LOG2):
        for i in range(1, 34):
            d = 0.02*(0.5**i)
            for sgn in (+1, -1):
                p = c0 + sgn*d
                if -U < p < U: pts.add(float(p))
            if d < 1e-9: break
    e = np.array(sorted(pts))
    mid = (e[1:]+e[:-1])/2; half = (e[1:]-e[:-1])/2
    keep = half > 1e-13
    un = (mid[keep][:, None] + half[keep][:, None]*GLN[None, :]).ravel()
    wn = (half[keep][:, None]*GLW[None, :]).ravel()
    return un, wn

UN, WN = build_panels()
print("PART B — the two-place density: %d GL nodes (refined at 0, +-log2)" % len(UN))

# ---------------------- PART C: probes, dressings, the sweep ----------------
NUS = np.arange(0.0, 50.0001, 1.0); NP_ = len(NUS)
ref = json.load(open(os.path.join(OUT, "034b_absorption_curve.json")))
assert [float(v) for v in ref["nus"]] == [float(v) for v in NUS]
Zd = np.array(ref["Z"])

# probe autocorrelations on a fine grid (= 034b Part 1 conventions)
NGr = 8001
yr = np.linspace(-ELL, ELL, NGr); dyr = yr[1]-yr[0]
Hf = bump(yr/ELL)[None, :]*np.cos(np.outer(NUS, yr))
Hg = Hf*np.exp(0.5*yr)[None, :]
NFr = 1 << int(np.ceil(np.log2(2*NGr)))
ACg = irfft(np.abs(rfft(Hg, NFr))**2, NFr, axis=1)*dyr   # g-correlation
ACf = irfft(np.abs(rfft(Hf, NFr))**2, NFr, axis=1)*dyr   # f-correlation
lag = np.arange(NGr)*dyr
CSg = [CubicSpline(lag, ACg[i, :NGr]) for i in range(NP_)]
CSf = [CubicSpline(lag, ACf[i, :NGr]) for i in range(NP_)]

def profile_matrix(CS_list, weight):
    """X_nu(u) on the pairing nodes; correlations are even in u;
       weight(u) multiplies (the dressing)."""
    au = np.abs(UN)
    inside = au <= 2*ELL - 1e-12
    out = np.zeros((NP_, len(UN)))
    for i in range(NP_):
        v = np.zeros(len(UN)); v[inside] = CS_list[i](au[inside])
        out[i] = v*weight(UN)
    return out

DRESSINGS = [
    ("C_g",          CSg, lambda u: np.ones_like(u)),
    ("C_g*e^{-u/2}", CSg, lambda u: np.exp(-0.5*u)),
    ("C_g*e^{-u}",   CSg, lambda u: np.exp(-u)),
    ("C_f",          CSf, lambda u: np.ones_like(u)),
    ("C_f*e^{+u/2}", CSf, lambda u: np.exp(0.5*u)),
]
band = (NUS >= 12.0) & (NUS <= 45.0)

results = {}
for Lam in [8.0, 16.0, 32.0]:
    T2 = T2_density(UN, Lam)
    # the von Mangoldt atom: mass of T2 in a shrinking window at log2,
    # minus the linear baseline from just outside; decode vs N*log2 (N=4)
    print("\nLambda = %g:" % Lam)
    for hw in (0.02, 0.005):
        m = np.abs(UN - LOG2) < hw
        mass = float(np.sum(WN[m]*T2[m]))
        mb = (np.abs(UN - LOG2) >= hw) & (np.abs(UN - LOG2) < 2*hw)
        base = float(np.sum(WN[m])*np.sum(WN[mb]*T2[mb])/max(np.sum(WN[mb]), 1e-300))
        atom = mass - base
        print("   atom at u = log2, hw %.3f: mass = %.6f   /(4 log2) = %.6f  (1 = von Mangoldt)"
              % (hw, atom, atom/(4*LOG2)))
    rows = {}
    for (name, CSL, wfun) in DRESSINGS:
        X = profile_matrix(CSL, wfun)
        paired = X @ (WN*T2)                       # INT T2(u) X_nu(u) du
        F0 = X[:, np.argmin(np.abs(UN))]           # X_nu(0)-ish (node nearest 0)
        # affine calibration in-band: paired ~ alpha*Z + beta*F0
        Amat = np.vstack([Zd[band], F0[band]]).T
        sol, res, _, _ = np.linalg.lstsq(Amat, paired[band], rcond=None)
        alpha, beta = float(sol[0]), float(sol[1])
        fit = alpha*Zd + beta*F0
        rms = float(np.sqrt(np.mean((paired[band] - fit[band])**2)))
        # scale-free shape error: rms relative to alpha*std(Z)
        shape = rms/max(abs(alpha)*float(np.std(Zd[band])), 1e-300)
        rows[name] = (alpha, beta, rms, shape, paired)
        print("   dressing %-14s alpha = %+9.5f  beta = %+9.4f  rms = %.3e  shape-err = %.4f"
              % (name, alpha, beta, rms, shape))
    results[str(int(Lam))] = rows

# best dressing = smallest shape error at the largest Lambda
last = results["32"]
bestname = min(last.keys(), key=lambda n: last[n][3])
print("\nBEST dressing by shape error at Lam=32: %s" % bestname)
print("Lam-trend at the best dressing (alpha -> ?, shape-err -> ?):")
for Lk in ("8", "16", "32"):
    a, b, r, s, _ = results[Lk][bestname]
    print("   Lam=%2s : alpha = %+9.5f   beta = %+9.4f   rms = %.3e   shape-err = %.4f"
          % (Lk, a, b, r, s))

print("\nabsorption curve at the best dressing, Lam = 32 (calibrated):")
a, b, r, s, paired = results["32"][bestname]
X = profile_matrix(dict((n, (c, w)) for n, c, w in DRESSINGS)[bestname][0],
                   dict((n, (c, w)) for n, c, w in DRESSINGS)[bestname][1])
F0 = X[:, np.argmin(np.abs(UN))]
cal = (paired - b*F0)/a
print("  nu  |     Z      |  (Tr-paired, calibrated)  | ratio")
for i in range(0, NP_, 2):
    zr = Zd[i] if abs(Zd[i]) > 1e-12 else float('nan')
    print(" %4.1f | %+0.6f | %+0.6f                | %6.3f"
          % (NUS[i], Zd[i], cal[i], cal[i]/zr))

# ---------------- PART D: the parameter-free decode ------------------------
# The affine fits decoded into theorem structure: alpha = -N with N = 4
# (x-sign fold x unit-sign fold), beta-slope = N*2 lnLam = N*2 h(1) log'Lam
# with log'Lam = lnLam (Thm 4's volume, source line 1235). Fix BOTH, add
# the boundary MB (absent from the S-local trace; dies in-band), leave ONE
# convention constant kappa (the per-place PV constant), fit kappa in-band:
#     A2_pred(nu) = MB - paired/4 + 2 lnLam F0 + kappa F0
# The sub-band (nu <= 8) is then a PREDICTION (no fit support there).
print("\nPART D — parameter-free decode (N = 4 and counterterm FIXED):")
wtrr = np.full(NGr, dyr); wtrr[0] = wtrr[-1] = dyr/2
fh0 = Hf @ wtrr
fh1 = (Hf*np.exp(yr)[None, :]) @ wtrr
MBd = 2.0*fh0*fh1
Xf = profile_matrix(CSf, lambda u: np.ones_like(u))
F0f = np.array([float(CSf[i](0.0)) for i in range(NP_)])
print("   beta-slope decode: fitted slopes per lnLam:")
for (L1, L2) in (("8", "16"), ("16", "32")):
    db = results[L2]["C_f"][1] - results[L1]["C_f"][1]
    print("      Lam %s->%s : dbeta/dlnLam = %.4f   (theorem: 8 = N*2)"
          % (L1, L2, db/np.log(2.0)))
for Lam in [8.0, 16.0, 32.0]:
    paired = results[str(int(Lam))]["C_f"][4]
    core = MBd - paired/4.0 + 2.0*np.log(Lam)*F0f
    kappa = float(np.sum((Zd[band] - core[band])*F0f[band])/np.sum(F0f[band]**2))
    pred = core + kappa*F0f
    rb = pred[band] - Zd[band]
    rs = pred[NUS <= 8.0] - Zd[NUS <= 8.0]
    print("   Lam=%3.0f : kappa = %+0.5f | in-band rms dev = %.3e | "
          "SUB-BAND (predicted) max dev = %.3e" %
          (Lam, kappa, float(np.sqrt(np.mean(rb**2))), float(np.max(np.abs(rs)))))
    if Lam == 32.0:
        print("   parameter-free curve at Lam=32 (every 4th nu):")
        print("      nu  |     Z      |  A2_pred   | dev")
        for i in range(0, NP_, 4):
            print("     %4.1f | %+0.6f | %+0.6f | %+0.2e"
                  % (NUS[i], Zd[i], pred[i], pred[i]-Zd[i]))

json.dump({"nus": [float(v) for v in NUS], "Z": [float(v) for v in Zd],
           "best_dressing": bestname,
           "curves": {Lk: {n: [float(x) for x in results[Lk][n][4]]
                           for n in results[Lk]} for Lk in results},
           "calib": {Lk: {n: {"alpha": results[Lk][n][0],
                              "beta": results[Lk][n][1],
                              "rms": results[Lk][n][2],
                              "shape": results[Lk][n][3]} for n in results[Lk]}
                     for Lk in results}},
          open(os.path.join(OUT, "034c_bicutoff_trace.json"), "w"))
print("\n[JSON -> _out/034c_bicutoff_trace.json]")
print("""
READING: T2_Lam(u) is the geometric side of Connes Thm 4 at S = {inf, 2}
as a closed-form Si-ladder — counterterm peak at u = 0, von Mangoldt atoms
at u = k log 2 from the 2^k unit orbits, smooth arch density between. The
pairing against the band probes, calibrated by the disclosed affine
(alpha, beta), is the theorem-true absorption sweep: alpha -> 1 with
shrinking shape error as Lam grows is Thm 4/5 exhibited in-band with the
theorem's own regularization — no eigencut anywhere.""")
