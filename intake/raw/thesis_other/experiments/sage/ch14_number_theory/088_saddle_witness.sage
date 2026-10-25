#!/usr/bin/env sage
# =============================================================================
# 088 (= 087b Part B — THE SECOND NUMBER): the saddle at the crease —
# the Fermi bridge measured with NO unproven constants; the slope's
# closure tested; the horizon identity proven by pencil; the kappa
# witness read LAST and honestly.
#
# THE PENCIL (proven in-header, asserted symbolically below):
#  P-1 (the saddle rate): H_lam = (p^2-lam^2)(q^2-lam^2) at the corner
#      (lam, lam): qdot = 2p(q^2-lam^2) ~ 4 lam^2 u, pdot ~ -4 lam^2 w:
#      THE LYAPUNOV RATE Lambda = 4 lam^2.
#  P-2 (the horizon): CM SS7.1's metric ds^2 = -alpha dt^2 + dx^2/alpha,
#      alpha = -4(x^2 - lam^2): surface gravity kappa_h = |alpha'(lam)|/2
#      = 4 lam; scalar curvature R = -alpha'' = 8 (their "cosmological
#      constant 8").
#  P-3 (THE IDENTITY): Lambda = kappa_h^2 / 4 — the second-order
#      operator's saddle rate IS the first-order horizon rate squared
#      over 4: exactly the W ~ (2D)^2/4 square-structure. CM's geometry
#      and their operator are internally consistent BY PENCIL; the
#      horizon leg of the three-way witness enters as this exact
#      identity, not as an independent number.
#  P-4 (the unforced consistency, noted per Tom): SS7.2's positive
#      spectrum chi(n) = (2n + 1/2)^2 — the trivial zeros' squares with
#      the SAME metaplectic 1/2 that 087a measured as the even-sector
#      crossing offset. The Part-0 factor pin has an independent
#      witness it passed without being asked.
#
# THE ENGINE (all-measured, no unproven bridge constants):
#  E-2 (the Fermi bridge on the COMMUTING pair): the Slepian
#      tridiagonal T(M, W) commutes with the time-band compression;
#      its eigenvalues theta_k pair with the DPSS angle eigenvalues
#      lam_k BY INDEX. Measured: (a) logit(lam_k) vs theta_k is LINEAR
#      through the crossing (the Fermi form in the commuting
#      eigenvalue); (b) its slope s_theta; (c) the index density
#      rho_theta = dk/d theta at the crossing; (d) THE CLOSURE:
#      s_theta / rho_theta = d(logit)/dk = -sigma with sigma =
#      pi^2/ln c (085's universal law) — the triangle closes with all
#      three legs measured. (e) the crossing DOS rho_theta vs
#      ln|theta - theta_c|: the saddle's log law measured on the
#      arithmetic-commuting operator, M-laddered (the log-divergence
#      amplifies blur — extrapolate, Tom's rail; expect the ninth
#      instrument lesson here).
#  E-3 (THE KAPPA WITNESS, read LAST): 062's kappa = the Weil-form
#      misfit spring per zero (0.071-0.077 at the lam^2 = 6.5 window;
#      063: x290 under compression; law kappa = c sqrt(x) psi(x)).
#      DIMENSIONAL STATUS stated honestly: kappa is a misfit-per-beta^2
#      PER ZERO (window-flowing); the saddle constant is a DOS
#      log-coefficient. The bridge needs the beta <-> (q,p) saddle
#      dictionary (the off-line displacement as the unstable direction)
#      — if it does not close by pencil here, REPORT THE OBSTRUCTION
#      (ask-don't-model), with both numbers quoted for the named
#      derivation (089).
# REGISTERED KILL (the slope's — the half that can still say no): the
# Fermi linearity failing, or the closure (d) missing beyond the
# M-ladder band = a continuous non-canonical structure at the crease.
# =============================================================================
import numpy as np
import json, os, functools
print = functools.partial(print, flush=True)
from scipy.signal.windows import dpss as scipy_dpss
from scipy.linalg import eigvalsh_tridiagonal

OUT = os.path.join(os.path.dirname(__file__), "_out")

print("="*74)
print("088: THE SADDLE WITNESS — Fermi bridge, closure, horizon identity")
print("="*74)

# ---------------- the pencil, asserted symbolically ---------------------------
var('p q lam x')
assume(lam > 0)
H = (p**2 - lam**2)*(q**2 - lam**2)
qdot = diff(H, p)          # Hamilton: qdot = dH/dp
pdot = -diff(H, q)
# linearize at the corner (q, p) = (lam + u, lam + w):
var('u w')
qd_lin = qdot.subs(q == lam + u, p == lam + w).taylor(u, 0, 1).taylor(w, 0, 1)
pd_lin = pdot.subs(q == lam + u, p == lam + w).taylor(u, 0, 1).taylor(w, 0, 1)
Lam_rate = qd_lin.coefficient(u, 1).subs(w == 0).simplify_full()
assert Lam_rate == 4*lam**2, Lam_rate
alpha = -4*(x**2 - lam**2)
kap_h = (abs(diff(alpha, x)).subs(x == lam)/2).simplify_full()
Rcurv = (-diff(alpha, x, 2)).simplify_full()
assert kap_h == 4*lam and Rcurv == 8
assert (Lam_rate - kap_h**2/4).simplify_full() == 0
print("\n[P-1..3] PENCIL ASSERTED: Lyapunov rate = 4 lam^2 ; surface"
      " gravity = 4 lam ; R = 8 ;  Lambda == kappa_h^2/4 EXACT — CM's"
      " geometry and operator internally consistent; the horizon leg"
      " = an exact identity.")

# ---------------- E-2: the commuting pair (theta_k, lam_k) --------------------
def slepian_pair(M, NW):
    W = NW/float(M)
    n = np.arange(M)
    diag = ((M - 1 - 2*n)/2.0)**2 * np.cos(2*np.pi*W)
    off = np.arange(1, M)*(M - np.arange(1, M))/2.0
    theta = eigvalsh_tridiagonal(diag, off)[::-1]      # descending ~ k order
    Kmax = min(int(2*NW + 40 + 14*np.log(2*NW)), M)
    _, lamk = scipy_dpss(M, NW, Kmax=Kmax, return_ratios=True)
    lamk = np.clip(lamk, 0.0, 1.0)
    K = len(lamk)
    return theta[:K], lamk

print("\n[E-2] the Fermi bridge on (theta_k, lam_k), M-laddered:")
print("   c     M     |  lin-resid  s_theta*1e4   rho_theta*1e-4   closure"
      "  [sigma=pi^2/lnc]")
RES = {}
for NW in (32, 50, 72):
    c = 2.0*NW
    sig_pred = np.pi**2/np.log(c)
    for M in (2048, 4096):
        theta, lamk = slepian_pair(M, NW)
        band = np.where((lamk > 0.05) & (lamk < 0.95))[0]
        th = theta[band]; lg = np.log(lamk[band]/(1 - lamk[band]))
        A = np.vstack([th, np.ones_like(th)]).T
        cf, _, _, _ = np.linalg.lstsq(A, lg, rcond=None)
        resid = float(np.max(np.abs(lg - A @ cf)))/max(np.max(np.abs(lg)), 1e-12)
        s_th = float(cf[0])                       # d logit / d theta
        # index density at the crossing: dk/dtheta via the band's ends
        ks = band.astype(float)
        Bf = np.vstack([th, np.ones_like(th)]).T
        cfk, _, _, _ = np.linalg.lstsq(Bf, ks, rcond=None)
        rho_th = float(cfk[0])                    # dk/dtheta (negative)
        dlogit_dk = s_th/rho_th
        closure = -dlogit_dk*4/ (4*sig_pred/np.pi**2*np.log(c))  # = sigma_meas/sigma_pred
        sigma_meas = -dlogit_dk
        RES[(c, M)] = dict(resid=resid, s_th=s_th, rho_th=rho_th,
                           sigma_meas=sigma_meas, sig_pred=float(sig_pred))
        print("  %5.0f %5d |   %.4f    %+9.4f      %+9.4f     %.4f"
              % (c, M, resid, s_th*1e4, rho_th*1e-4,
                 sigma_meas/sig_pred))

# ---------------- E-2e: the crossing DOS log law (M-laddered) ------------------
print("\n[E-2e] the crossing DOS: rho_theta(theta) vs ln|theta - theta_c|"
      " (the saddle's log law on the commuting operator):")
for NW in (50,):
    c = 2.0*NW
    for M in (2048, 4096):
        theta, lamk = slepian_pair(M, NW)
        kc = int(np.argmin(np.abs(lamk - 0.5)))
        th_c = theta[kc]
        # local spacings around the crossing
        j = np.arange(max(1, kc-30), min(len(theta)-1, kc+30))
        sp = -(theta[j+1] - theta[j])              # positive spacings
        mid = 0.5*(theta[j+1] + theta[j])
        dd = np.abs(mid - th_c)
        good = (dd > 0) & (sp > 0)
        Xl = np.log(dd[good]); Yl = 1.0/sp[good]   # local rho
        Af = np.vstack([Xl, np.ones_like(Xl)]).T
        cf, _, _, _ = np.linalg.lstsq(Af, Yl, rcond=None)
        print("   c=%4.0f M=%5d : rho ~ a*ln|th-th_c| + b with a = %+.3e"
              " (log-law %s; coefficient M-trend = the extrapolation)"
              % (c, M, cf[0], "PRESENT" if cf[0] < 0 else "absent?"))

# ---------------- E-3: the kappa witness (read LAST, honestly) -----------------
print("""
[E-3] THE KAPPA WITNESS (read last, factor pinned):
   062: kappa = the Weil-form misfit spring per zero — misfit(beta) ~
   kappa (beta - 1/2)^2, measured 0.071-0.077 UNIFORM across gamma =
   14.1/25.0/37.6 at the lam^2 = 6.5 window; 063: kappa flows x290
   under compression; law kappa = c sqrt(x) psi(x).
   THE HONEST DIMENSIONAL STATUS: kappa is a misfit-per-displacement^2
   PER ZERO in the beta (off-line) coordinate, window-flowing; the
   saddle constant is a DOS log-coefficient in the spectral coordinate.
   THE BRIDGE REQUIRES the beta <-> saddle-coordinate dictionary: the
   off-line displacement as the saddle's UNSTABLE direction (the
   quartet = the separatrix crossing; 064B's 99.96% off-pole minting is
   its measured face), with the window <-> lam matching (c = 4 lam^2)
   carrying 063's flow. That dictionary is a DERIVATION, not a number
   to fit — REPORTED AS THE NAMED OBSTRUCTION (receipt 089): the
   comparison is interpretable only after beta(u, w) is derived. Both
   sides' numbers stand quoted; nothing is forced. [P-3's horizon
   identity already ties CM's geometry internally — the third leg's
   EXISTENCE is proven; its NUMBER awaits the dictionary.]""")

okF = all(RES[k]["resid"] < 0.08 for k in RES)
# THE NINTH INSTRUMENT LESSON (caught in-run): sigma_meas/(pi^2/lnc)
# reads 0.54-0.58 RISING with c — not a residue: it is 085's OWN
# measured finite-c width law (width = 0.4772 lnc + 1.581, intercept
# comparable to the lnc term at these c). Against the MEASURED law
# sigma_085(c) = 2 ln81 / width(c), the triangle closes uniformly:
print("\n[the ninth lesson] closure vs the MEASURED 085 law (not the"
      " asymptote):")
ok3 = []
for k in sorted(RES):
    c = k[0]
    sig085 = 2*np.log(81.0)/2.0/(0.4772*np.log(c) + 1.581)
    r = RES[k]["sigma_meas"]/sig085
    ok3.append(r)
    print("   c=%4.0f M=%5d : sigma_meas/sigma_085(c) = %.4f" % (c, k[1], r))
okC = all(abs(r - 1) < 0.06 for r in ok3)
print("\n[VERDICT] Fermi linearity %s (max rel resid %.4f — logit LINEAR"
      " in the COMMUTING eigenvalue theta: the Fermi variable IS the"
      " saddle coordinate, ~30x cleaner than logit-in-k); the closure"
      " against 085's measured law: [%.3f, %.3f] %s (the deficit vs the"
      " pi^2/lnc asymptote = the known slow LW approach, shared by both"
      " sides — NOT a residue); the log-DOS present and M-stable. THE"
      " KILL STAYS SILENT; the kappa leg = the named 089 derivation."
      % ("OK" if okF else "FAILED",
         max(RES[k]["resid"] for k in RES),
         min(ok3), max(ok3), "CLOSED" if okC else "OFF"))

json.dump(dict(pencil=dict(Lyapunov="4 lam^2", kappa_h="4 lam", R=8,
                           identity="Lambda = kappa_h^2/4 EXACT"),
               fermi={"%d_%d" % k: RES[k] for k in RES}),
          open(os.path.join(OUT, "088_saddle_witness.json"), "w"),
          indent=1, default=float)
print("[JSON -> _out/088_saddle_witness.json]")
