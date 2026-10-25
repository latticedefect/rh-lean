#!/usr/bin/env sage
# =============================================================================
# 070: THE INVERSE-COMPRESSION LIFT (Tom, 2026-06-12: "light is the zeta
# function uncompressed — inverse the compression and the running and you
# get the adelic lift").
#
# THE CONSTRUCTION UNDER TEST: the archimedean place = the q -> 1 limit of
# the finite places along the fold family. The pieces already in hand:
#  * the fold at q: photon {1, q} -> crease {sqrt(q) e^{+-i theta}}, rent
#    (sqrt q - 1)^2 -> 0 as q -> 1; the circle |u| = 1/sqrt q -> the UNIT
#    circle (unitarity = real frequencies) — the RH statement as the
#    unfolded limit of the PROVEN graph-RH statements;
#  * 058A's telescope SUM E_p(det) = 0, proven at SYMBOLIC p > 1 — the
#    anomaly cancellation survives p -> 1 as an algebraic identity;
#  * Lemma 15.1 / 034c: the one-place trace density in closed form, valid
#    at ANY real p > 1 (the ladder weights are closed-form in p).
# REGISTERED QUESTIONS:
#  Q1 (the density limit): with the Tamagawa renormalization (the
#     avg-class volume (1-1/p)^{-1}, §15.2.1), what does the one-place
#     ladder density D_p(u) converge to as p -> 1+ : (i) the archimedean
#     Si-density T1 (Lemma 15.1) — the lift CONFIRMED at one place;
#     (ii) the DC/boundary density — the lift lands on the pole sector;
#     (iii) neither — the renormalization is wrong or the lift needs the
#     running coupled (level and fold together). EACH outcome placed.
#  Q2 (the telescope limit): evaluate 058A's closed forms at p -> 1+:
#     SUM E_p(det) = 0 identically (any p) and SUM E_p(avg) = p/(p-1)
#     -> diverges — the Tamagawa factor IS the divergence; the
#     renormalized avg -> 1: the counterterm survives canonically.
#  Q3 (the fold limit): the gap (sqrt q - 1)^2, the circle radius, and
#     the photon factor's roots {1, 1/q} -> double root at 1 (= the
#     s(s-1) double pole structure, the 068-retraction's pole pair) —
#     exact arithmetic, printed.
# =============================================================================
import numpy as np
from scipy.special import sici
import json, os

OUT = os.path.join(os.path.dirname(__file__), "_out")
GLN, GLW = np.polynomial.legendre.leggauss(12)

def Si(x):
    return sici(x)[0]

def Ew(p, m, wmax):
    out = []
    if m != 0:
        om = min(m, 0)
        out.append((-om-1, -float(p)**om))
        w0 = -om
    else:
        out.append((-1, 1.0/(p-1)))
        w0 = 0
    w = w0
    while w <= wmax:
        out.append((w, (1.0-1.0/p)*float(p)**(-w)))
        w += 1
    return out

def D_oneplace(u, Lam, p, KMAX, WMAX):
    """the one-real-place ladder density (the 034c structure at real p):
    orbits q0 = +-p^k, rung ladders E_p, arch x-integral Si-collapsed."""
    eu = np.exp(u); A = Lam*np.exp(-u)
    tot = np.zeros_like(u)
    for k in range(-KMAX, KMAX+1):
        Q = float(p)**k
        if Q < 1e-7 or Q > 1e7:
            continue
        rungs = Ew(p, k, WMAX)
        Ts = np.array([float(p)**w for (w, e) in rungs])
        Ws = np.array([e for (w, e) in rungs])
        for s in (+1.0, -1.0):
            c = np.abs(Q - s*eu)
            small = c < 1e-13
            cs = np.where(small, 1.0, c)
            args = 2*np.pi*Lam*Ts[:, None]*(cs*A)[None, :]
            vals = Si(args)/cs[None, :]
            lim = 2*np.pi*Lam*Ts[:, None]*A[None, :]
            vals = np.where(small[None, :], lim, vals)
            tot += 2.0*(Ws @ vals)
    return eu*tot/np.pi

def T1_arch(u, Lam):
    """Lemma 15.1's archimedean Si-density (additive convention, 034c)."""
    eu = np.exp(u)
    K = 2*np.pi*Lam*Lam*np.exp(-u)
    c1 = np.abs(1.0 - eu); c2 = 1.0 + eu
    t1 = np.where(c1 > 1e-14, Si(K*np.where(c1 > 1e-14, c1, 1.0)) /
                  np.where(c1 > 1e-14, c1, 1.0), K)
    t2 = Si(K*c2)/c2
    return 2.0*eu*(t1 + t2)/np.pi

print("="*74)
print("070: THE INVERSE-COMPRESSION LIFT — q -> 1 in the engine")
print("="*74)

# ---------------- Q3 first (exact arithmetic, the fold limit) ---------------
print("\nQ3 — the fold family's q -> 1 limit (exact):")
print("    q     gap=(sq-1)^2   circle 1/sq   photon roots {1, 1/q}")
for q in (2.0, 1.5, 1.2, 1.1, 1.05, 1.01):
    print("  %5.2f   %10.6f   %10.6f   {1, %.4f}"
          % (q, (np.sqrt(q)-1)**2, 1/np.sqrt(q), 1/q))
print("  => gap -> 0 (massless), circle -> UNIT circle (unitarity = real")
print("     frequencies = the RH statement as the unfolded limit), photon")
print("     roots -> the double point {1,1} = the s(s-1) pole pair.")

# ---------------- Q2 (the telescope at p -> 1) -------------------------------
print("\nQ2 — 058A's telescope at p -> 1+ (closed forms):")
print("    p      sum E_p(det,m=1)   (p-1)*sum E_p(avg)  [renormalized -> 1]")
for p in (2.0, 1.5, 1.2, 1.1, 1.05, 1.01):
    det = sum(e for (w, e) in Ew(p, 1, 400))
    avg = sum(e for (w, e) in Ew(p, 0, 400))
    print("  %5.2f    %+12.3e        %12.8f"
          % (p, det, (p-1)*avg))
print("  => the cancellation (det -> 0) is p-INDEPENDENT (058A symbolic);")
print("     the avg divergence ~ 1/(p-1) is EXACTLY the Tamagawa volume —")
print("     renormalized, the counterterm survives the limit canonically.")

# ---------------- Q1 (the density limit) -------------------------------------
print("\nQ1 — the renormalized one-place density vs the archimedean density")
Lam = 16.0
# u-grid away from u=0 and away from low-order lags of the test p's
ug = np.array([0.45, 0.62, 0.80, 0.95, 1.15, 1.35])
T1v = T1_arch(ug, Lam)
DCv = 2.0*np.exp(ug)        # the pure boundary/DC density (both sign folds)
print("   u-grid: " + "  ".join("%.2f" % u for u in ug))
print("   T1_arch : " + "  ".join("%9.4f" % v for v in T1v))
print("   p      | renormalized D_p(u)/T1(u) at the grid           | vs DC")
RES = {}
for p in (1.5, 1.2, 1.1, 1.05, 1.02):
    KMAX = int(np.ceil(16.0/np.log(p)))
    WMAX = max(60, int(np.ceil(40.0/np.log(p))))
    # cap for runtime: rungs per orbit ~ WMAX; orbits ~ 2*KMAX
    Dv = D_oneplace(ug, Lam, p, min(KMAX, 1200), min(WMAX, 2500))
    ren = (p - 1.0)/p          # Tamagawa: divide by the avg volume p/(p-1)
    r1 = ren*Dv/T1v
    rdc = ren*Dv/DCv
    RES[p] = dict(ratio_T1=[float(x) for x in r1],
                  ratio_DC=[float(x) for x in rdc])
    print("  %5.2f  | " % p + "  ".join("%8.4f" % v for v in r1) +
          " | " + "  ".join("%6.3f" % v for v in rdc))
print("""
READING RULES (registered): ratios -> 1 against T1 across the grid =
the lift CONFIRMED at one place (outcome i); ratios -> 1 against DC =
the limit lands on the boundary sector (outcome ii); drifting/neither =
outcome (iii), renormalization or coupling wrong — each placed against
Tom's construction in the README.""")
json.dump({str(p): RES[p] for p in RES},
          open(os.path.join(OUT, "070_inverse_compression.json"), "w"),
          indent=1)
print("[JSON -> _out/070_inverse_compression.json]")
