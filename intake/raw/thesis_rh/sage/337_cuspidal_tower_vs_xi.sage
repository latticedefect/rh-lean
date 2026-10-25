"""
337_cuspidal_tower_vs_xi.sage -- 2026-09-11

THE ASSEMBLY ATTEMPT, stated in the kernel's terms and tested.

  RH  <=>  RealRootedApprox Xi_line  <=>  0 in ApproxTimes  <=>  Lambda' <= 0
           (RHClose/NewmanGeneral.lean:880, WaveDoor.lean:376 for the class)

  RealRootedApprox f := exists real polynomials p_k, all zeros real, p_k -> f locally
  uniformly.  Any proof of RH in this kernel is a CONSTRUCTION of such a sequence.

  The tower hands us real-rooted polynomials unconditionally: the CUSPIDAL Bass pencil
      C_p(u) = det(I - u B_2(p) + 2 u^2 I) / ((1 - u)(1 - 2u))
  has all 2H - 2 roots on |u| = 1/sqrt 2 (Deligne), i.e. real z with u = e^{iz}/sqrt 2,
  at every level p.  The photon factor (1-u)(1-2u) is the only non-real part and is
  removed.  So the one non-circular route is:

      DO THE CUSPIDAL PENCILS CONVERGE TO Xi ?

  The alternative they might converge to is the Kesten-McKay / Plancherel law of the
  3-regular tree (vertical Sato-Tate as level -> infinity at fixed q):
      f_KM(lambda) = (q+1) sqrt(4q - lambda^2) / (2 pi ((q+1)^2 - lambda^2)),  q = 2.

Predictions registered BEFORE the run; falsifiers named.
  P1  The cuspidal eigenvalue distribution at level p approaches Kesten-McKay as p grows:
      KS distance decreasing with p.  (Serre / vertical Sato-Tate; the kernel cites this.)
  P2  Its distance to the rescaled Riemann-zero distribution does NOT shrink.
  P3  The photon stays a single atom at lambda = 3 outside [-2 sqrt 2, 2 sqrt 2] at every
      level -- it never joins the continuum the cuspidal tower converges to.
  FALSIFIER of the route: P1 true and P2 true means the real-rooted tower converges to
  Plancherel, not to Xi, and cannot witness RealRootedApprox Xi.
  FALSIFIER of the prediction: KS to Xi shrinking with p -- that would be the proof.

  Also measured: nearest-neighbour spacing statistics of the cuspidal angles vs the
  Riemann zeros' (GUE), as a second, independent comparison.
"""

import json, os
import numpy as np
from mpmath import mp, mpf, zetazero

mp.dps = 20

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "337_cuspidal_tower_vs_xi"
LOG = open(os.path.join(OUT, STEM + ".log"), "w")
JSONL = open(os.path.join(OUT, STEM + ".jsonl"), "w")

def say(s=""):
    print(s)
    LOG.write(str(s) + "\n")
    LOG.flush()

def _san(o):
    if isinstance(o, dict):
        return {str(k): _san(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [_san(v) for v in o]
    if isinstance(o, bool) or o is None:
        return o
    if isinstance(o, (int, np.integer, Integer)):
        return int(o)
    if isinstance(o, (float, np.floating)):
        return float(o)
    try:
        return float(o)
    except Exception:
        return str(o)

def rowj(tag, **kw):
    d = {"tag": tag}
    d.update(kw)
    JSONL.write(json.dumps(_san(d)) + "\n")
    JSONL.flush()

Q = 2
EDGE = 2 * np.sqrt(Q)

def cusp_eigs(p):
    B = BrandtModule(p).hecke_matrix(2).change_ring(ZZ)
    Bn = np.array(B, dtype=float)
    ev = np.linalg.eig(Bn.T)
    k = int(np.argmax(ev[0].real))
    w = np.abs(ev[1][:, k].real)
    w = w / w.sum()
    d2 = np.sqrt(w)
    S = (d2[:, None] * Bn) / d2[None, :]
    lam = np.sort(np.linalg.eigvalsh((S + S.T) / 2.0))[::-1]
    return lam[0], np.sort(lam[1:])

def km_cdf(lams):
    # numeric CDF of Kesten-McKay on [-2sqrt q, 2sqrt q]
    grid = np.linspace(-EDGE, EDGE, 20001)
    f = (Q + 1) * np.sqrt(np.maximum(4 * Q - grid ** 2, 0)) / (2 * np.pi * ((Q + 1) ** 2 - grid ** 2))
    F = np.concatenate([[0], np.cumsum((f[1:] + f[:-1]) / 2 * np.diff(grid))])
    F /= F[-1]
    return np.interp(lams, grid, F)

def ks(sample, cdf_at_sample):
    n = len(sample)
    s = np.sort(sample)
    F = cdf_at_sample
    emp_hi = np.arange(1, n + 1) / n
    emp_lo = np.arange(0, n) / n
    return float(max(np.max(np.abs(emp_hi - F)), np.max(np.abs(F - emp_lo))))

# Riemann zeros, rescaled to the pencil's angle interval by their counting function:
# the natural map is theta = pi * N(gamma)/N_total on a window -- i.e. uniform on [0, pi]
# in the rescaled variable.  Pushed to lambda = 2 sqrt q cos(theta), the Riemann zeros
# give the "arcsine-of-uniform" law with density 1/(pi sqrt(4q - lambda^2)).
NZ = 200
gam = np.array([float(zetazero(k).imag) for k in range(1, NZ + 1)])
def xi_pushforward_cdf(lams):
    # uniform theta in (0, pi) -> lambda = EDGE cos theta ; CDF(lam) = 1 - arccos(lam/EDGE)/pi
    return 1 - np.arccos(np.clip(lams / EDGE, -1, 1)) / np.pi

say("=" * 90)
say("(P1)(P2)(P3) CUSPIDAL SPECTRUM OF THE TOWER vs KESTEN-McKAY vs RIEMANN ZEROS")
say("=" * 90)
say("q = 2, edge 2 sqrt 2 = %.6f.  KS = Kolmogorov-Smirnov distance." % EDGE)
say("%-5s %4s %10s %14s %14s %12s %12s"
    % ("p", "H", "photon", "KS to KM", "KS to Xi-push", "max|cusp|", "on-circle"))
LEV = [q for q in prime_range(100, 400)]
rows = []
for p in LEV:
    photon, cusp = cusp_eigs(p)
    ks_km = ks(cusp, km_cdf(np.sort(cusp)))
    ks_xi = ks(cusp, xi_pushforward_cdf(np.sort(cusp)))
    rows.append((p, len(cusp) + 1, photon, ks_km, ks_xi, float(np.max(np.abs(cusp)))))
    rowj("level", p=p, H=len(cusp) + 1, photon=float(photon), ks_km=ks_km, ks_xi=ks_xi,
         max_cusp=float(np.max(np.abs(cusp))), all_on_circle=bool(np.max(np.abs(cusp)) < EDGE))
for r in rows[::4]:
    say("%-5d %4d %10.6f %14.4f %14.4f %12.6f %12s" % (r[0], r[1], r[2], r[3], r[4], r[5], r[5] < EDGE))
say("...")
say("")
# trend: fit KS vs H
Hs = np.array([r[1] for r in rows], dtype=float)
kkm = np.array([r[3] for r in rows])
kxi = np.array([r[4] for r in rows])
a_km = np.polyfit(np.log(Hs), np.log(kkm), 1)[0]
a_xi = np.polyfit(np.log(Hs), np.log(kxi), 1)[0]
say("levels: %d (p in [100, 400]),  H from %d to %d" % (len(rows), int(Hs.min()), int(Hs.max())))
say("KS to Kesten-McKay : mean %.4f   first-quarter mean %.4f   last-quarter mean %.4f   log-log slope vs H: %+.3f"
    % (kkm.mean(), kkm[:len(kkm) // 4].mean(), kkm[-len(kkm) // 4:].mean(), a_km))
say("KS to Xi-pushforward: mean %.4f   first-quarter mean %.4f   last-quarter mean %.4f   log-log slope vs H: %+.3f"
    % (kxi.mean(), kxi[:len(kxi) // 4].mean(), kxi[-len(kxi) // 4:].mean(), a_xi))
say("photon at lambda = 3 at every level: %s ;  every cuspidal eigenvalue inside the edge: %s"
    % (all(abs(r[2] - 3) < 1e-9 for r in rows), all(r[5] < EDGE for r in rows)))
rowj("trend", n_levels=len(rows), ks_km_mean=float(kkm.mean()), ks_km_slope=float(a_km),
     ks_xi_mean=float(kxi.mean()), ks_xi_slope=float(a_xi),
     photon_atom=bool(all(abs(r[2] - 3) < 1e-9 for r in rows)),
     all_cusp_on_circle=bool(all(r[5] < EDGE for r in rows)))

# ----------------------------------------------------------------- spacing
say("")
say("=" * 90)
say("SPACINGS: cuspidal angles (unfolded by KM) vs Riemann zeros (unfolded) vs GUE")
say("=" * 90)
def unfold_angles(cusp):
    F = km_cdf(np.sort(cusp))
    return np.diff(np.sort(F)) * len(F)
def unfold_riemann(g):
    N = (g / (2 * np.pi)) * np.log(g / (2 * np.pi * np.e)) + 7.0 / 8
    return np.diff(N)
def stats(sp):
    sp = sp[sp > 0]
    return float(np.mean(sp)), float(np.var(sp)), float(np.mean(sp < 0.5)), float(np.mean(sp > 2.0))
gue_var = 4 / np.pi - 1          # variance of GUE nearest-neighbour spacing (Wigner surmise)
gue_small = 1 - np.exp(-np.pi / 16)  # P(s < 1/2) under Wigner surmise ~ 0.178
say("%-28s %8s %8s %10s %10s" % ("ensemble", "mean", "var", "P(s<0.5)", "P(s>2)"))
allcusp = np.concatenate([unfold_angles(cusp_eigs(p)[1]) for p in LEV[-20:]])
m, v, s5, s2 = stats(allcusp)
say("%-28s %8.3f %8.3f %10.3f %10.3f" % ("cuspidal, last 20 levels", m, v, s5, s2))
rowj("spacing", ensemble="cuspidal", mean=m, var=v, p_small=s5, p_large=s2)
m, v, s5, s2 = stats(unfold_riemann(gam))
say("%-28s %8.3f %8.3f %10.3f %10.3f" % ("Riemann zeros 1..%d" % NZ, m, v, s5, s2))
rowj("spacing", ensemble="riemann", mean=m, var=v, p_small=s5, p_large=s2)
say("%-28s %8.3f %8.3f %10.3f %10s" % ("GUE (Wigner surmise)", 1.0, gue_var, gue_small, "0.034"))
say("%-28s %8.3f %8.3f %10.3f %10.3f" % ("Poisson", 1.0, 1.0, 1 - np.exp(-0.5), np.exp(-2.0)))
say("")
say("done")
JSONL.close()
LOG.close()
