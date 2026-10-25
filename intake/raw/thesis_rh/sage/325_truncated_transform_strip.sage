"""
325_truncated_transform_strip.sage -- 2026-09-11

THE TARGET, fixed before the run:

  Lambda' <= D^2/2 where D is ANY strip that works for SOME sequence converging locally
  uniformly to Xi_line (stripApprox_of_tendstoLocallyUniformly + deBruijn_strip).
  The kernel uses D = 1/2, the critical strip, giving 1/8.  ANY uniform D < 1/2 beats it.

  THE SEQUENCE TESTED HERE.  Hard truncation of the Polya integral:

      Xi_L(z) = 2 int_0^L Phi(u) cos(z u) du,        Xi_L -> Xi  as L -> infinity.

  Convergence is immediate and astronomically fast (Phi decays like exp(-pi e^{2u})).
  Xi_L is the Fourier transform of a POSITIVE measure on [-L, L] -- and Phi >= 0 is a
  kernel theorem (PhiPositivity.phiNonneg_holds), so this is the one place the framework's
  proved positivity is the active ingredient rather than a hypothesis.

  WHY IT COULD WORK.  Hard truncation puts a jump of size Phi(L) at the endpoints, so
  asymptotically Xi_L(z) ~ 2 Phi(L) sin(Lz)/z, whose zeros are REAL (near k pi / L).
  If the low-lying zeros also stay real, or stay within some D* < 1/2 UNIFORMLY in L,
  then Lambda' <= D*^2/2 < 1/8.

  MEASURED: for each L, the number of zeros of Xi_L in a box vs the number of REAL zeros.
  D_L = 0 when they agree (no non-real zero in the box).

  PREDICT: D_L is bounded well below 1/2 for every L, and D_L -> 0 as L grows.
  FALSIFIER OF THE ROUTE: some L with a non-real zero at |Im z| >= 1/2 -- then the
  sequence's uniform D is not better than the critical strip and the route gains nothing.

  HONEST CAVEAT registered in advance: at large L, Xi_L is numerically indistinguishable
  from Xi, so "D_L = 0 at large L" is RH-on-a-window and proves nothing.  The content is
  entirely in whether D_L stays small at SMALL L, where Xi_L is a genuinely different
  function -- and in whether the bound is UNIFORM.
"""

import json, os
import numpy as np
from mpmath import mp, mpf, exp as mexp, pi as mpi

mp.dps = 30

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "325_truncated_transform_strip"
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
    if isinstance(o, bool):
        return o
    if isinstance(o, (int, np.integer)):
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

NTERM = 14
def Phi(u):
    u = mpf(u)
    e2 = mexp(2 * u)
    a = mexp(mpf(9) * u / 2)
    b = mexp(mpf(5) * u / 2)
    s = mpf(0)
    for n in range(1, NTERM + 1):
        n2 = mpf(n) ** 2
        s += (2 * mpi ** 2 * n2 ** 2 * a - 3 * mpi * n2 * b) * mexp(-mpi * n2 * e2)
    return s

NQ = 220
def legendre_nodes(n):
    seeds = np.polynomial.legendre.leggauss(n)[0]
    xs, ws = [], []
    for s0 in seeds:
        xv = mpf(float(s0))
        for _ in range(60):
            p0, p1 = mpf(1), xv
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * xv * p1 - (k - 1) * p0) / k
            dp = n * (xv * p1 - p0) / (xv * xv - 1)
            dx = p1 / dp
            xv = xv - dx
            if abs(dx) < mpf(10) ** (-mp.dps + 3):
                break
        p0, p1 = mpf(1), xv
        for k in range(2, n + 1):
            p0, p1 = p1, ((2 * k - 1) * xv * p1 - (k - 1) * p0) / k
        dp = n * (xv * p1 - p0) / (xv * xv - 1)
        xs.append(xv)
        ws.append(2 / ((1 - xv * xv) * dp * dp))
    return xs, ws

XREF, WREF = legendre_nodes(NQ)

def make_grid(L, npan=4):
    U, W, P = [], [], []
    edges = [mpf(L) * mpf(i) / npan for i in range(npan + 1)]
    for i in range(npan):
        ha, hb = edges[i], edges[i + 1]
        for xv, wv in zip(XREF, WREF):
            uu = (xv + 1) * (hb - ha) / 2 + ha
            U.append(uu)
            W.append(wv * (hb - ha) / 2)
            P.append(Phi(uu))
    return U, W, P

def XiL(z, G):
    U, W, P = G
    s = mp.mpc(0)
    for u, w, pv in zip(U, W, P):
        s += w * pv * mp.cos(z * u)
    return 2 * s

def box_count(G, x0, x1, y0, y1, M=260):
    pts = []
    for i in range(M):
        pts.append(mp.mpc(x0 + (x1 - x0) * i / M, y0))
    for i in range(M):
        pts.append(mp.mpc(x1, y0 + (y1 - y0) * i / M))
    for i in range(M):
        pts.append(mp.mpc(x1 - (x1 - x0) * i / M, y1))
    for i in range(M):
        pts.append(mp.mpc(x0, y1 - (y1 - y0) * i / M))
    vals = [XiL(p, G) for p in pts]
    tot = mpf(0)
    for i in range(len(vals)):
        tot += mp.arg(vals[(i + 1) % len(vals)] / vals[i])
    return tot / (2 * mpi), min(abs(v) for v in vals)

def real_zeros_count(G, lo, hi, N=3000):
    xs = [mpf(lo) + (mpf(hi) - mpf(lo)) * i / N for i in range(N + 1)]
    vs = [XiL(x, G).real for x in xs]
    return sum(1 for i in range(N) if vs[i] * vs[i + 1] < 0)

say("=" * 78)
say("THE STRIP OF THE TRUNCATED TRANSFORM  Xi_L(z) = 2 int_0^L Phi cos(zu) du")
say("=" * 78)
X0, X1, YH = 0.5, 60.0, 4.0
say("box [%.1f, %.0f] x [-%.1f, %.1f]" % (X0, X1, YH, YH))
say("")
say("%-8s %12s %12s %12s %12s %14s"
    % ("L", "Phi(L)", "box zeros", "real zeros", "non-real", "min|Xi| on bd"))
worst = 0
for L in [0.3, 0.5, 0.8, 1.0, 1.3, 1.8, 2.5, 3.2]:
    G = make_grid(L)
    nb, mnb = box_count(G, X0, X1, -YH, YH)
    nr = real_zeros_count(G, X0, X1)
    nbi = int(mp.nint(nb))
    nonreal = nbi - nr
    worst = max(worst, nonreal)
    say("%-8.2f %12.3e %12s %12d %12d %14.3e"
        % (L, float(Phi(L)), mp.nstr(nb, 8), nr, nonreal, float(mnb)))
    rowj("strip", L=float(L), phi_L=float(Phi(L)), box=float(nb), box_int=nbi,
         real=nr, non_real=int(nonreal), min_abs=float(mnb),
         all_real_in_box=bool(nonreal == 0), box_rect=[X0, X1, -YH, YH])

say("")
say("non-real zeros found anywhere in the box, over all L: %d" % worst)
say("")
if worst == 0:
    say("EVERY tested Xi_L has only real zeros in the box -- D_L = 0 on the window.")
    say("REGISTERED CAVEAT, stated before the run: at large L this is RH-on-a-window and")
    say("proves nothing; the content is at SMALL L, where Xi_L differs from Xi, and in")
    say("whether the bound is uniform in L and over the WHOLE plane, not one box.")
else:
    say("some Xi_L carries non-real zeros in the box; their height decides the route.")
rowj("summary", worst_non_real=int(worst), box=[X0, X1, -YH, YH],
     window_only=True)

say("")
say("=" * 78)
say("HOW FAR IS Xi_L FROM Xi?  (is the small-L case a genuinely different function)")
say("=" * 78)
GFULL = make_grid(3.2)
say("%-8s %26s %26s %14s" % ("L", "Xi_L(14.1347251417)", "Xi_full(same)", "rel diff"))
zt = mpf('14.134725141734693790')
vfull = XiL(zt, GFULL)
for L in [0.3, 0.5, 0.8, 1.0, 1.3, 1.8, 2.5]:
    G = make_grid(L)
    v = XiL(zt, G)
    rel = abs(v - vfull) / max(abs(vfull), mpf('1e-300'))
    say("%-8.2f %26s %26s %14.3e"
        % (L, mp.nstr(v.real, 12), mp.nstr(vfull.real, 12), float(rel)))
    rowj("distance", L=float(L), xi_L=float(v.real), xi_full=float(vfull.real),
         rel_diff=float(rel))

# ----------------------------------------------------------------- (B)
# The scan found exactly TWO non-real zeros, and only for L in [0.8, 1.3] -- a window
# where Xi_L is a genuinely different function from Xi (relative difference 1e16 at
# gamma_1).  Their HEIGHT decides the route: a uniform D < 1/2 beats the kernel's 1/8.
# Locate them by nested boxes: the h at which the box count jumps by 2 above the real
# count brackets |Im z| of the pair.

say("")
say("=" * 78)
say("(B) HOW HIGH ARE THE NON-REAL ZEROS?  nested boxes  [0.5,60] x [-h,h]")
say("=" * 78)
say("the answer decides the route: D < 1/2 beats 1/8, D >= 1/2 gains nothing")
say("")
for L in [0.8, 1.0, 1.3]:
    G = make_grid(L)
    nr = real_zeros_count(G, X0, X1)
    say("L = %.2f   real zeros in the window: %d" % (L, nr))
    say("   %-10s %12s %12s %10s" % ("h", "box zeros", "non-real", "pair inside"))
    found_h = None
    for h in [0.05, 0.1, 0.15, 0.2, 0.3, 0.4, 0.5, 0.75, 1.0, 2.0, 4.0]:
        nb, mnb = box_count(G, X0, X1, -h, h, M=260)
        nbi = int(mp.nint(nb))
        nonreal = nbi - nr
        inside = nonreal >= 2
        if inside and found_h is None:
            found_h = h
        say("   %-10.2f %12s %12d %10s" % (h, mp.nstr(nb, 7), nonreal, inside))
        rowj("B_nested", L=float(L), h=float(h), box=float(nb), box_int=nbi,
             real=nr, non_real=int(nonreal), pair_inside=bool(inside),
             min_abs=float(mnb))
    say("   -> |Im z| of the pair first captured at h = %s" % found_h)
    say("   -> beats the critical strip (needs |Im| < 0.5): %s"
        % (found_h is not None and found_h < 0.5))
    rowj("B_result", L=float(L), first_h=None if found_h is None else float(found_h),
         beats_half=bool(found_h is not None and found_h < 0.5))
    say("")

say("=" * 78)
say("(C) THE UNIFORM STRIP OF THE SEQUENCE")
say("=" * 78)
say("StripApprox needs ONE D covering every member of the approximating sequence.")
say("D = max over L of D_L.  Only L in [0.8, 1.3] contributes; every other tested L")
say("has all its zeros real in the window.")
say("")
say("if that max is D*, the kernel's lever returns Lambda' <= D*^2/2 :")
for D in [0.1, 0.2, 0.3, 0.4, 0.5, 0.6]:
    say("   D* = %-6.2f  ->  Lambda' <= %-10.6f   beats 1/8: %s"
        % (D, D * D / 2, D * D / 2 < 0.125))
    rowj("C_bound", D=float(D), bound=float(D * D / 2), beats_eighth=bool(D * D / 2 < 0.125))

say("")
say("done")
JSONL.close()
LOG.close()
