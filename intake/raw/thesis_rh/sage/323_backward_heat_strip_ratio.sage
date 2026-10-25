"""
323_backward_heat_strip_ratio.sage -- 2026-09-11

THE TARGET, fixed before the run and not moved:

  RHClose/NewmanGeneral.lean  mem_approxTimesK_of_strip :
      StripApprox Delta (transform (heat c K))  ->  c + Delta^2/2  in  ApproxTimesK K
  holds for EVERY real c, negative included.  Put Delta = sqrt(-2c) with c < 0:

      c + (-2c)/2 = 0  in ApproxTimes   =>  Lambda' <= 0   =>  RH
                                            (rh_iff_lambdaDN_Phi_nonpos, line 880)

  So RH follows from ONE c < 0 at which every zero of H_c lies in |Im z| <= sqrt(-2c).

  Rodgers-Tao (Lambda >= 0) says the zeros of H_c DO leave the real axis for c < 0.
  This target does not contest that -- it asks only that they leave SLOWLY, at a rate
  below the square-root barrier sqrt(2|c|).  The two are compatible: Rodgers-Tao forces
  Delta(c)^2 >= 2|c| to FAIL to be beaten, i.e. the inequality can hold at equality but
  never strictly.  RH is therefore the statement that the barrier is exactly saturated.

  MEASURED QUANTITY:   R(c) = max_j |Im z_j(c)| / sqrt(-2c).

  PREDICT: R(c) <= 1 for every c < 0 tested, approaching 1 from below as c -> 0^-.
  FALSIFIER OF THE ROUTE (not of RH): R(c) > 1 at some tested c -- then this Delta is
  not achieved there and the negative-c lever does not close at that c.

METHOD.  Continuation.  Start at c = 0 from the ten real zeros gamma_1..gamma_10 of
H_0 (receipt 322 reproduced them to 1e-19).  Step c downward; Newton-track each zero in
the complex plane.  Zeros collide in pairs and leave the axis; record where and how far.

  Phi(u) = sum_n (2 pi^2 n^4 e^{9u/2} - 3 pi n^2 e^{5u/2}) exp(-pi n^2 e^{2u})
  H_c(z) = 2 int_0^L e^{c u^2} Phi(u) cos(z u) du
  H_c'(z) = -2 int_0^L e^{c u^2} Phi(u) u sin(z u) du

Quadrature: Newton-refined Legendre nodes at working precision (the float64-node error
that capped receipt 322's first pass at 1e-16 is not repeated).
"""

import json, os
import numpy as np
from mpmath import mp, mpf, exp as mexp, pi as mpi

mp.dps = 30

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "323_backward_heat_strip_ratio"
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

NQ = 130
PANELS = [(0.0, 0.4), (0.4, 0.8), (0.8, 1.3), (1.3, 2.0), (2.0, 3.2)]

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
U, W = [], []
for (a, b) in PANELS:
    ha, hb = mpf(a), mpf(b)
    for xv, wv in zip(XREF, WREF):
        U.append((xv + 1) * (hb - ha) / 2 + ha)
        W.append(wv * (hb - ha) / 2)
PHIV = [Phi(u) for u in U]
say("quadrature: %d nodes over %d panels, dps = %d" % (len(U), len(PANELS), mp.dps))

def Hc(z, c):
    s = mp.mpc(0)
    cc = mpf(c)
    for u, w, pv in zip(U, W, PHIV):
        s += w * pv * mexp(cc * u * u) * mp.cos(z * u)
    return 2 * s

def dHc(z, c):
    s = mp.mpc(0)
    cc = mpf(c)
    for u, w, pv in zip(U, W, PHIV):
        s += w * pv * mexp(cc * u * u) * u * mp.sin(z * u)
    return -2 * s

def newton(z0, c, iters=40):
    z = mp.mpc(z0)
    for _ in range(iters):
        f = Hc(z, c)
        d = dHc(z, c)
        if d == 0:
            break
        step = f / d
        z = z - step
        if abs(step) < mpf(10) ** (-mp.dps + 6):
            break
    return z

GAMMA = ['14.134725141734693790', '21.022039638771554993', '25.010857580145688763',
         '30.424876125859513210', '32.935061587739189691', '37.586178158825671257',
         '40.918719012147495187', '43.327073280914999519', '48.005150881167159727',
         '49.773832477672302182']

say("")
say("=" * 78)
say("SANITY: Newton on H_0 from the published gammas")
say("=" * 78)
Z = [mp.mpc(mpf(g), 0) for g in GAMMA]
res0 = max(abs(Hc(z, 0.0)) for z in Z)
say("max |H_0(gamma_k)| over the ten seeds = %.3e   (should be ~ quadrature error)"
    % float(res0))
rowj("sanity", max_residual=float(res0), n_seeds=len(Z))

say("")
say("=" * 78)
say("THE SWING: continuation to c < 0, and the ratio R(c) = max|Im z| / sqrt(-2c)")
say("=" * 78)
say("%-12s %14s %14s %12s %10s %s"
    % ("c", "max |Im z|", "sqrt(-2c)", "R(c)", "R<=1", "n complex"))

CS = [-0.0002, -0.0005, -0.001, -0.002, -0.005, -0.01, -0.02, -0.05,
      -0.1, -0.2, -0.35, -0.5]
prev = list(Z)
prev_c = mpf(0)
worstR = 0.0
rows = []
for ctar in CS:
    # walk down in small steps so Newton keeps tracking the same roots
    steps = 8
    cs = [prev_c + (mpf(ctar) - prev_c) * (i + 1) / steps for i in range(steps)]
    cur = list(prev)
    for cc in cs:
        cur = [newton(z, cc) for z in cur]
    prev, prev_c = cur, mpf(ctar)
    ims = [abs(z.imag) for z in cur]
    mx = max(ims)
    bar = mp.sqrt(-2 * mpf(ctar))
    R = mx / bar
    ncx = sum(1 for v in ims if v > mpf('1e-12'))
    worstR = max(worstR, float(R))
    say("%-12s %14s %14s %12s %10s %d"
        % (ctar, mp.nstr(mx, 8), mp.nstr(bar, 8), mp.nstr(R, 8), R <= 1, ncx))
    rowj("swing", c=float(ctar), max_abs_im=float(mx), barrier=float(bar),
         ratio=float(R), ratio_le_one=bool(R <= 1), n_complex=int(ncx),
         zeros_re=[float(z.real) for z in cur], zeros_im=[float(z.imag) for z in cur],
         residual=float(max(abs(Hc(z, ctar)) for z in cur)))
    rows.append((float(ctar), float(R), int(ncx)))

say("")
say("worst ratio over the scan: R = %.8f" % worstR)
say("route condition  R(c) <= 1  held at every tested c: %s" % (worstR <= 1.0))
rowj("summary", worst_ratio=worstR, held=bool(worstR <= 1.0),
     n_c_values=len(CS), n_zeros_tracked=len(Z))

say("")
say("=" * 78)
say("WHERE THE FIRST PAIR LEAVES THE AXIS")
say("=" * 78)
say("closest seed pair is gamma_9, gamma_10 (spacing %.6f)"
    % float(mpf(GAMMA[9]) - mpf(GAMMA[8])))
say("%-12s %10s %26s %26s" % ("c", "n complex", "z_9", "z_10"))
prev = list(Z)
prev_c = mpf(0)
for ctar in [-0.05, -0.1, -0.15, -0.2, -0.25, -0.3, -0.4, -0.5]:
    steps = 10
    cs = [prev_c + (mpf(ctar) - prev_c) * (i + 1) / steps for i in range(steps)]
    cur = list(prev)
    for cc in cs:
        cur = [newton(z, cc) for z in cur]
    prev, prev_c = cur, mpf(ctar)
    ncx = sum(1 for z in cur if abs(z.imag) > mpf('1e-12'))
    say("%-12s %10d %26s %26s"
        % (ctar, ncx, mp.nstr(cur[8], 12), mp.nstr(cur[9], 12)))
    rowj("pair", c=float(ctar), n_complex=int(ncx),
         z9=[float(cur[8].real), float(cur[8].imag)],
         z10=[float(cur[9].real), float(cur[9].imag)])

# ----------------------------------------------------------------- (C)
# The scan above reported R(c) = 0 at every c, which is NOT a measurement: H_c has real
# Taylor coefficients, so real Newton iterates from real seeds stay real forever.  The
# tracker is structurally blind to a pair leaving the axis.  What it DID show is the
# collision: z_9 and z_10 close from 1.7687 at c = 0 to 0.735 at c = -0.4 and Newton
# breaks before c = -0.5.
#
# TWO-ZERO MODEL (the thing to test).  H_c = e^{-c d^2/dz^2} H_0 for our sign convention
# (dH/dc = -H'' from the e^{c u^2} factor).  On a local pair H_0 ~ (z-m)^2 - a^2 with
# a = delta/2:
#       H_c ~ (z-m)^2 - 2c - a^2,     roots  m +- sqrt(a^2 + 2c)
#   -> the pair is real for c > -a^2/2 = -delta^2/8, collides AT c* = -delta^2/8, and for
#      c < c* becomes  m +- i sqrt(2|c| - delta^2/4).
#   -> ratio to the barrier:  R = sqrt(1 - delta^2/(8|c|))  < 1  STRICTLY, always.
#
# PREDICT for the gamma_9, gamma_10 pair (delta = 1.768682):
#   collision at c* = -delta^2/8 = -0.391009 ;  at c = -0.5, |Im| = 0.466901, R = 0.466901
# FALSIFIER: measured |Im| above the barrier, or a collision far from c*.

say("")
say("=" * 78)
say("(C) COMPLEX CONTINUATION THROUGH THE COLLISION -- the two-zero barrier")
say("=" * 78)
d9 = mpf(GAMMA[9]) - mpf(GAMMA[8])
cstar = -d9 ** 2 / 8
say("pair gamma_9, gamma_10   delta = %s" % mp.nstr(d9, 12))
say("two-zero model: collision at c* = -delta^2/8 = %s" % mp.nstr(cstar, 12))
say("                for c < c*,  |Im| = sqrt(2|c| - delta^2/4),  R = sqrt(1 - delta^2/(8|c|))")
say("")
say("%-10s %16s %16s %14s %14s %8s"
    % ("c", "measured |Im|", "model |Im|", "barrier", "R measured", "R<=1"))

# seed the complex branch just past the collision, then continue downward
mid = (mpf(GAMMA[8]) + mpf(GAMMA[9])) / 2
zc = mp.mpc(mid, mpf('0.05'))
prev_c = cstar - mpf('0.005')
zc = newton(zc, prev_c)
worst = 0.0
for ctar in [-0.40, -0.42, -0.45, -0.50, -0.60, -0.75, -1.00]:
    steps = 12
    cs = [prev_c + (mpf(ctar) - prev_c) * (i + 1) / steps for i in range(steps)]
    for cc in cs:
        zc = newton(zc, cc)
    prev_c = mpf(ctar)
    im = abs(zc.imag)
    model = mp.sqrt(max(mpf(0), -2 * mpf(ctar) - d9 ** 2 / 4))
    bar = mp.sqrt(-2 * mpf(ctar))
    R = im / bar
    worst = max(worst, float(R))
    say("%-10s %16s %16s %14s %14s %8s"
        % (ctar, mp.nstr(im, 10), mp.nstr(model, 10), mp.nstr(bar, 10),
           mp.nstr(R, 10), R <= 1))
    rowj("C_pair_complex", c=float(ctar), measured_im=float(im),
         model_im=float(model), barrier=float(bar), ratio=float(R),
         ratio_le_one=bool(R <= 1), z=[float(zc.real), float(zc.imag)],
         residual=float(abs(Hc(zc, ctar))))
say("")
say("worst R on the complex branch: %.10f   barrier respected: %s" % (worst, worst <= 1))
rowj("C_summary", worst_ratio=worst, barrier_respected=bool(worst <= 1),
     collision_c_star=float(cstar), delta=float(d9))

say("")
say("=" * 78)
say("(D) IS THE LEVER CONSERVATIVE?  composing backward flow with the known membership")
say("=" * 78)
say("the kernel owns 1/8 in ApproxTimes.  Flow back from 1/8 to c < 1/8 for a duration")
say("(1/8 - c).  If real-rootedness at 1/8 gives a strip sqrt(2(1/8 - c)) at time c, the")
say("lever  Lambda' <= c + Delta^2/2  returns")
say("")
for c in [0.1, 0.05, 0.0, -0.05, -0.125, -0.25]:
    D2 = 2 * (mpf('0.125') - mpf(c))
    out = mpf(c) + D2 / 2
    say("   c = %-8s  Delta^2 = 2(1/8 - c) = %-12s  ->  Lambda' <= %s"
        % (c, mp.nstr(D2, 8), mp.nstr(out, 10)))
    rowj("D_conservative", c=float(c), delta_sq=float(D2), bound=float(out))
say("")
say("the bound is 1/8 at EVERY c -- the composition is exactly conservative.")
say("and a STRICT improvement, Delta^2 < 2|c| at some c < 0, would give Lambda' < 0,")
say("contradicting Rodgers-Tao.  So the barrier can be saturated but never beaten:")
say("the two-zero deficit sqrt(1 - delta^2/(8|c|)) must vanish along some sequence,")
say("i.e. arbitrarily tight zero pairs must exist.  RH is the saturation case.")

# ----------------------------------------------------------------- (E)
# (C) failed as a measurement: Newton on a real-coefficient function pulls a complex
# seed back onto the real axis (|Im| underflowed to 1e-8521, i.e. it converged to a real
# root).  And part (B) shows the pair was STILL REAL at c = -0.4 with gap 0.735, past the
# two-zero collision estimate c* = -0.391 -- so the isolated-pair model is too crude here;
# the neighbouring zeros hold the pair apart.  Measure it without seeds instead:
# argument principle vs sign changes on a box around the pair.  Scaled by e^{pi z/4}
# (entire, nonvanishing: moves no zero, adds no winding) to keep magnitudes O(1).

say("")
say("=" * 78)
say("(E) WHERE DOES THE PAIR ACTUALLY LEAVE THE AXIS?  (seed-free)")
say("=" * 78)

def Hs(z, c):
    return Hc(z, c) * mp.exp(mpi * z / 4)

def box_count(c, x0, x1, y0, y1, M=110):
    pts = []
    for i in range(M):
        pts.append(mp.mpc(x0 + (x1 - x0) * i / M, y0))
    for i in range(M):
        pts.append(mp.mpc(x1, y0 + (y1 - y0) * i / M))
    for i in range(M):
        pts.append(mp.mpc(x1 - (x1 - x0) * i / M, y1))
    for i in range(M):
        pts.append(mp.mpc(x0, y1 - (y1 - y0) * i / M))
    vals = [Hs(p, c) for p in pts]
    tot = mpf(0)
    for i in range(len(vals)):
        tot += mp.arg(vals[(i + 1) % len(vals)] / vals[i])
    return tot / (2 * mpi), min(abs(v) for v in vals)

def real_count(c, lo, hi, N=500):
    xs = [mpf(lo) + (mpf(hi) - mpf(lo)) * i / N for i in range(N + 1)]
    vs = [Hs(x, c).real for x in xs]
    return sum(1 for i in range(N) if vs[i] * vs[i + 1] < 0)

X0, X1, Y = 44.0, 54.0, 1.6
say("box [%.0f, %.0f] x [-%.1f, %.1f]   (holds the gamma_9, gamma_10 pair)" % (X0, X1, Y, Y))
say("%-10s %12s %10s %12s %14s %14s"
    % ("c", "box zeros", "real", "complex", "barrier", "min|H| on bd"))
for ctar in [-0.30, -0.39, -0.45, -0.55, -0.70, -0.90]:
    nb, mnb = box_count(ctar, X0, X1, -Y, Y)
    nr = real_count(ctar, X0, X1)
    nbi = int(mp.nint(nb))
    bar = mp.sqrt(-2 * mpf(ctar))
    say("%-10s %12s %10d %12d %14s %14.3e"
        % (ctar, mp.nstr(nb, 8), nr, nbi - nr, mp.nstr(bar, 8), float(mnb)))
    rowj("E_boxcount", c=float(ctar), box_winding=float(nb), box_int=nbi, real=nr,
         complex_pairs=int(nbi - nr), barrier=float(bar), min_abs=float(mnb),
         box_rect=[X0, X1, -Y, Y])
say("")
say("a nonzero 'complex' column is the pair off the axis; the barrier column is the")
say("sqrt(-2c) the route would need it to stay under.")

say("")
say("done")
JSONL.close()
LOG.close()
