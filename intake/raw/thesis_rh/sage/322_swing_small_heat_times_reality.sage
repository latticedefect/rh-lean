"""
322_swing_small_heat_times_reality.sage -- 2026-09-11

DIRECT SWING at the kernel's remaining quantity.

Correction to the framing of the previous turn: "exhibit c < 0 in ApproxTimes" is
IMPOSSIBLE, not merely hard -- Rodgers-Tao (2020) proved Lambda >= 0.  Since the kernel
has RH <-> LambdaDN Phi <= 0 (NewmanGeneral.lean:880), and ApproxTimes is upward closed
(approxTimesK_upward), the correct target is

    RH   <=>   ApproxTimes contains EVERY t > 0   <=>   Lambda' = 0.

The kernel already owns [1/8, infty) (lambdaDN_Phi_le_eighth, via the critical strip
Delta = 1/2 in c + Delta^2/2).  THE WHOLE REMAINING PROBLEM IS THE INTERVAL (0, 1/8).

This receipt attacks that interval numerically, two ways, with the classical

    Phi(u) = sum_{n>=1} (2 pi^2 n^4 e^{9u/2} - 3 pi n^2 e^{5u/2}) exp(-pi n^2 e^{2u})
    H_t(z) = 2 int_0^infty e^{t u^2} Phi(u) cos(z u) du,      H_0 proportional to Xi.

Predictions registered BEFORE the run; falsifiers named.

(A) IMPLEMENTATION CHECKS.  PREDICT: Phi is even (Phi(-u) = Phi(u), the theta functional
    equation) and Phi > 0.  FALSIFIER: evenness residual above quadrature error.

(B) H_0 REPRODUCES THE RIEMANN ZEROS.  PREDICT: the real zeros of H_0 on (0, 26) are
    14.134725142, 21.022039639, 25.010857580.  FALSIFIER: any mismatch -- that would
    mean the Phi or the normalisation is wrong and nothing below counts.

(C) THE SWING.  For t in {0, 0.001, 0.01, 0.05, 0.125}: count ALL zeros of H_t in the
    box [0,26] x [-3,3] by the argument principle, and count the REAL ones by sign
    change.  PREDICT (this is RH on the window): the two counts agree at every t > 0,
    including t far below 1/8.  FALSIFIER: a strictly larger box count at some t > 0 --
    that is a genuine non-real zero of H_t and, for t > 0, would disprove RH.

(D) JENSEN HYPERBOLICITY.  gamma_m(t) = 2 int u^{2m} e^{t u^2} Phi(u) du / (2m)! ;
    J^{d,n}(X) = sum_j C(d,j) gamma_{n+j} X^j.  Hyperbolicity of every J^{d,n} is
    equivalent to RH (Polya; Griffin-Ono-Rolen-Zagier).  PREDICT: hyperbolic for all
    tested (d, n) at every t >= 0, with NO positive threshold in t.
    FALSIFIER: a d and n whose minimal hyperbolic t is bounded away from 0.
"""

import json, os
import numpy as np
from mpmath import mp, mpf, exp as mexp, cos as mcos, pi as mpi, sqrt as msqrt

mp.dps = 30

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "322_swing_small_heat_times_reality"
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

# ----------------------------------------------------------------- Phi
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

say("=" * 78)
say("(A) IMPLEMENTATION CHECKS ON Phi")
say("=" * 78)
say("%-8s %26s %26s %12s" % ("u", "Phi(u)", "Phi(-u)", "rel diff"))
maxrel = 0.0
for u in [0.25, 0.5, 0.75, 1.0, 1.25]:
    p, m = Phi(u), Phi(-u)
    rel = abs((p - m) / p)
    maxrel = max(maxrel, float(rel))
    say("%-8.2f %26s %26s %12.2e"
        % (u, mp.nstr(p, 18), mp.nstr(m, 18), float(rel)))
    rowj("A_even", u=float(u), phi=float(p), phi_neg=float(m), rel=float(rel))
say("")
say("max relative evenness defect (%d series terms): %.3e" % (NTERM, maxrel))
pos = all(Phi(u) > 0 for u in [0.0, 0.2, 0.5, 1.0, 1.5, 2.0, 2.5])
say("Phi > 0 on the sampled range: %s   (kernel: PhiPositivity.phiNonneg_holds)" % pos)
rowj("A_summary", max_even_defect=maxrel, positive=bool(pos), n_terms=NTERM)

# ----------------------------------------------------------------- quadrature
# Two conditioning repairs on the first pass of this receipt:
#
# (i) float64 Gauss-Legendre NODES inside an mpmath integral cap the whole computation
#     at ~1e-16 relative no matter what mp.dps says.  Xi(25) ~ 3e-9 against an O(0.25)
#     integrand needs nine digits of cancellation, so gamma_3 came out 2.8e-9 off.
#     Nodes are now Newton-refined to working precision from the float64 seeds.
#
# (ii) |H_t| decays like e^{-pi z/4}, so at the right edge of the box it fell to 4e-16 --
#      the noise floor -- and the sign scan reported ELEVEN real zeros below 52 where
#      there are ten.  Everything below now uses the scaled  Hs(z) = H_t(z) e^{pi z/4}.
#      e^{pi z/4} is entire and nonvanishing, so it moves no zero and adds no winding.
mp.dps = 40
NQ = 170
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

def Ht(z, t):
    """H_t(z) = 2 int_0^L e^{t u^2} Phi(u) cos(z u) du   (Phi even)."""
    s = mp.mpc(0)
    tt = mpf(t)
    for u, w, pv in zip(U, W, PHIV):
        s += w * pv * mexp(tt * u * u) * mp.cos(z * u)
    return 2 * s

def Hs(z, t):
    """scaled: H_t(z) * e^{pi z/4}.  Same zeros, same winding, O(1) magnitude."""
    return Ht(z, t) * mp.exp(mpi * z / 4)

# ----------------------------------------------------------------- (B)
say("")
say("=" * 78)
say("(B) DOES H_0 REPRODUCE THE RIEMANN ZEROS?")
say("=" * 78)
KNOWN = [mpf('14.134725141734693790'), mpf('21.022039638771554993'),
         mpf('25.010857580145688763'), mpf('30.424876125859513210'),
         mpf('32.935061587739189691'), mpf('37.586178158825671257'),
         mpf('40.918719012147495187'), mpf('43.327073280914999519'),
         mpf('48.005150881167159727'), mpf('49.773832477672302182')]

def real_zeros(t, lo, hi, N=1300):
    xs = [mpf(lo) + (mpf(hi) - mpf(lo)) * i / N for i in range(N + 1)]
    vs = [Hs(x, t).real for x in xs]
    out = []
    for i in range(N):
        if vs[i] == 0:
            out.append(xs[i])
        elif vs[i] * vs[i + 1] < 0:
            a, b = xs[i], xs[i + 1]
            fa = vs[i]
            for _ in range(80):
                m = (a + b) / 2
                fm = Hs(m, t).real
                if fm == 0:
                    a = b = m
                    break
                if fa * fm > 0:
                    a, fa = m, fm
                else:
                    b = m
            out.append((a + b) / 2)
    return out

z0 = real_zeros(0.0, 1.0, 52.0, N=1700)
say("real zeros of H_0 on (1, 52): %d found   (known count below 52: %d)"
    % (len(z0), len(KNOWN)))
say("%-4s %26s %26s %12s" % ("k", "computed", "known gamma_k", "abs diff"))
okB = True
for i, zz in enumerate(z0[:len(KNOWN)]):
    d = abs(zz - KNOWN[i])
    okB = okB and (d < mpf('1e-9'))
    say("%-4d %26s %26s %12.2e"
        % (i + 1, mp.nstr(zz, 18), mp.nstr(KNOWN[i], 18), float(d)))
    rowj("B_zero", k=i + 1, computed=float(zz), known=float(KNOWN[i]), diff=float(d))
say("")
say("H_0 reproduces gamma_1..gamma_3 to < 1e-9: %s" % okB)
rowj("B_summary", n_found=len(z0), matches_known=bool(okB))

# ----------------------------------------------------------------- (C)
say("")
say("=" * 78)
say("(C) THE SWING -- all zeros of H_t in [0,52] x [-3,3], for t well below 1/8")
say("=" * 78)

def box_count(t, x0, x1, y0, y1, M=140):
    """argument principle on the rectangle boundary."""
    pts = []
    for i in range(M):
        pts.append(mp.mpc(x0 + (x1 - x0) * i / M, y0))
    for i in range(M):
        pts.append(mp.mpc(x1, y0 + (y1 - y0) * i / M))
    for i in range(M):
        pts.append(mp.mpc(x1 - (x1 - x0) * i / M, y1))
    for i in range(M):
        pts.append(mp.mpc(x0, y1 - (y1 - y0) * i / M))
    vals = [Hs(p, t) for p in pts]
    tot = mpf(0)
    for i in range(len(vals)):
        a, b = vals[i], vals[(i + 1) % len(vals)]
        d = mp.arg(b / a)
        tot += d
    return tot / (2 * mpi), min(abs(v) for v in vals)

say("%-9s %10s %10s %10s %12s %s"
    % ("t", "box zeros", "real", "match", "min|H| on bd", "all real in box"))
TS = [0.125, 0.05, 0.01, 0.001, 0.0]
for t in TS:
    n_box, mnb = box_count(t, 0.0, 52.0, -3.0, 3.0, M=170)
    rz = real_zeros(t, 0.05, 52.0, N=1700)
    nb = int(mp.nint(n_box))
    ok = (nb == len(rz))
    say("%-9s %10s %10d %10s %12.3e %s"
        % (t, mp.nstr(n_box, 8), len(rz), nb == len(rz), float(mnb), ok))
    rowj("C_swing", t=float(t), box_count=float(n_box), box_count_int=nb,
         real_count=len(rz), all_real=bool(ok), min_abs_boundary=float(mnb),
         zeros=[float(z) for z in rz])
say("")
say("(the box holds z and -z is outside it; H_t is even, so each real zero counts once)")

# ----------------------------------------------------------------- (D)
say("")
say("=" * 78)
say("(D) JENSEN POLYNOMIAL HYPERBOLICITY")
say("=" * 78)

def gammas(t, K):
    g = []
    tt = mpf(t)
    for m in range(K + 1):
        s = mpf(0)
        for u, w, pv in zip(U, W, PHIV):
            s += w * pv * mexp(tt * u * u) * u ** (2 * m)
        g.append(2 * s / mp.factorial(2 * m))
    return g

say("%-9s %4s %6s %10s %12s" % ("t", "d", "n range", "tested", "non-hyperbolic"))
for t in TS:
    G = gammas(t, 42)
    bad = []
    tested = 0
    for d in range(2, 11):
        for n in range(0, 42 - d):
            co = [mp.binomial(d, j) * G[n + j] for j in range(d + 1)]
            p = np.polynomial.polynomial.Polynomial([float(c) for c in co])
            rts = p.roots()
            tested += 1
            if np.max(np.abs(rts.imag) / np.maximum(np.abs(rts), 1e-300)) > 1e-8:
                bad.append((d, n))
    say("%-9s %4s %6s %10d %12d" % (t, "2-10", "0-41", tested, len(bad)))
    rowj("D_jensen", t=float(t), d_min=2, d_max=10, tested=tested,
         n_non_hyperbolic=len(bad), failures=[[int(a), int(b)] for a, b in bad[:20]],
         all_hyperbolic=bool(len(bad) == 0))

say("")
say("done")
JSONL.close()
LOG.close()
