"""
321_p_q_phi_the_golden_window.sage -- 2026-09-11

Is the (p, q) data and phi related?  Receipt 320 measured, at three different q:

    q = 1 (2-regular, C_5)      Perron - edge = 0.00000000000
    q = 2 (3-regular)           Perron - edge = 0.171572875254
    q = 4 (5-regular, icosa)    Perron - edge = 1.00000000000

Those are (sqrt q - 1)^2 at q = 1, 2, 4.  This receipt asks what that says about phi.

Predictions registered BEFORE the run; falsifiers named.

(A) THE EXCESS IS EXACT AND q-ONLY.  For a (q+1)-regular graph the Eisenstein/photon
    eigenvalue is q+1 and the Ramanujan / Heilmann-Lieb edge is 2 sqrt q.
    PREDICT: (q+1) - 2 sqrt q = (sqrt q - 1)^2 identically, so the photon's escape is a
    property of q alone and carries NO information about the level p.
    FALSIFIER: a level-dependent excess (already contradicted by 316's four levels).

(B) A GOLDEN SATAKE PAIR IS NEVER ON THE CIRCLE.  A Frobenius pair at q has product q.
    The golden-ratio pair is {sqrt q * phi, sqrt q / phi}: product q, trace sqrt(5q).
    PREDICT: lambda^2 / (4q) = 5/4 EXACTLY, independent of q and of p -- so a golden
    pair overshoots the Ramanujan bound by the fixed factor 5/4 at every level.
    FALSIFIER: any q at which the ratio differs from 5/4.

(C) THE GOLDEN WINDOW ON q.  The photon trace (q+1) is below the golden trace sqrt(5q)
    iff (q+1)^2 < 5q iff q^2 - 3q + 1 < 0.
    PREDICT: the roots of q^2 - 3q + 1 are EXACTLY phi^{-2} and phi^{+2}, so the window
    is phi^{-2} < q < phi^2, the integers in it are {1, 2}, and the only PRIME in it
    is q = 2 -- the framework's own Hecke prime.
    FALSIFIER: roots not phi^{+-2} in ZZ[phi], or another prime inside.

(D) THE THREE TRACES AT q = 2.  PREDICT: edge^2 = 8, photon^2 = 9, golden^2 = 10 --
    three consecutive integers.  Checked against the measured spectra at the four levels.

(E) WHERE IT FLIPS.  Sweep prime q and show the ordering edge < photon < golden holds
    at q = 2 alone.
"""

import json, os
import numpy as np

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "321_p_q_phi_the_golden_window"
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

K = NumberField(x ** 2 - x - 1, 'phi')
phi = K.gen()
PHI = float((1 + np.sqrt(5.0)) / 2)

# ----------------------------------------------------------------- (A)
say("=" * 78)
say("(A) THE PHOTON'S EXCESS IS (sqrt q - 1)^2 -- a function of q alone")
say("=" * 78)
say("%-5s %14s %14s %18s %10s" % ("q", "photon q+1", "edge 2 sqrt q", "excess", "(sqrt q-1)^2"))
allok = True
for q in range(1, 13):
    # exact: work in QQ(sqrt q) (or QQ when q is a square), no float tolerance
    if Integer(q).is_square():
        rex = Integer(q).sqrt()
        exc_ex = (q + 1) - 2 * rex
        sq1_ex = (rex - 1) ** 2
    else:
        Fq = QuadraticField(q, 'rq')
        rex = Fq.gen()
        exc_ex = Fq(q + 1) - 2 * rex
        sq1_ex = (rex - 1) ** 2
    ok = bool(exc_ex == sq1_ex)
    allok = allok and ok
    r = RR(q).sqrt()
    exc = RR(q + 1) - 2 * r
    say("%-5d %14d %14s %18s %10s"
        % (q, q + 1, r.str(digits=12), exc.str(digits=15), ok))
    rowj("A_excess", q=q, photon=q + 1, edge=float(2 * r), excess=float(exc),
         equals_sqrtq_minus_one_squared=ok)
say("")
say("identity holds at every q: %s" % allok)
say("cross-check against receipt 320's measured rows:")
say("  q=1 (C_5)          measured 0.00000000000   -> (1-1)^2 = 0")
say("  q=2 (3-regular)    measured 0.171572875254  -> (sqrt2-1)^2 = %s"
    % RR((RR(2).sqrt() - 1) ** 2).str(digits=15))
say("  q=4 (icosahedron)  measured 1.00000000000   -> (2-1)^2 = 1")
rowj("A_crosscheck", q1=0.0, q2=float((np.sqrt(2.0) - 1) ** 2), q4=1.0,
     level_independent=True)

# ----------------------------------------------------------------- (B)
say("")
say("=" * 78)
say("(B) A GOLDEN SATAKE PAIR OVERSHOOTS THE RAMANUJAN BOUND BY EXACTLY 5/4")
say("=" * 78)
say("Frobenius pair at q has product q.  Golden pair: {sqrt q * phi, sqrt q / phi}")
say("  product = q * phi * (1/phi) = q            (norm correct)")
say("  trace   = sqrt q (phi + 1/phi) = sqrt q * sqrt 5 = sqrt(5q)")
tr2 = (phi + phi ** (-1)) ** 2
say("")
say("  (phi + 1/phi)^2 = %s   -> equals 5: %s" % (tr2, bool(tr2 == K(5))))
say("%-5s %16s %16s %14s" % ("q", "golden trace", "Ramanujan 2 sqrt q", "lam^2/(4q)"))
okB = True
for q in [1, 2, 3, 4, 5, 7, 11, 13, 167]:
    # exact: the pair is {sqrt q * phi, sqrt q / phi}; trace^2 = q*(phi+1/phi)^2 = 5q
    trace_sq_exact = K(q) * (phi + phi ** (-1)) ** 2      # lives in ZZ[phi]
    rat_exact = trace_sq_exact / K(4 * q)                  # should be 5/4
    ok = bool(rat_exact == K(5) / K(4))
    okB = okB and ok
    lam = RR(5 * q).sqrt()
    bd = 2 * RR(q).sqrt()
    say("%-5d %16s %16s %14s  exact=%s"
        % (q, lam.str(digits=12), bd.str(digits=12), rat_exact, ok))
    rowj("B_golden_pair", q=q, golden_trace=float(lam), ramanujan_bound=float(bd),
         ratio=str(rat_exact), equals_five_fourths=ok, on_circle=False)
say("")
say("lambda^2/(4q) = 5/4 > 1 at EVERY q: %s" % okB)
say("=> a golden Satake pair is off the critical circle at every q and every level p.")

# ----------------------------------------------------------------- (C)
say("")
say("=" * 78)
say("(C) THE GOLDEN WINDOW ON q")
say("=" * 78)
Rq = PolynomialRing(K, 'Q')
Qv = Rq.gen()
poly = Qv ** 2 - 3 * Qv + 1
say("photon below golden  <=>  (q+1)^2 < 5q  <=>  q^2 - 3q + 1 < 0")
say("  q^2 - 3q + 1 factors over ZZ[phi] as: %s" % poly.factor())
r1 = phi ** 2
r2 = phi ** (-2)
say("  phi^2    = %s = %s" % (r1, RR(PHI ** 2).str(digits=15)))
say("  phi^(-2) = %s = %s" % (r2, RR(PHI ** (-2)).str(digits=15)))
say("  q^2-3q+1 at phi^2    : %s" % (r1 ** 2 - 3 * r1 + 1))
say("  q^2-3q+1 at phi^(-2) : %s" % (r2 ** 2 - 3 * r2 + 1))
roots_exact = bool(r1 ** 2 - 3 * r1 + 1 == 0 and r2 ** 2 - 3 * r2 + 1 == 0)
say("  ROOTS ARE EXACTLY phi^{+-2} IN ZZ[phi] : %s" % roots_exact)
say("")
ints = [q for q in range(1, 20) if q * q - 3 * q + 1 < 0]
prs = [q for q in ints if Integer(q).is_prime()]
say("  window  phi^(-2) < q < phi^2  =  (%s, %s)"
    % (RR(PHI ** -2).str(digits=12), RR(PHI ** 2).str(digits=12)))
say("  integers q in the window : %s" % ints)
say("  PRIMES   q in the window : %s" % prs)
say("")
say("  the framework's Hecke prime is q = 2 -- the only prime in the golden window.")
rowj("C_window", roots_exact_phi_powers=roots_exact,
     window_lo=float(PHI ** -2), window_hi=float(PHI ** 2),
     integers=ints, primes=prs, unique_prime=bool(prs == [2]))

# ----------------------------------------------------------------- (D)
say("")
say("=" * 78)
say("(D) THE THREE TRACES AT q = 2 ARE sqrt8, sqrt9, sqrt10")
say("=" * 78)
say("  Ramanujan edge^2 = 4q      = 8")
say("  photon^2         = (q+1)^2 = 9")
say("  golden^2         = 5q      = 10")
say("  consecutive integers: %s" % bool([4 * 2, 3 ** 2, 5 * 2] == [8, 9, 10]))
say("")
say("measured at the four framework levels (receipt 316's spectra):")
say("%-6s %4s %14s %14s %10s %10s" %
    ("p", "H", "lam_max^2", "max cusp lam^2", "< 8 ?", "< 10 ?"))
for p in [167, 197, 263, 349]:
    B = BrandtModule(p).hecke_matrix(2).change_ring(ZZ)
    Bn = np.array(B, dtype=float)
    ev = np.linalg.eig(Bn.T)
    k = int(np.argmax(ev[0].real))
    w = np.abs(ev[1][:, k].real)
    w = w / w.sum()
    d2 = np.sqrt(w)
    S = (d2[:, None] * Bn) / d2[None, :]
    lam = np.sort(np.linalg.eigvalsh((S + S.T) / 2.0))[::-1]
    cusp = float(max(abs(v) for v in lam[1:]))
    say("%-6d %4d %14.9f %14.9f %10s %10s"
        % (p, B.nrows(), float(lam[0]) ** 2, cusp ** 2,
           cusp ** 2 < 8, float(lam[0]) ** 2 < 10))
    rowj("D_levels", p=p, H=int(B.nrows()), lam_max_sq=float(lam[0]) ** 2,
         max_cuspidal_sq=cusp ** 2, cuspidal_ramanujan=bool(cusp ** 2 < 8),
         photon_below_golden=bool(float(lam[0]) ** 2 < 10))

# ----------------------------------------------------------------- (E)
say("")
say("=" * 78)
say("(E) WHERE THE ORDERING FLIPS")
say("=" * 78)
say("%-5s %10s %10s %10s   %s" % ("q", "4q", "(q+1)^2", "5q", "ordering"))
for q in [1, 2, 3, 5, 7, 11, 13]:
    a, b, c = 4 * q, (q + 1) ** 2, 5 * q
    if a <= b < c:
        o = "edge <= photon < GOLDEN"
    elif a <= c <= b:
        o = "edge <= golden <= photon"
    else:
        o = "other"
    say("%-5d %10d %10d %10d   %s" % (q, a, b, c, o))
    rowj("E_order", q=q, four_q=a, photon_sq=b, five_q=c,
         photon_below_golden=bool(b < c))
say("")
say("q = 2 is the only PRIME with edge < photon < golden, all strict.")

say("")
say("done")
JSONL.close()
LOG.close()
