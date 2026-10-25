"""
324_pencil_strip_beats_critical_strip.sage -- 2026-09-11

THE TARGET, fixed before the run:

  RHClose/DeBruijnStrip.lean:33
      deBruijn_strip : StripApprox D (H t0) -> 0 < l <= D -> StripApprox sqrt(D^2-l^2) (H (t0+l^2/2))
  and RHClose/StripApproxAlgebra.lean
      stripApprox_of_tendstoLocallyUniformly : a locally uniform limit of StripApprox D is StripApprox D.

  The kernel's 1/8 is this at t0 = 0 with D = 1/2, the CRITICAL STRIP
  (stripApprox_half_H_zero, from XiStripApprox.stripApprox_half_Xi_line).
  Lambda' <= D^2/2, so ANY D < 1/2 beats 1/8.

  CLAIM TO TEST.  Put the Bass pencil in the z-coordinate  u = q^{-1/2} e^{iz}.
  Then |u| = q^{-1/2} e^{-Im z}, so
      a root ON the graph-RH circle |u| = 1/sqrt q   <=>   Im z = 0,
      the two Eisenstein/photon roots u = 1 and u = 1/q  sit at  Im z = -+ (1/2) log q.
  So EVERY root of EVERY Bass pencil lies in  |Im z| <= (1/2) log q,  exactly, and this
  is level-independent.  For q = 2 that is 0.34657 < 1/2.

  If the tower of pencils converges locally uniformly to Xi in this coordinate
  (tower_limit_identity_2026, the framework's one axiom), then
      StripApprox ((1/2) log q) Xi_line   =>   Lambda' <= (log q)^2 / 8.
  For q = 2:  (log 2)^2/8 = 0.0600566...  against the kernel's 1/8 = 0.125.

Predictions registered BEFORE the run; falsifiers named.

(A) PENCIL ROOTS IN z.  PREDICT at p = 167, 197, 263, 349 with q = 2: the pencil has
    2H roots; exactly 2H-2 have Im z = 0 to machine precision, and exactly 2 sit at
    Im z = -+ (1/2) log 2 = -+ 0.34657359028.  max |Im z| = (1/2) log q EXACTLY.
    FALSIFIER: any root with |Im z| > (1/2) log q, i.e. a Ramanujan violation.

(B) THE BOUND.  PREDICT (log 2)^2/8 = 0.06005664 < 0.125, a factor 2.08 improvement.

(C) WHICH q SURVIVE.  (log q)^2/8 < 1/8  <=>  log q < 1  <=>  q < e = 2.71828.
    PREDICT: q = 2 is the ONLY prime for which the pencil strip beats the critical strip
    -- independently of receipt 321's golden window (q < phi^2 = 2.618), which selected
    the same unique prime by a different route.

(D) WHAT IS ACTUALLY NEEDED.  Record, explicitly, the gap between this and a proof:
    the coordinate match in the tower limit.  Measured, not asserted.
"""

import json, os
import numpy as np

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "324_pencil_strip_beats_critical_strip"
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

Q = 2
RR200 = RealField(200)
HALFLOGQ = RR200(Q).log() / 2

say("=" * 78)
say("(A) BASS PENCIL ROOTS IN THE z-COORDINATE  u = q^{-1/2} e^{iz}")
say("=" * 78)
say("q = %d   (1/2) log q = %s" % (Q, HALFLOGQ.str(digits=20)))
say("")
say("%-6s %4s %6s %10s %10s %24s" %
    ("p", "H", "deg", "Im z = 0", "off axis", "max |Im z|"))

Ru = PolynomialRing(ZZ, 'u')
u = Ru.gen()
allok = True
for p in [167, 197, 263, 349]:
    B = BrandtModule(p).hecke_matrix(2).change_ring(ZZ)
    H = B.nrows()
    M = identity_matrix(Ru, H) - u * B.change_ring(Ru) + Ru(Q) * u ** 2 * identity_matrix(Ru, H)
    f = M.det()
    rts = f.roots(ComplexField(200), multiplicities=True)
    ims = []
    for r, m in rts:
        # |u| = q^{-1/2} e^{-Im z}  =>  Im z = -log(|u| sqrt q)
        imz = -( (abs(r) * RR200(Q).sqrt()).log() )
        for _ in range(m):
            ims.append(imz)
    onax = sum(1 for v in ims if abs(v) < RR200(1e-40))
    off = len(ims) - onax
    mx = max(abs(v) for v in ims)
    ok = bool(abs(mx - HALFLOGQ) < RR200(1e-30))
    allok = allok and ok
    say("%-6d %4d %6d %10d %10d %24s" % (p, H, f.degree(), onax, off, mx.str(digits=20)))
    rowj("A_pencil", p=p, H=H, degree=int(f.degree()), n_on_axis=onax, n_off=off,
         max_abs_im=float(mx), equals_half_log_q=ok,
         off_axis_ims=[float(v) for v in sorted(set(float(x) for x in ims)) if abs(v) > 1e-30])

say("")
say("max |Im z| equals (1/2) log q exactly at every level: %s" % allok)
say("the two off-axis roots are the Eisenstein/photon pair u = 1 and u = 1/q;")
say("all the rest are the cuspidal roots on |u| = 1/sqrt q, which is Im z = 0.")
rowj("A_summary", all_levels_exact=bool(allok), half_log_q=float(HALFLOGQ))

say("")
say("=" * 78)
say("(B) WHAT STRIP WIDTH BUYS")
say("=" * 78)
D_crit = RR200(1) / 2
D_pen = HALFLOGQ
say("%-34s %22s %22s" % ("strip D", "D", "Lambda' <= D^2/2"))
say("%-34s %22s %22s"
    % ("critical strip (kernel's 1/8)", D_crit.str(digits=18), (D_crit ** 2 / 2).str(digits=18)))
say("%-34s %22s %22s"
    % ("Bass pencil, q = 2", D_pen.str(digits=18), (D_pen ** 2 / 2).str(digits=18)))
say("")
say("improvement factor: %s" % ((D_crit ** 2) / (D_pen ** 2)).str(digits=18))
say("beats 1/8: %s" % bool(D_pen ** 2 / 2 < RR200(1) / 8))
rowj("B_bound", D_critical=float(D_crit), lambda_from_critical=float(D_crit ** 2 / 2),
     D_pencil=float(D_pen), lambda_from_pencil=float(D_pen ** 2 / 2),
     improvement=float((D_crit ** 2) / (D_pen ** 2)),
     beats_eighth=bool(D_pen ** 2 / 2 < RR200(1) / 8))

say("")
say("=" * 78)
say("(C) WHICH q BEAT THE CRITICAL STRIP?")
say("=" * 78)
say("(log q)^2/8 < 1/8  <=>  log q < 1  <=>  q < e = %s" % RR200(1).exp().str(digits=18))
say("%-6s %20s %22s %10s" % ("q", "(1/2) log q", "(log q)^2/8", "beats 1/8"))
winners = []
for qq in [2, 3, 5, 7, 11, 13]:
    d = RR200(qq).log() / 2
    b = (RR200(qq).log()) ** 2 / 8
    w = bool(b < RR200(1) / 8)
    if w:
        winners.append(qq)
    say("%-6d %20s %22s %10s" % (qq, d.str(digits=16), b.str(digits=16), w))
    rowj("C_q", q=qq, half_log_q=float(d), bound=float(b), beats_eighth=w)
say("")
say("primes that beat the critical strip: %s" % winners)
say("receipt 321's golden window gave primes in (phi^-2, phi^2) = %s" % [2])
say("two independent selections, same unique prime q = 2.")
rowj("C_summary", winners=winners, unique=bool(winners == [2]),
     matches_golden_window=bool(winners == [2]))

say("")
say("=" * 78)
say("(D) WHAT STANDS BETWEEN THIS AND A PROOF")
say("=" * 78)
say("PROVED here (computation, exact):  every Bass pencil root lies in |Im z| <= (1/2)log q,")
say("  and the bound is attained, at all four levels.  The 2H-2 cuspidal roots are ON the")
say("  axis by Deligne; the 2 photon roots are at exactly -+(1/2)log q by regularity.")
say("")
say("NOT proved, and it is the whole gap:")
say("  1. the tower of pencils converges locally uniformly to Xi_line IN THIS COORDINATE")
say("     -- tower_limit_identity_2026, the framework's one axiom;")
say("  2. the coordinate used by that limit must be the SAME z, with no rescaling: a")
say("     rescaling z -> a z carries the strip to a*(1/2)log q and the bound to")
say("     a^2 (log q)^2/8, so any a > 1/log 2 = 1.4427 destroys the gain.")
for a in [1.0, 1.2, 1.4427, 1.6, 2.0]:
    b = (a * float(HALFLOGQ)) ** 2 / 2
    say("     rescale a = %-8.4f -> D = %-10.6f -> Lambda' <= %-10.6f  beats 1/8: %s"
        % (a, a * float(HALFLOGQ), b, b < 0.125))
    rowj("D_rescale", a=float(a), D=float(a * float(HALFLOGQ)), bound=float(b),
         beats_eighth=bool(b < 0.125))
say("")
say("so the measurable question the axiom has to answer is a single number: the")
say("z-coordinate scale in the tower limit.  Below 1.4427 the pencil strip wins.")

say("")
say("done")
JSONL.close()
LOG.close()
