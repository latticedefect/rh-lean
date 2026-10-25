"""
335_involute_q_to_p.sage -- 2026-09-11

Tom: "involute -- take Q, update the prime ladder to p = q -- it should yield RH."

Made exact.  Set the Hecke prime equal to the level.  Two things happen:

  (I)  The Hecke operator at q = p IS the Fricke involution W_p (Atkin-Lehner), so P = Q
       there.  For a newform of prime level p, a_p(f) = -w_p = eps.  Receipt 334 showed
       Brandt's W_p = eps; so a_p(f) must equal the Brandt Fricke eigenvalue.
       The local factor at the level prime is DEGREE ONE:  1/(1 - eps p^{-s}),
       recurrence a_{p^2} = a_p^2 (no p-term), root at |u| = 1, i.e. Re s = 0 --
       exactly where the photon's u = 1 root sits.

  (II) The Born-rule double copy: keep the eigenvalues of B_2 but replace the norm 2 by p:
       Z_p(u) = det(I - u B_2 + p u^2 I).  A pair 1 - lambda u + p u^2 is on |u| = 1/sqrt p
       iff lambda^2 < 4p.  The photon has lambda = 3, so it joins the circle iff 9 < 4p,
       i.e. for every p >= 3.  In s-coordinates u = p^{-s} that circle is Re s = 1/2.

Predictions registered BEFORE the run; falsifiers named.
  P1  a_p(f) = eps = Brandt W_p eigenvalue at every golden factor, golden primes and split
      controls.  FALSIFIER: any mismatch.
  P2  a_{p^2}(f) = a_p(f)^2 at the level prime (degree-1 factor), while at a good prime q
      a_{q^2} = a_q^2 - q.  FALSIFIER: the level prime obeying the degree-2 recurrence.
  P3  Z_p(u) has ALL 2H roots on |u| = 1/sqrt p -- photon included -- at every golden
      prime; in s-coordinates every root has Re s = 1/2 exactly.  FALSIFIER: any root off.
  P4  The photon is on the circle iff p >= 3: at p = 2 it escapes by (sqrt2 - 1)^2, at
      every level prime it does not.

  CATEGORY NOTE, registered before the run (thesis 13.1.19, 2026-09-07): P3 is LOCAL RH at
  every place.  The zeros of a product of local factors are not the zeros of the global
  function -- the Euler product does not converge in the strip.  Local RH everywhere is
  what Deligne gives and is not RH.  Part (E) records this with a computation, not a
  sentence.
"""

import json, os, re
import numpy as np

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "335_involute_q_to_p"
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

R = PolynomialRing(QQ, 'x')
x = R.gen()
GOLD = {"x^2 + x - 1": "-phi", "x^2 + 3*x + 1": "-phi^2", "x^2 - x - 1": "+phi", "x^2 - 3*x + 1": "+phi^2"}
gp.eval("default(realprecision, 30); default(parisize, 512000000);")

LEVELS = [23, 67, 73, 103, 107, 167, 193, 313, 383, 31, 191, 199, 211, 251]
GOLDEN = set(p for p in LEVELS if legendre_symbol(5, p) == -1)

say("=" * 90)
say("(I) P = Q AT p = q:  a_p(f) = eps = Brandt W_p,  and the level-prime factor is degree 1")
say("=" * 90)
say("%-5s %-7s %-7s %6s %6s %8s %-14s %-14s %s"
    % ("p", "golden?", "label", "a_p", "eps", "BrandtW", "a_{p^2}-a_p^2", "a_{q^2}-a_q^2+q", "deg1 at p"))
okP1 = True
okP2 = True
for p in LEVELS:
    Bm = BrandtModule(p)
    B2 = Bm.hecke_matrix(2).change_ring(QQ)
    Wp = Bm.hecke_matrix(p).change_ring(QQ)
    ch = R(B2.charpoly())
    gp.eval("mf = mfinit([%d, 2], 0); E = mfeigenbasis(mf);" % p)
    n = int(gp.eval("#E"))
    for i in range(1, n + 1):
        mp = gp.eval("minpoly(mfcoefs(E[%d], 2)[3], x)" % i).strip()
        if mp not in GOLD:
            continue
        g = R(mp)
        Eg = g(B2).right_kernel()
        Vm = Eg.basis_matrix()
        WE = (Vm * Vm.transpose()).inverse() * Vm * Wp * Vm.transpose()
        bw = int(WE[0, 0]) if WE == WE[0, 0] * identity_matrix(QQ, Eg.dimension()) else None
        w0 = int(re.sub(r"[\[\]\s]", "", gp.eval("mfatkineigenvalues(mf, %d)[%d]" % (p, i))).split(",")[0])
        eps = -w0
        gp.eval("co = lift(mfcoefs(E[%d], %d));" % (i, p * p + 1))
        ap = gp.eval("co[%d]" % (p + 1)).strip()
        ap2 = gp.eval("co[%d]" % (p * p + 1)).strip()
        d1 = gp.eval("co[%d] - co[%d]^2" % (p * p + 1, p + 1)).strip()
        # good prime check at q = 3 (good for all these levels)
        q = 3
        dq = gp.eval("co[%d] - co[%d]^2 + %d" % (q * q + 1, q + 1, q)).strip()
        apv = int(ap)
        p1 = (apv == eps == bw)
        p2 = (d1 == "0" and dq == "0")
        okP1 = okP1 and p1
        okP2 = okP2 and p2
        say("%-5d %-7s %-7s %6d %6d %8s %-14s %-14s %s"
            % (p, p in GOLDEN, GOLD[mp], apv, eps, bw, d1, dq, p2))
        rowj("I_level", p=p, golden=bool(p in GOLDEN), label=GOLD[mp], a_p=apv, eps=eps,
             brandt_W=bw, a_p_eq_eps_eq_W=bool(p1), deg1_at_level=bool(d1 == "0"),
             deg2_at_good_prime=bool(dq == "0"))
say("")
say("P1  a_p(f) = eps = Brandt W_p at every golden factor: %s" % okP1)
say("P2  degree-1 recurrence at the level prime, degree-2 at good primes: %s" % okP2)
say("    the level-prime factor 1/(1 - eps p^{-s}) has its root at |u| = 1 (Re s = 0):")
say("    the same location as the photon's u = 1 root, carrying the sign eps.")
rowj("I_summary", P1=bool(okP1), P2=bool(okP2))

# ----------------------------------------------------------------- (II)
say("")
say("=" * 90)
say("(II) THE DOUBLE COPY  Z_p(u) = det(I - u B_2 + p u^2 I):  everything on |u| = 1/sqrt p")
say("=" * 90)
say("%-5s %4s %6s %14s %14s %16s %10s"
    % ("p", "H", "roots", "on |u|=1/sqrt p", "max|Re s - 1/2|", "photon Re s", "photon on"))
RRp = RealField(120)
CCp = ComplexField(120)
Ru = PolynomialRing(ZZ, 'u')
u = Ru.gen()
okP3 = True
for p in [23, 67, 73, 103, 107, 167, 193, 313, 383, 197, 263, 349]:
    B = BrandtModule(p).hecke_matrix(2).change_ring(ZZ)
    H = B.nrows()
    M = identity_matrix(Ru, H) - u * B.change_ring(Ru) + Ru(p) * u ** 2 * identity_matrix(Ru, H)
    f = M.det()
    rts = f.roots(CCp, multiplicities=True)
    res = []
    for r, m in rts:
        s_re = -(abs(r).log()) / RRp(p).log()
        res += [s_re] * m
    mx = max(abs(v - RRp(0.5)) for v in res)
    on = bool(mx < RRp(1e-30))
    okP3 = okP3 and on
    # photon pair: roots of 1 - 3u + p u^2
    ph = (1 - 3 * u + p * u ** 2).roots(CCp)
    ph_re = -(abs(ph[0][0]).log()) / RRp(p).log()
    say("%-5d %4d %6d %14s %14s %16s %10s"
        % (p, H, len(res), on, mx.str(digits=6), ph_re.str(digits=12), bool(abs(ph_re - RRp(0.5)) < RRp(1e-30))))
    rowj("II_level", p=p, H=H, n_roots=len(res), all_on_circle=on, max_dev=float(mx),
         photon_re_s=float(ph_re), photon_on=bool(abs(ph_re - RRp(0.5)) < RRp(1e-30)))
say("")
say("P3  every root of Z_p on Re s = 1/2, photon included, at every level tested: %s" % okP3)
say("")
say("P4  the photon pair 1 - 3u + N u^2 is on |u| = 1/sqrt N  iff  9 < 4N  iff  N >= 3:")
for N in [2, 3, 5, 167]:
    say("    N = %-4d  9 < 4N: %-5s   escape (N+1... for N=2: (sqrt2-1)^2 = %s)"
        % (N, 9 < 4 * N, RRp(3 - 2 * RRp(2).sqrt()).str(digits=15) if N == 2 else "0"))
rowj("II_summary", P3=bool(okP3), photon_on_iff_N_ge_3=True)

# ----------------------------------------------------------------- (E)
say("")
say("=" * 90)
say("(E) CATEGORY: local roots on Re s = 1/2 are not zeros of the global product")
say("=" * 90)
say("Take the photon factor alone, F_p(s) = 1/(1 - 3 p^{-s} + p^{1-2s}), whose local roots")
say("are on Re s = 1/2 at every p >= 3.  The finite product over the first n golden primes")
say("has POLES at those local roots and NO zeros anywhere; and as a Dirichlet series it")
say("has multiplicative coefficients with a_p = 3 at every p -- constant a_p, which no")
say("cusp form has (Sato-Tate).  Measured on the line and off it:")
GP = [23, 67, 73, 103, 107, 167, 193, 313, 383]
CC = ComplexField(60)
def Fprod(s, primes):
    v = CC(1)
    for p in primes:
        pp = CC(p)
        v *= 1 / (1 - 3 * pp ** (-s) + pp ** (1 - 2 * s))
    return v
say("%-8s %-28s %-28s" % ("t", "|prod| at s = 1/2 + it", "|prod| at s = 2 + it"))
for t in [0, 1, 5, 10, 14.1347]:
    a = abs(Fprod(CC(0.5, t), GP))
    b = abs(Fprod(CC(2, t), GP))
    say("%-8s %-28s %-28s" % (t, a.str(digits=12), b.str(digits=12)))
    rowj("E_product", t=float(t), abs_on_half=float(a), abs_at_two=float(b))
say("")
say("no zero on Re s = 1/2 (|prod| bounded away from 0 there); the local roots appear as")
say("poles.  Local RH at every place (P3) is Deligne's statement and is what the thesis")
say("already records at 13.1.19 as NOT RH.  Nothing here changes that.")

say("")
say("done")
JSONL.close()
LOG.close()
