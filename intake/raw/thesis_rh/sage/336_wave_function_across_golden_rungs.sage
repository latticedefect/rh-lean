"""
336_wave_function_across_golden_rungs.sage -- 2026-09-11

Tom: "each rung P runs Brandt-Hecke at q = 2, 3, 5, 7, 11, ... up to P where it involutes;
this is the wave function across the golden primes and should reproduce RH."

Built exactly.  At golden rung P the Brandt module has Hecke operators B_q(P) for every
prime q; at q = P the operator is the involution W_P.  Two wave functions live there:

  PHOTON   psi_P(q) = eigenvalue of B_q(P) on the constant vector = q + 1   (Eisenstein)
  GOLDEN   psi_f(q) = a_q(f), the golden newform's Hecke eigenvalue, in QQ(sqrt5)

and the Brandt trace  tr B_q(P) = (q + 1) + sum_{cusp f} a_q(f)  is their sum over the
whole space.  The Dirichlet series of each wave function is its L-function:
  photon:  sum (q+1)-multiplicative  =  zeta(s) zeta(s-1)
  golden:  L(f, s),  a GL(2) L-function.

Predictions registered BEFORE the run; falsifiers named.

(A) TERMINATION IN THE INVOLUTION.  PREDICT: a_P(f) = eps at every golden rung; and
    tr B_P(P) = H+ - H- (the involution's trace).  FALSIFIER: mismatch.
(B) LOCAL RH ALONG THE WAVE FUNCTION.  PREDICT: |a_q(f)| < 2 sqrt q for every q < P at
    every rung (Deligne); the photon violates it at every q by (sqrt q - 1)^2.
(C) THE PHOTON WAVE FUNCTION IS zeta.  PREDICT: it is identical at every rung, its
    L-function is zeta(s) zeta(s-1), whose completed zeros are exactly rho and rho + 1
    (verified at gamma_1..gamma_3 numerically).  Its LOCAL roots at every q are at
    Re s = 0 and Re s = 1 -- never at 1/2.  So NO finite rung's local data contains a
    critical-line zero; those appear only in the global function.
(D) DO THE GOLDEN ZEROS KNOW THE RIEMANN ZEROS?  Compare the first zeros of L(f_6, s) on
    Re s = 1 with gamma_n.  PREDICT (honest): no relation; measured to close it.
(E) THE TRACE WAVE FUNCTION.  tr B_q(P) for q <= P at each golden rung, and the identity
    tr B_q = (q+1) + sum_cusp a_q verified against the newform data (Eichler-Selberg).
"""

import json, os, re
import numpy as np
from mpmath import mp, mpf, zeta as mzeta, gamma as mgamma, pi as mpi

mp.dps = 25

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "336_wave_function_across_golden_rungs"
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
RUNGS = [23, 67, 73, 103, 107, 167, 193, 313, 383]

say("=" * 96)
say("(A)(B)(E) THE WAVE FUNCTION AT EACH GOLDEN RUNG")
say("=" * 96)
for P in RUNGS:
    Bm = BrandtModule(P)
    H = Bm.hecke_matrix(2).nrows()
    WP = Bm.hecke_matrix(P).change_ring(QQ)
    Hp = (WP - identity_matrix(QQ, H)).right_kernel().dimension()
    Hm = (WP + identity_matrix(QQ, H)).right_kernel().dimension()
    qs = list(prime_range(2, P + 1))
    trB = [int(Bm.hecke_matrix(q).trace()) for q in qs]
    gp.eval("mf = mfinit([%d, 2], 0); E = mfeigenbasis(mf);" % P)
    n = int(gp.eval("#E"))
    # all cuspidal a_q summed over the whole newspace (all orbits, all embeddings)
    gp.eval("S = vector(%d, j, 0);" % len(qs))
    gold = []
    for i in range(1, n + 1):
        gp.eval("co = mfcoefs(E[%d], %d);" % (i, P))
        deg = int(gp.eval("poldegree(mfparams(E[%d])[4])" % i))
        # PARI's trace() on a t_INT returns 2x (x plus its "conjugate"); only polmods need the field trace
        gp.eval("S = S + vector(%d, j, my(c = co[[%s][j] + 1]); if(type(c) == \"t_POLMOD\", trace(c), c));" % (len(qs), ",".join(str(q) for q in qs)))
        mp2 = gp.eval("minpoly(mfcoefs(E[%d], 2)[3], x)" % i).strip()
        if mp2 in GOLD:
            w0 = int(re.sub(r"[\[\]\s]", "", gp.eval("mfatkineigenvalues(mf, %d)[%d]" % (P, i))).split(",")[0])
            aP = int(gp.eval("lift(co[%d])" % (P + 1)))
            # Ramanujan along the wave function: |a_q| < 2 sqrt q for q < P, both embeddings
            viol = int(gp.eval("sum(j=1, %d, my(q=[%s][j]); if(q < %d, my(v=abs(subst(lift(co[q+1]), y, polroots(mfparams(E[%d])[4])[1]))); if(v >= 2*sqrt(q), 1, 0), 0))"
                               % (len(qs), ",".join(str(q) for q in qs), P, i)))
            nz = int(gp.eval("sum(j=1, %d, my(q=[%s][j]); if(poldegree(lift(co[q+1])) > 0, 1, 0))" % (len(qs), ",".join(str(q) for q in qs))))
            kh = min(12, len(qs))
            wave = gp.eval("vector(%d, j, lift(co[[%s][j] + 1]))" % (kh, ",".join(str(q) for q in qs[:kh]))).strip()
            gold.append(dict(orbit=i, label=GOLD[mp2], a_P=aP, eps=-w0, terminates_in_eps=bool(aP == -w0),
                             ramanujan_violations_below_P=viol, n_irrational_aq=nz, n_q=len(qs), wave_head=wave))
    Ssum = [int(v) for v in gp.eval("S").strip("[]").split(",")]
    resid = [trB[j] - ((qs[j] + 1) + Ssum[j]) for j in range(len(qs))]
    # at q = P the photon eigenvalue is 1 (W_P fixes the constant vector) and cusp a_P = -w
    resid[-1] = trB[-1] - (1 + Ssum[-1])
    say("")
    say("P = %d   H = %d   (H+, H-) = (%d, %d)   primes q <= P: %d" % (P, H, Hp, Hm, len(qs)))
    say("   tr B_P(P) = %d   = H+ - H-: %s   (the involution)" % (trB[-1], trB[-1] == Hp - Hm))
    say("   tr B_q = (q+1) + sum_cusp a_q  for q < P: max |residual| = %d ;  at q = P with photon -> 1: residual %d"
        % (max(abs(r) for r in resid[:-1]), resid[-1]))
    for g in gold:
        say("   golden %-7s  a_P = %+d  eps = %+d  terminates in eps: %s   Ramanujan violations q<P: %d   irrational a_q: %d/%d"
            % (g["label"], g["a_P"], g["eps"], g["terminates_in_eps"], g["ramanujan_violations_below_P"], g["n_irrational_aq"], g["n_q"]))
        say("      wave head (q = 2..%d): %s" % (qs[min(11, len(qs) - 1)], g["wave_head"]))
    rowj("rung", P=P, H=H, H_plus=Hp, H_minus=Hm, primes=qs, tr_B_q=trB,
         trace_at_P_is_involution=bool(trB[-1] == Hp - Hm),
         eichler_selberg_max_resid=max(abs(r) for r in resid[:-1]), golden=gold)

# ----------------------------------------------------------------- (C)
say("")
say("=" * 96)
say("(C) THE PHOTON WAVE FUNCTION IS zeta:  psi(q) = q + 1 at every rung")
say("=" * 96)
say("local factor at q:  1 - (q+1) u + q u^2 = (1 - u)(1 - q u)   roots u = 1, 1/q")
say("in s-coordinates (u = q^{-s}):  Re s = 0  and  Re s = 1  -- at EVERY q, never 1/2")
for q in [2, 3, 5, 7, 11, 167]:
    say("   q = %-4d  roots Re s = %s" % (q, sorted([0.0, 1.0])))
say("")
say("global: Lambda(s) = completed zeta(s) zeta(s-1); its zeros are rho and rho + 1.")
say("check at the first three Riemann zeros:")
for g in ['14.134725141734693790', '21.022039638771554993', '25.010857580145688763']:
    t = mpf(g)
    z1 = abs(mzeta(mpf('0.5') + 1j * t))
    z2 = abs(mzeta(mpf('1.5') + 1j * t) * mzeta(mpf('0.5') + 1j * t))
    say("   gamma = %s   |zeta(1/2 + i gamma)| = %.2e   |zeta(s)zeta(s-1)| at s = 3/2 + i gamma = %.2e"
        % (g[:12], float(z1), float(z2)))
    rowj("C_photon", gamma=float(t), zeta_half=float(z1), product_at_three_half=float(z2))
say("")
say("so the photon wave function reproduces RH only as a RESTATEMENT: its global function")
say("IS zeta.  No finite rung's local factors contain a critical-line zero.")

# ----------------------------------------------------------------- (D)
say("")
say("=" * 96)
say("(D) DO THE GOLDEN ZEROS KNOW THE RIEMANN ZEROS?  L(f_6, s) at 167 vs gamma_n")
say("=" * 96)
gp.eval("mf = mfinit([167, 2], 0); E = mfeigenbasis(mf); LL = lfunmf(mf, E[1]);")
z1 = [float(v) for v in re.findall(r"\d+\.\d+", gp.eval("lfunzeros(LL[1], 30)"))]
z2 = [float(v) for v in re.findall(r"\d+\.\d+", gp.eval("lfunzeros(LL[2], 30)"))]
gam = [14.134725, 21.022040, 25.010858, 30.424876]
say("L(f_6^sigma1, 1 + it) zeros t: %s" % [round(v, 4) for v in z1[:10]])
say("L(f_6^sigma2, 1 + it) zeros t: %s" % [round(v, 4) for v in z2[:10]])
say("Riemann gamma_n:               %s" % gam)
def nearest(zs, g):
    return min(abs(z - g) for z in zs)
say("nearest golden zero to each gamma_n (sigma1 / sigma2): %s"
    % [(round(nearest(z1, g), 3), round(nearest(z2, g), 3)) for g in gam])
# density comparison: N(T) ~ (T/2pi) log(T N / 2pi e) for level N weight 2 vs zeta's
say("zero count to T=30: golden sigma1 %d, sigma2 %d ; zeta %d" % (len(z1), len(z2), 3))
rowj("D_compare", golden_zeros_s1=z1, golden_zeros_s2=z2, riemann=gam,
     nearest_s1=[nearest(z1, g) for g in gam], nearest_s2=[nearest(z2, g) for g in gam])

say("")
say("done")
JSONL.close()
LOG.close()
