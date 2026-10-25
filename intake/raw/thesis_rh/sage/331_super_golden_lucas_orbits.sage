"""
331_super_golden_lucas_orbits.sage -- 2026-09-11

Receipt 330(C): at exactly seven levels below 400 the WHOLE Fricke-odd space is golden --
charpoly(B_2 | odd) is a product of golden quadratics:  67, 73, 103, 107, 167, 191, 251.
Call these the SUPER GOLDEN levels.  Tom: the Lucas structure and the involutions found
at 167 should hold at all of them.

The golden sector's trace is exact:
    roots -phi,   1/phi     (x^2 +  x - 1):  sum of d-th powers = (-1)^d L_d
    roots -phi^2, -phi^-2   (x^2 + 3x + 1):  sum of d-th powers = (-1)^d L_{2d}
so  tr(B_2^d) = 3^d + (-1)^d * (golden Lucas term) + tr(even-cuspidal block ^ d),
and Bowen-Lanford's orbit counts  pi_d = (1/d) sum_{e|d} mu(d/e) tr(B_2^e)  split linearly
into photon + golden + even-cuspidal pieces.

Predictions registered BEFORE the run; falsifiers named.

(A) PREDICT: at every super golden level, tr(B_2^d) - 3^d - (-1)^d (L_d or L_{2d} or both)
    equals tr(M_even^d) EXACTLY for d = 1..12, where M_even is B_2 restricted to the
    Fricke-even cuspidal space.  FALSIFIER: any nonzero residual.

(B) PREDICT: the full pi_d are nonnegative integers (Bowen-Lanford, receipt 310c) and at
    167 equal 4, 23, 10, 57, 56, 294, 348, 1633, 2380, 10138 for d = 1..10.
    Record the golden piece pi_d^gold = (1/d) sum mu(d/e) (-1)^e L_{ke} at each level.

(C) THE p-INVOLUTION.  PREDICT: tr((W_p B_2)^d) has golden term +L_{kd} with NO sign,
    at every super golden level -- W_p flips the golden sign, and only that.

(D) THE KREIN INVOLUTION.  Signature of the Krein form K = D B_2 restricted to the golden
    eigenspace, at each super golden level.  Registered as a QUESTION: is the golden
    sector Krein-negative (inside the 7- at 167), Krein-positive, or mixed?

(E) Are all seven golden primes?  330 showed 191 and 251 are split.  Record it.
"""

import json, os
import numpy as np

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "331_super_golden_lucas_orbits"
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

R = PolynomialRing(QQ, 'x')
x = R.gen()
G1 = x ** 2 + x - 1
G2 = x ** 2 + 3 * x + 1
SUPER = [67, 73, 103, 107, 167, 191, 251]
DMAX = 12

def lucas(n):
    a, b = 2, 1
    for _ in range(n):
        a, b = b, a + b
    return a

def restrict(B, V):
    Vm = V.basis_matrix()
    return (Vm * Vm.transpose()).inverse() * Vm * B * Vm.transpose()

def mobius_orbits(traces):
    out = []
    for d in range(1, len(traces) + 1):
        s = sum(moebius(d // e) * traces[e - 1] for e in divisors(d))
        out.append(s / d)
    return out

REF167 = [4, 23, 10, 57, 56, 294, 348, 1633, 2380, 10138]

for p in SUPER:
    Bm = BrandtModule(p)
    B2 = Bm.hecke_matrix(2).change_ring(QQ)
    Wp = Bm.hecke_matrix(p).change_ring(QQ)
    H = B2.nrows()
    I = identity_matrix(QQ, H)
    odd = (Wp + I).right_kernel()
    even = (Wp - I).right_kernel()
    Mo = restrict(B2, odd)
    Me = restrict(B2, even)
    cho = R(Mo.charpoly())
    leg = int(legendre_symbol(5, p))
    # which golden factors, with multiplicity
    k1 = 0
    k2 = 0
    rem = cho
    while rem % G1 == 0:
        rem = rem // G1
        k1 += 1
    while rem % G2 == 0:
        rem = rem // G2
        k2 += 1
    say("=" * 78)
    say("p = %d   (5/p) = %+d   H = %d   odd dim = %d   charpoly(B_2|odd) = %s"
        % (p, leg, H, odd.dimension(), cho.factor()))
    say("   golden content: %d x (x^2+x-1)  +  %d x (x^2+3x+1)   residual degree %d"
        % (k1, k2, rem.degree()))
    # even block: remove photon
    che = R(Me.charpoly())
    say("   charpoly(B_2|even) = (x-3) * %s" % (che // (x - 3)).factor() if che % (x - 3) == 0 else "   even block lacks x-3 ??")

    # (A) traces
    say("")
    say("   (A) tr(B_2^d) = 3^d + (-1)^d [%d L_d + %d L_2d] + tr(even_cusp^d)" % (k1, k2))
    say("   %-4s %12s %8s %12s %12s %8s" % ("d", "tr B_2^d", "3^d", "golden", "even", "resid"))
    trB = []
    okA = True
    Bp = I
    Mep = identity_matrix(QQ, even.dimension())
    for d in range(1, DMAX + 1):
        Bp = Bp * B2
        Mep = Mep * Me
        t = Bp.trace()
        g = (-1) ** d * (k1 * lucas(d) + k2 * lucas(2 * d))
        te = Mep.trace() - 3 ** d          # even block includes the photon; strip it
        resid = t - 3 ** d - g - te
        okA = okA and (resid == 0)
        trB.append(t)
        if d <= 8:
            say("   %-4d %12s %8s %12s %12s %8s" % (d, t, 3 ** d, g, te, resid))
        rowj("A_trace", p=p, d=d, trace=int(t), photon=int(3 ** d), golden=int(g),
             even_cusp=int(te), residual=int(resid))
    say("   exact for d = 1..%d: %s" % (DMAX, okA))

    # (B) orbits
    pi_full = mobius_orbits(trB)
    pi_gold = mobius_orbits([(-1) ** d * (k1 * lucas(d) + k2 * lucas(2 * d)) for d in range(1, DMAX + 1)])
    pi_phot = mobius_orbits([3 ** d for d in range(1, DMAX + 1)])
    ints = all(v in ZZ for v in pi_full)
    nonneg = all(v >= 0 for v in pi_full)
    say("")
    say("   (B) prime flip-orbits pi_d (Bowen-Lanford), d = 1..10")
    say("       full   : %s" % [int(v) for v in pi_full[:10]])
    say("       photon : %s" % [int(v) for v in pi_phot[:10]])
    say("       golden : %s" % [str(v) for v in pi_gold[:10]])
    say("       integers %s   nonnegative %s" % (ints, nonneg))
    if p == 167:
        say("       receipt 310c reference: %s   match: %s"
            % (REF167, [int(v) for v in pi_full[:10]] == REF167))
    rowj("B_orbits", p=p, pi_full=[int(v) for v in pi_full], pi_photon=[int(v) for v in pi_phot],
         pi_golden=[str(v) for v in pi_gold], integers=bool(ints), nonneg=bool(nonneg),
         matches_310c=bool([int(v) for v in pi_full[:10]] == REF167) if p == 167 else None)

    # (C) p-involution
    T = Wp * B2
    Tp = I
    okC = True
    for d in range(1, DMAX + 1):
        Tp = Tp * T
        t = Tp.trace()
        g_unsigned = k1 * lucas(d) + k2 * lucas(2 * d)
        te = Mep if False else None
        # even block of W B2 = even block of B2 (W = +1 there); odd block picks up (-1)^d
        Mep2 = identity_matrix(QQ, even.dimension())
        for _ in range(d):
            Mep2 = Mep2 * Me
        resid = t - Mep2.trace() - g_unsigned
        okC = okC and (resid == 0)
    say("")
    say("   (C) tr((W_p B_2)^d) = tr(even^d) + [%d L_d + %d L_2d]  (sign REMOVED): exact d<=%d: %s"
        % (k1, k2, DMAX, okC))
    rowj("C_involution", p=p, sign_removed_exact=bool(okC))

    # (D) Krein signature on the golden eigenspace
    Bn = np.array(B2, dtype=float)
    e = np.linalg.eig(Bn.T)
    kk = int(np.argmax(e[0].real))
    w = np.abs(e[1][:, kk].real)
    w = w / w.sum()
    K = np.diag(w) @ Bn
    K = (K + K.T) / 2.0
    Vg = np.array(odd.basis_matrix(), dtype=float)          # odd = golden here
    Kg = Vg @ K @ Vg.T
    sg = np.linalg.eigvalsh(Kg)
    kpos = int(np.sum(sg > 1e-12))
    kneg = int(np.sum(sg < -1e-12))
    ktot = np.linalg.eigvalsh(K)
    say("   (D) Krein form on the golden sector: signature (%d+, %d-)   whole space (%d+, %d-)"
        % (kpos, kneg, int(np.sum(ktot > 1e-12)), int(np.sum(ktot < -1e-12))))
    rowj("D_krein", p=p, golden_pos=kpos, golden_neg=kneg,
         total_pos=int(np.sum(ktot > 1e-12)), total_neg=int(np.sum(ktot < -1e-12)))
    rowj("level_summary", p=p, legendre=leg, golden_prime=bool(leg == -1), H=H,
         odd_dim=odd.dimension(), k_phi=k1, k_phi2=k2, trace_exact=bool(okA),
         involution_exact=bool(okC))
    say("")

say("=" * 78)
say("(E) SUMMARY OVER THE SEVEN SUPER GOLDEN LEVELS")
say("=" * 78)
say("%-6s %6s %4s %8s %10s %10s %10s %10s"
    % ("p", "(5/p)", "H", "odd dim", "phi facs", "phi^2 facs", "traces", "involution"))
rows = [json.loads(l) for l in open(os.path.join(OUT, STEM + ".jsonl")) if '"level_summary"' in l]
for r in rows:
    say("%-6d %+6d %4d %8d %10d %10d %10s %10s"
        % (r["p"], r["legendre"], r["H"], r["odd_dim"], r["k_phi"], r["k_phi2"],
           r["trace_exact"], r["involution_exact"]))
say("")
say("golden primes among the seven: %s" % [r["p"] for r in rows if r["golden_prime"]])
say("split primes among the seven : %s" % [r["p"] for r in rows if not r["golden_prime"]])
say("Lucas trace identity exact at all seven: %s" % all(r["trace_exact"] for r in rows))
say("W_p removes the golden sign at all seven: %s" % all(r["involution_exact"] for r in rows))

say("")
say("done")
JSONL.close()
LOG.close()
