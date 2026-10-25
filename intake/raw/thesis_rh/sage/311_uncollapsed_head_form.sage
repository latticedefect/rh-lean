"""
311: the head form WITHOUT collapsing the comb -- killing the exponential T-growth.
2026-09-11.

stability_band_1_to_299.md's cost law comes from one step, (R3): it floors
m = k - 2 sum_n Lambda(n) n^{-1/2} cos(tau log n) on [T, inf) by mu = k(T) - 2 S_x,
which requires k(T) > 2 S_x ~ 4 sqrt(x), hence T >~ 2 pi e^{2 S_x} and J ~ e T a.
Super-exponential in x.

But the comb does not need to be in the tau-kernel.  A_g(log n) is a quadratic form on
the SAME finite block as M0 and ghat.  Split only the ARCHIMEDEAN tail, using k increasing
(in-tree: ArchKernel.archKernel_strictMonoOn) and Plancherel (TheSwing.window_plancherel):

  W_x(g) >= R_T(g)
         := 2 M0^2 + k(T) ( ||g||^2 - (1/pi) int_0^T ghat^2 )
                   + (1/pi) int_0^T ghat^2 k
                   - 2 sum_{n<=x} Lambda(n) n^{-1/2} A_g(log n)

Requirement: k(T) > 0, i.e. T >~ 6.3 -- INDEPENDENT OF x.  J then grows like T*a ~ T log x.

This script tests whether R_T's block minimum reproduces the document's certified/computed
full-form floors (Rayleigh-Ritz upper bounds on the true minimum):

    x = 2    1.339e-3
    x = 2.5  1.04e-5
    x = 3    6.34e-8
    x = 4    1.03e-12
    x = 5    1.45e-17

If R_T tracks these (the document says its collapsed R-form loses up to ~6% at small T,
and "less than nothing" at large x with small T), the route is live and the cost is
polynomial.  Reported: the generalized-eigenvalue floor lam_min(M, G) of R_T on the even
Taylor block span{w^{2k}}, vs the reference, at fixed T and growing J.

Outputs: _out/311_uncollapsed_head_form.jsonl
"""
import json, os
import numpy as np
from mpmath import mp, mpf, mpc, digamma as mp_digamma, exp as mexp, cos as mcos, sqrt as msqrt, log as mlog
mp.dps = 60
OUT = "_out/311_uncollapsed_head_form.jsonl"
os.makedirs("_out", exist_ok=True)
fh = open(OUT, "w")
def _san(v):
    if isinstance(v, dict):  return {k: _san(y) for k, y in v.items()}
    if isinstance(v, (list, tuple)): return [_san(y) for y in v]
    if isinstance(v, bool): return v
    if isinstance(v, (int, float, str)) or v is None: return v
    try: return float(v)
    except Exception: return str(v)
def row(d): fh.write(json.dumps(_san(d)) + "\n"); fh.flush()
def say(s): print(s, flush=True)

LOGPI = mp.log(mp.pi)
def kfun(t): return mp.re(mp_digamma(mpc(mpf(1)/4, mpf(t)/2))) - LOGPI
def vonmangoldt(n):
    n = ZZ(n)
    if n < 2: return mpf(0)
    F = n.factor()
    return mp.log(mpf(int(F[0][0]))) if len(F) == 1 else mpf(0)

REF = {2.0: 1.339e-3, 2.5: 1.04e-5, 3.0: 6.34e-8, 4.0: 1.03e-12, 5.0: 1.45e-17}

def gl_nodes(a, b, n):
    q, w = np.polynomial.legendre.leggauss(n)
    qa = [mpf(float(z)) for z in q]; wa = [mpf(float(z)) for z in w]
    hm = (mpf(b) - mpf(a)) / 2; mid = (mpf(b) + mpf(a)) / 2
    return [hm * z + mid for z in qa], [hm * z for z in wa]

say("%-6s %-5s %-5s %-22s %-22s %-12s" % ("x", "T", "J", "lam_min(R_T block)",
                                           "reference (full form)", "ratio"))
for x in [2.0, 2.5, 3.0, 4.0, 5.0]:
    a = mp.log(mpf(x)) / 2
    kT = None
    for T in [8.0, 20.0, 45.0]:
        kT = kfun(T)
        if kT <= 0: continue
        tn, tw = gl_nodes(0, T, 400)
        kv = [kfun(t) for t in tn]
        terms = [(n, vonmangoldt(n)) for n in range(2, int(np.floor(x)) + 1)
                 if vonmangoldt(n) != 0]
        for J in [10, 16, 24]:
            J = int(J)
            # basis w^{2j}, j < J, on I = [-a, a]; all integrals in closed form or GL
            # Gram: G_jk = int_{-a}^{a} w^{2j+2k} dw = 2 a^{2j+2k+1} / (2j+2k+1)
            G = mp.matrix(int(J), int(J))
            for j in range(int(J)):
                for k2 in range(int(J)):
                    p = int(2 * j + 2 * k2 + 1)
                    G[j, k2] = 2 * a ** p / p
            # M0_j = int w^{2j} cosh(w/2) dw  (even part of e^{-w/2})
            wn, ww = gl_nodes(-a, a, 400)
            M0 = [mp.fsum([ww[i] * wn[i] ** int(2 * j) * mp.cosh(wn[i] / 2)
                           for i in range(len(wn))]) for j in range(int(J))]
            # chat_j(tau) = int w^{2j} cos(tau w) dw
            CH = [[mp.fsum([ww[i] * wn[i] ** int(2 * j) * mp.cos(t * wn[i])
                            for i in range(len(wn))]) for t in tn] for j in range(int(J))]
            # head archimedean block: (1/pi) int_0^T chat_j chat_k k  and  (1/pi) int_0^T chat_j chat_k
            Ahead = mp.matrix(int(J), int(J)); Nhead = mp.matrix(int(J), int(J))
            for j in range(int(J)):
                for k2 in range(int(j), int(J)):
                    s1 = mp.fsum([tw[i] * CH[j][i] * CH[k2][i] * kv[i] for i in range(len(tn))]) / mp.pi
                    s2 = mp.fsum([tw[i] * CH[j][i] * CH[k2][i] for i in range(len(tn))]) / mp.pi
                    Ahead[j, k2] = s1; Ahead[k2, j] = s1
                    Nhead[j, k2] = s2; Nhead[k2, j] = s2
            # comb block: A_g(log n) = int_I w^{2j} (w+t)^{2k} over the overlap
            P = mp.matrix(int(J), int(J))
            for n, lam in terms:
                t = mp.log(mpf(n))
                lo = max(-a, -a - t); hi = min(a, a - t)
                if hi <= lo: continue
                nn, nw = gl_nodes(lo, hi, 400)
                for j in range(int(J)):
                    for k2 in range(int(J)):
                        s = mp.fsum([nw[i] * nn[i] ** int(2 * j) * (nn[i] + t) ** int(2 * k2)
                                     for i in range(len(nn))])
                        P[j, k2] += lam / mp.sqrt(mpf(n)) * s
            for j in range(int(J)):
                for k2 in range(int(j) + 1, int(J)):
                    v = (P[j, k2] + P[k2, j]) / 2
                    P[j, k2] = v; P[k2, j] = v
            M = mp.matrix(int(J), int(J))
            for j in range(int(J)):
                for k2 in range(int(J)):
                    M[j, k2] = (2 * M0[j] * M0[k2] + kT * (G[j, k2] - Nhead[j, k2])
                                + Ahead[j, k2] - 2 * P[j, k2])
            # generalized floor: min eig of G^{-1/2} M G^{-1/2}
            Gc = mp.cholesky(G)
            Gi = mp.inverse(Gc)
            Mt = Gi * M * Gi.T
            for j in range(int(J)):
                for k2 in range(int(j) + 1, int(J)):
                    v = (Mt[j, k2] + Mt[k2, j]) / 2
                    Mt[j, k2] = v; Mt[k2, j] = v
            ev = mp.eigsy(Mt, eigvals_only=True)
            lam = min([ev[int(i)] for i in range(int(J))])
            ref = REF[x]
            say("%-6.1f %-5.0f %-5d %-22s %-22.6e %-12.4g"
                % (x, T, J, mp.nstr(lam, 10), ref, float(lam) / ref))
            row({"part": "floor", "x": x, "T": T, "J": J,
                 "lam_min": float(lam), "lam_min_str": mp.nstr(lam, 15),
                 "reference": ref, "ratio": float(lam) / ref,
                 "kT": float(kT), "positive": bool(lam > 0)})
fh.close()
say("\nwrote " + OUT)
