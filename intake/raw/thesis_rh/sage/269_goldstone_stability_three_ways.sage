"""
269_goldstone_stability_three_ways.sage (2026-09-02, 30-digit build: fixed Gauss-Legendre nodes, @parallel)
u-side Weil form W(h) = 2 M0^2 + k(0)|h|^2 + int_0^inf rho(u)(|h|^2 - A_h(u)) du - 2 sum_{n<=X} Lambda(n) n^{-1/2} A_h(log n),
every function evaluated exactly at every node (Phi by its series at |u|, minimizers by their cosine coefficients).
Gate: W(2Phi) = 0.  A: V_x(t) = W_x(e^{t u^2} 2Phi 1_I), x = 5, 7, t in [-0.4, 0.6].  B: W(u^2 2Phi) vs 2 sum Xi''(gamma_k)^2.
C: W(g_x - c 2Phi) = lambda_min with the in/out decomposition. Receipt: _out/269_goldstone_stability_three_ways.json
"""
import json, os, sys, time, importlib.util, importlib.machinery
import mpmath as mp
from mpmath.calculus.quadrature import GaussLegendre
from sage.all import parallel
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out", "269_goldstone_stability_three_ways.json")
DPS = 30
mp.mp.dps = DPS
_gl = GaussLegendre(mp.mp)
NODES = _gl.calc_nodes(7, mp.mp.prec)          # 192 nodes on [-1, 1]


def gl(f, a, b):
    a = mp.mpf(a); b = mp.mpf(b)
    if b <= a: return mp.mpf(0)
    h = (b - a) / 2; c = (a + b) / 2
    return h * mp.fsum(wt * f(c + h * x) for x, wt in NODES)


def Phi(u, N=60):
    u = abs(mp.mpf(u)); e2u = mp.exp(2 * u)
    return mp.fsum((2 * mp.pi ** 2 * n ** 4 * mp.exp(9 * u / 2) - 3 * mp.pi * n ** 2 * mp.exp(5 * u / 2)) * mp.exp(-mp.pi * n * n * e2u) for n in range(1, N + 1))


def gPhi(u):
    return 2 * Phi(u)


def rho(u):
    u = mp.mpf(u)
    return 2 * mp.exp(-u / 2) / (1 - mp.exp(-2 * u))


def prime_powers(nmax):
    out = []
    for n in range(2, nmax + 1):
        m, q = n, 2; pp = None
        while q * q <= m:
            if m % q == 0:
                k = m
                while k % q == 0: k //= q
                pp = q if k == 1 else None; break
            q += 1
        if pp is None and all(n % q for q in range(2, int(n ** 0.5) + 1)): pp = n
        if pp: out.append((n, pp))
    return out


def W_pieces(h, kinks, X):
    """h supported in [kinks[0], kinks[-1]] with breakpoints at kinks (sorted); comb to n <= X."""
    mp.mp.dps = DPS
    K0 = mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi)
    ks = [mp.mpf(k) for k in kinks]
    lo, hi = ks[0], ks[-1]
    def integ(f):
        return mp.fsum(gl(f, ks[i], ks[i + 1]) for i in range(len(ks) - 1))
    norm2 = integ(lambda w: h(w) ** 2)
    M0 = integ(lambda w: h(w) * mp.exp(-w / 2))
    def A(u):
        u = mp.mpf(u)
        if u >= hi - lo: return mp.mpf(0)
        pts = sorted(set([lo, hi - u] + [k for k in ks if lo < k < hi - u] + [k - u for k in ks if lo < k - u < hi - u]))
        return mp.fsum(gl(lambda w: h(w) * h(w + u), pts[i], pts[i + 1]) for i in range(len(pts) - 1))
    span = hi - lo
    ubreaks = sorted(set([mp.mpf(0), span] + [abs(ks[i] - ks[j]) for i in range(len(ks)) for j in range(i)]))
    levy = mp.fsum(gl(lambda u: rho(u) * (norm2 - A(u)), ubreaks[i], ubreaks[i + 1]) for i in range(len(ubreaks) - 1))
    levy += norm2 * mp.quad(rho, [span, span + 20, mp.inf])
    comb = mp.mpf(0)
    for n, p in prime_powers(int(X)):
        ln = mp.log(n)
        if ln < span:
            comb += 2 * mp.log(p) / mp.sqrt(n) * A(ln)
    W = 2 * M0 ** 2 + K0 * norm2 + levy - comb
    return dict(W=str(W), pole=str(2 * M0 ** 2), k0norm=str(K0 * norm2), levy=str(levy), comb=str(comb), norm2=str(norm2), M0=str(M0))


RPHI = mp.mpf("2.5")     # Phi(2.5) ~ e^{-pi e^5} = e^{-466}


@parallel(ncpus=6)
def cell(job):
    mp.mp.dps = DPS
    kind = job[0]
    if kind == "gate":
        return W_pieces(gPhi, [-RPHI, RPHI], 60)
    if kind == "B":
        return W_pieces(lambda u: mp.mpf(u) ** 2 * gPhi(u), [-RPHI, RPHI], 60)
    if kind == "A":
        x, t = job[1], mp.mpf(job[2])
        a = mp.log(x) / 2
        h = lambda u: mp.exp(t * mp.mpf(u) ** 2) * gPhi(u) if abs(mp.mpf(u)) < a else mp.mpf(0)
        r = W_pieces(h, [-a, a], x)
        r.update(x=x, t=job[2])
        return r
    if kind == "C":
        x = job[1]; a = mp.mpf(job[2]); c = [mp.mpf(v) for v in job[3]]; sgn = job[4]; scale = mp.mpf(job[5]); piece = job[6]
        g = lambda w: sgn * mp.fsum(cj * mp.cos(j * mp.pi * mp.mpf(w) / a) for j, cj in enumerate(c)) if abs(mp.mpf(w)) < a else mp.mpf(0)
        if piece == "g":
            r = W_pieces(g, [-a, a], x)
        elif piece == "d":
            r = W_pieces(lambda w: g(w) - scale * gPhi(w), [-RPHI, -a, a, RPHI], 60)
        elif piece == "in":
            r = W_pieces(lambda w: g(w) - scale * gPhi(w) if abs(mp.mpf(w)) < a else mp.mpf(0), [-a, a], x)
        else:
            r = W_pieces(lambda w: -scale * gPhi(w) if abs(mp.mpf(w)) >= a else mp.mpf(0), [-RPHI, -a, a, RPHI], 60)
        r.update(x=x, piece=piece)
        return r


if __name__ == "__main__":
    t0 = time.time()
    _l = importlib.machinery.SourceFileLoader("m263", os.path.join(HERE, "263_emap_radical_test.sage"))
    m263 = importlib.util.module_from_spec(importlib.util.spec_from_loader("m263", _l)); _l.exec_module(m263)
    jobs = [("gate",), ("B",)]
    ts = [-0.40, -0.25, -0.12, -0.06, -0.03, 0.0, 0.03, 0.06, 0.12, 0.25, 0.40, 0.60]
    for x in (5.0, 7.0):
        for t in ts:
            jobs.append(("A", x, t))
    for x in (5.0, 7.0):
        a_f, vecs = m263.minimizers_mp(x, N=28, dps=40, nvec=1); mp.mp.dps = DPS
        a = mp.mpf(a_f); lam, cfl = vecs[0]; cf = [mp.mpf(float(v)) for v in cfl]
        g0 = mp.fsum(cf)
        sgn = 1 if g0 > 0 else -1
        gfun = lambda w: sgn * mp.fsum(cj * mp.cos(j * mp.pi * mp.mpf(w) / a) for j, cj in enumerate(cf))
        ov = gl(lambda w: gfun(w) * gPhi(w), -a, a); nP = gl(lambda u: gPhi(u) ** 2, -RPHI, 0) + gl(lambda u: gPhi(u) ** 2, 0, RPHI)
        scale = ov / nP
        for piece in ("g", "d", "in", "tail"):
            jobs.append(("C", x, str(a), [str(v) for v in cf], sgn, str(scale), piece))
        jobs.append(("Cmeta", x, str(lam), str(scale)))
    meta = {j[1]: dict(lam_min=j[2], scale=j[3]) for j in jobs if j[0] == "Cmeta"}
    jobs = [j for j in jobs if j[0] != "Cmeta"]
    out = dict(gate=None, B=None, A={}, C={}, meta=meta)
    for (args, kw), res in cell([(j,) for j in jobs]):
        job = args[0]
        if job[0] == "gate": out["gate"] = res
        elif job[0] == "B": out["B"] = res
        elif job[0] == "A": out["A"].setdefault(str(job[1]), {})[str(job[2])] = res
        elif job[0] == "C": out["C"].setdefault(str(job[1]), {})[job[6]] = res
        json.dump(out, open(OUT, "w"), indent=1)
    # zero side of B
    zeros = [mp.zetazero(k).imag for k in range(1, 41)]
    def Xi(tau):
        s = mp.mpf(1) / 2 + 1j * mp.mpf(tau)
        return mp.re(mp.mpf(1) / 2 * s * (s - 1) * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s))
    zside = 2 * mp.fsum(mp.diff(Xi, g, 2) ** 2 for g in zeros)
    out["B_zero_side"] = str(zside)
    json.dump(out, open(OUT, "w"), indent=1)
    # compact report
    print(f"gate W(2Phi) = {mp.mpf(out['gate']['W']):.3e}")
    print(f"B  prime {mp.mpf(out['B']['W']):.15e}  zero {zside:.15e}  rel {(mp.mpf(out['B']['W'])-zside)/zside:.2e}")
    stiff = mp.mpf(out["B"]["W"])
    for x in ("5.0", "7.0"):
        rows = sorted(((float(t), mp.mpf(r["W"])) for t, r in out["A"][x].items()), key=lambda z: z[0])
        print(f"A x={x}: " + " ".join(f"{t:+.2f}:{V:.4e}" for t, V in rows))
        small = [(t, V) for t, V in rows if abs(t) <= 0.125]
        import numpy as np
        Tm = np.array([[1, t, t * t] for t, _ in small]); Vv = np.array([float(V) for _, V in small])
        c = np.linalg.lstsq(Tm, Vv, rcond=None)[0]
        print(f"   fit: c0={c[0]:.4e} c1={c[1]:.4e} c2={c[2]:.6e} vs W(u^2 2Phi)={float(stiff):.6e} t*={-c[1]/(2*c[2]):+.3e}")
    for x in ("5.0", "7.0"):
        C = out["C"][x]; m_ = meta[float(x)] if float(x) in meta else meta[x]
        Wg, Wd, Wi, Wt = (mp.mpf(C[k]["W"]) for k in ("g", "d", "in", "tail"))
        print(f"C x={x}: lam={mp.mpf(m_['lam_min']):.4e} W(g)={Wg:.4e} W(g-c2Phi)={Wd:.4e} c={mp.mpf(m_['scale']):.6f} | W_in={Wi:.4e} W_tail={Wt:.4e} B(in,tail)={(Wd-Wi-Wt)/2:.4e} | tail norm2={mp.mpf(C['tail']['norm2']):.2e}")
    print(f"saved {OUT}  {time.time()-t0:.0f}s")
