"""
273_exterior_gram_pencil.sage (2026-09-02)
x = 5, M = 4: e_m = Phi^{(2m)} 1_I, t_m = Phi^{(2m)} 1_{I^c}. G_{mn} = B(t_m,t_n) (Weil polarization, u-side, 30 digits,
fixed GL nodes, exterior split near a), N_{mn} = <e_m,e_n>_{L2(I)}. Pencil eigenvalues vs the full form's lam1..3.
Receipt: _out/273_exterior_gram_pencil.json
"""
import json, os, time, importlib.util, importlib.machinery
import mpmath as mp
from mpmath.calculus.quadrature import GaussLegendre
from sage.all import parallel
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out", "273_exterior_gram_pencil.json")
DPS = 22
mp.mp.dps = DPS
NODES = GaussLegendre(mp.mp).calc_nodes(6, mp.mp.prec)
X = 5.0
A = mp.log(mp.mpf(X)) / 2
RPHI = A + 1
M = 4


def gl(f, a, b):
    a = mp.mpf(a); b = mp.mpf(b)
    if b <= a: return mp.mpf(0)
    h = (b - a) / 2; c = (a + b) / 2
    return h * mp.fsum(wt * f(c + h * x) for x, wt in NODES)


def Phi(u, N=60):
    u = abs(mp.mpf(u)); e2u = mp.exp(2 * u)
    return mp.fsum((2 * mp.pi ** 2 * n ** 4 * mp.exp(9 * u / 2) - 3 * mp.pi * n ** 2 * mp.exp(5 * u / 2)) * mp.exp(-mp.pi * n * n * e2u) for n in range(1, N + 1))


import sympy as sp
_y, _n = sp.symbols("y n", positive=True)
_Q = [sp.expand(2 * sp.pi ** 2 * _n ** 4 * _y ** 2 - 3 * sp.pi * _n ** 2 * _y)]
for _k in range(8):
    _Q.append(sp.expand(_Q[-1] / 2 + 2 * _y * sp.diff(_Q[-1], _y) - 2 * sp.pi * _n ** 2 * _y * _Q[-1]))
_QF = [sp.lambdify((_y, _n), q, "mpmath") for q in _Q]


def dPhi(u, k, N=60):
    """k-th derivative of Phi, closed form: Phi^(k)(u) = sum_n e^{u/2} Q_k(e^{2u}, n) e^{-pi n^2 e^{2u}} (u >= 0), parity for u < 0."""
    u = mp.mpf(u)
    sgn = 1
    if u < 0:
        u = -u; sgn = (-1) ** k
    y = mp.exp(2 * u); pref = mp.exp(u / 2)
    return sgn * pref * mp.fsum(_QF[k](y, n) * mp.exp(-mp.pi * n * n * y) for n in range(1, N + 1))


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


PP = prime_powers(60)


def W_pieces(h, kinks, X_comb=60):
    mp.mp.dps = DPS
    K0 = mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi)
    ks = [mp.mpf(k) for k in kinks]
    lo, hi = ks[0], ks[-1]
    def integ(f):
        return mp.fsum(gl(f, ks[i], ks[i + 1]) for i in range(len(ks) - 1))
    norm2 = integ(lambda w: h(w) ** 2)
    M0 = integ(lambda w: h(w) * mp.exp(-w / 2))
    def Acorr(u):
        u = mp.mpf(u)
        if u >= hi - lo: return mp.mpf(0)
        pts = sorted(set([lo, hi - u] + [k for k in ks if lo < k < hi - u] + [k - u for k in ks if lo < k - u < hi - u]))
        return mp.fsum(gl(lambda w: h(w) * h(w + u), pts[i], pts[i + 1]) for i in range(len(pts) - 1))
    span = hi - lo
    ubreaks = sorted(set([mp.mpf(0), span] + [abs(ks[i] - ks[j]) for i in range(len(ks)) for j in range(i)]))
    levy = mp.fsum(gl(lambda u: rho(u) * (norm2 - Acorr(u)), ubreaks[i], ubreaks[i + 1]) for i in range(len(ubreaks) - 1))
    levy += norm2 * mp.quad(rho, [span, span + 20, mp.inf])
    comb = mp.fsum(2 * mp.log(p) / mp.sqrt(n) * Acorr(mp.log(n)) for n, p in PP if mp.log(n) < span)
    return 2 * M0 ** 2 + K0 * norm2 + levy - comb


KINKS = [-RPHI, -A - mp.mpf("0.3"), -A - mp.mpf("0.08"), -A, A, A + mp.mpf("0.08"), A + mp.mpf("0.3"), RPHI]


def tail(m):
    return lambda u: dPhi(u, 2 * m) if abs(mp.mpf(u)) >= A else mp.mpf(0)


@parallel(ncpus=5)
def job(pair):
    mp.mp.dps = DPS
    m, n = pair
    if m == n:
        return dict(m=m, n=n, W=str(W_pieces(tail(m), KINKS)))
    f = lambda u: tail(m)(u) + tail(n)(u)
    return dict(m=m, n=n, W=str(W_pieces(f, KINKS)))


if __name__ == "__main__":
    t0 = time.time()
    for k in (2, 4, 6):
        print(f"gate dPhi^({k})(0.4): closed {mp.nstr(dPhi(0.4, k), 12)} vs mp.diff {mp.nstr(mp.diff(Phi, mp.mpf(0.4), k), 12)}", flush=True)
    pairs = [(m, n) for m in range(M) for n in range(m, M)]
    res = {}
    for (args, kw), r in job([(p,) for p in pairs]):
        res[(r["m"], r["n"])] = mp.mpf(r["W"])
    G = mp.matrix(M, M)
    for m in range(M):
        G[m, m] = res[(m, m)]
    for m in range(M):
        for n in range(m + 1, M):
            G[m, n] = (res[(m, n)] - res[(m, m)] - res[(n, n)]) / 2; G[n, m] = G[m, n]
    Nm = mp.matrix(M, M)
    for m in range(M):
        for n in range(m, M):
            Nm[m, n] = gl(lambda w: dPhi(w, 2 * m) * dPhi(w, 2 * n), -A, 0) + gl(lambda w: dPhi(w, 2 * m) * dPhi(w, 2 * n), 0, A); Nm[n, m] = Nm[m, n]
    Lc = mp.cholesky(Nm); Li = mp.inverse(Lc)
    Mp = Li * G * Li.T; Mp = (Mp + Mp.T) / 2
    ev = sorted(mp.eigsy(Mp, eigvals_only=True))
    evG = sorted(mp.eigsy((G + G.T) / 2, eigvals_only=True))
    tp = 2 * mp.pi * X
    out = dict(x=X, M=M, G=[[str(G[i, j]) for j in range(M)] for i in range(M)], N=[[str(Nm[i, j]) for j in range(M)] for i in range(M)],
               pencil_eigs=[str(e) for e in ev], G_eigs=[str(e) for e in evG],
               diag_scaling=[str(G[m, m] / G[0, 0] / tp ** (4 * m)) for m in range(M)],
               full_form_lams=[1.298e-17, 6.952e-12, 6.174e-7], elapsed_s=time.time() - t0)
    json.dump(out, open(OUT, "w"), indent=1)
    print("pencil eigenvalues:", [mp.nstr(e, 6) for e in ev])
    print("full form lam1..3 :", out["full_form_lams"])
    print("G diag / G00 / (2pi x)^{4m}:", [mp.nstr(mp.mpf(s), 4) for s in out["diag_scaling"]])
    print("G eigenvalues (rank-one dominance?):", [mp.nstr(e, 4) for e in evG])
    print(f"saved {OUT} {time.time()-t0:.0f}s")
