"""
272_ladder_grid.sage (2026-09-02)
Half-integer grid x = 3..7.5: even three lowest (263.minimizers_mp, N=28, 40 digits) + odd lowest (sine basis);
c(x) = (lam2/lam1)/(2 pi x)^4, c'(x) = (lam_odd/lam_even)/(2 pi x)^2; g3 vs Phi'''' orthogonalized against g1, g2;
ladder count = #even modes with lam < 1e-3. Receipt: _out/272_ladder_grid.json
"""
import json, os, time, importlib.util, importlib.machinery
import mpmath as mp
from sage.all import parallel
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out", "272_ladder_grid.json")
_l = importlib.machinery.SourceFileLoader("m263", os.path.join(HERE, "263_emap_radical_test.sage"))
m263 = importlib.util.module_from_spec(importlib.util.spec_from_loader("m263", _l)); _l.exec_module(m263)


def Phi(u, N=60):
    u = abs(mp.mpf(u)); e2u = mp.exp(2 * u)
    return mp.fsum((2 * mp.pi ** 2 * n ** 4 * mp.exp(9 * u / 2) - 3 * mp.pi * n ** 2 * mp.exp(5 * u / 2)) * mp.exp(-mp.pi * n * n * e2u) for n in range(1, N + 1))


def dPhi(u, k):
    return mp.diff(Phi, mp.mpf(u), k) if k > 0 else Phi(u)


def A_ij_odd(i, j, u, a):
    u = mp.mpf(u)
    if u >= 2 * a: return mp.mpf(0)
    al = i * mp.pi / a; be = j * mp.pi / a
    lo, hi = -a, a - u
    d_ = al - be; s_ = al + be
    I1 = (hi - lo) * mp.cos(be * u) if i == j else (mp.sin(d_ * hi - be * u) - mp.sin(d_ * lo - be * u)) / d_
    I2 = (mp.sin(s_ * hi + be * u) - mp.sin(s_ * lo + be * u)) / s_
    return (I1 - I2) / 2


def odd_min(x, N=28, dps=40):
    mp.mp.dps = dps
    xm = mp.mpf(x); L = mp.log(xm); a = L / 2
    K0 = mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi)
    tail = mp.quad(m263.rho_mp, [L, mp.inf])
    Gd = [a] * N
    P = [mp.quad(lambda w, b=j * mp.pi / a: mp.sin(b * w) * mp.exp(-w / 2), [-a, 0, a]) for j in range(1, N + 1)]
    pts = [L * mp.mpf(k) / 32 for k in range(33)]
    ns = [n for n in range(2, int(mp.floor(xm)) + 1) if m263.vonMangoldt_mp(n) > 0]
    wts = {n: m263.vonMangoldt_mp(n) / mp.sqrt(n) for n in ns}
    Sx = sum(wts.values())
    Q = mp.matrix(N, N)
    for i in range(1, N + 1):
        for j in range(i, N + 1):
            gij = Gd[i - 1] if i == j else mp.mpf(0)
            e = mp.quad(lambda u: m263.rho_mp(u) * (gij - A_ij_odd(i, j, u, a)), pts) + gij * tail
            c = mp.fsum(2 * wn * (gij - A_ij_odd(i, j, mp.log(n), a)) for n, wn in wts.items())
            val = -2 * P[i - 1] * P[j - 1] + e + c + (K0 - 2 * Sx) * gij
            Q[i - 1, j - 1] = val; Q[j - 1, i - 1] = val
    D = mp.diag([1 / mp.sqrt(g) for g in Gd])
    E, V = mp.eigsy(D * Q * D)
    idx = sorted(range(N), key=lambda k: E[k])
    v = [V[i, idx[0]] / mp.sqrt(Gd[i]) for i in range(N)]
    return float(E[idx[0]]), [float(c) for c in v]


@parallel(ncpus=5)
def level(x):
    mp.mp.dps = 40
    a_f, vecs = m263.minimizers_mp(x, N=28, dps=40, nvec=8); mp.mp.dps = 30
    a = mp.mpf(a_f)
    lams = [float(v[0]) for v in vecs]
    gs = []
    for lam, cfl in vecs[:3]:
        c = [mp.mpf(float(v)) for v in cfl]
        gs.append(lambda w, c=c: mp.fsum(cj * mp.cos(j * mp.pi * mp.mpf(w) / a) for j, cj in enumerate(c)))
    ip = lambda f, h: mp.quad(lambda w: f(w) * h(w), [-a, -a / 2, 0, a / 2, a])
    nrm = lambda f: mp.sqrt(ip(f, f))
    def orth(f, basis):
        g = f
        for b in basis:
            pb = ip(g, b) / ip(b, b)
            g = (lambda w, g=g, b=b, pb=pb: g(w) - pb * b(w))
        return g
    ov = {}
    f0 = lambda w: dPhi(w, 0); ov["g1_Phi"] = float(abs(ip(gs[0], f0) / (nrm(gs[0]) * nrm(f0))))
    f2 = orth(lambda w: dPhi(w, 2), [gs[0]]); ov["g2_Phi2_perp1"] = float(abs(ip(gs[1], f2) / (nrm(gs[1]) * nrm(f2))))
    f4 = orth(lambda w: dPhi(w, 4), [gs[0], gs[1]]); ov["g3_Phi4_perp12"] = float(abs(ip(gs[2], f4) / (nrm(gs[2]) * nrm(f4))))
    f4b = orth(lambda w: dPhi(w, 2) * mp.mpf(w) ** 0 * 0 + dPhi(w, 4), [gs[0], gs[1]])
    lo, vo = odd_min(x); mp.mp.dps = 30
    go = lambda w: mp.fsum(cj * mp.sin((j + 1) * mp.pi * mp.mpf(w) / a) for j, cj in enumerate(vo))
    f1 = lambda w: dPhi(w, 1)
    ov["odd_Phi1"] = float(abs(ip(go, f1) / (nrm(go) * nrm(f1))))
    count = sum(1 for l in lams if l < 1e-3)
    tp = 2 * mp.pi * x
    return dict(x=x, a=float(a), lams=lams, lam_odd=lo, c=float(lams[1] / lams[0] / tp ** 4), cp=float(lo / lams[0] / tp ** 2),
                r32=float(lams[2] / lams[1] / tp ** 4), count_lt_1e3=count, count_pred=float(11.5 * x / (4 * mp.log(tp))), overlaps=ov)


if __name__ == "__main__":
    t0 = time.time()
    xs = [3.0, 3.5, 4.0, 4.5, 5.0, 5.5, 6.0, 6.5, 7.0, 7.5]
    out = {}
    for (args, kw), res in level([(x,) for x in xs]):
        out[str(args[0])] = res
        json.dump(out, open(OUT, "w"), indent=1)
    print("  x    lam1        lam2        lam3        c=(l2/l1)/(2pix)^4  c'=(lo/le)/(2pix)^2  (l3/l2)/(2pix)^4  count(<1e-3) pred   g1.Phi  g2.Phi''p1  g3.Phi''''p12  odd.Phi'")
    for x in xs:
        r = out[str(x)]; o = r["overlaps"]
        print(f"{x:4.1f}  {r['lams'][0]:.3e}  {r['lams'][1]:.3e}  {r['lams'][2]:.3e}  {r['c']:.3f}               {r['cp']:.3f}               {r['r32']:.4f}          {r['count_lt_1e3']}  {r['count_pred']:.1f}    {o['g1_Phi']:.4f}  {o['g2_Phi2_perp1']:.4f}    {o['g3_Phi4_perp12']:.4f}      {o['odd_Phi1']:.4f}")
    print(f"saved {OUT} {time.time()-t0:.0f}s")
