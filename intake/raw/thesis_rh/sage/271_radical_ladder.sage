"""
271_radical_ladder.sage (2026-09-02)
Even sector: three lowest minimizers of the level-x Weil form (263.minimizers_mp, N=28, 40 digits) vs
Phi, Phi'', Phi'''' compressed to the window; ladder ratios lam_k/lam_1 vs (2 pi x)^{4(k-1)}.
Odd sector: lowest mode in the sine basis vs Phi' compressed; lam_odd/lam_even vs (2 pi x)^2.
Receipt: _out/271_radical_ladder.json
"""
import json, os, time, importlib.util, importlib.machinery
import mpmath as mp
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
_l = importlib.machinery.SourceFileLoader("m263", os.path.join(HERE, "263_emap_radical_test.sage"))
m263 = importlib.util.module_from_spec(importlib.util.spec_from_loader("m263", _l)); _l.exec_module(m263)
mp.mp.dps = 30


def Phi(u, N=60):
    u = abs(mp.mpf(u)); e2u = mp.exp(2 * u)
    return mp.fsum((2 * mp.pi ** 2 * n ** 4 * mp.exp(9 * u / 2) - 3 * mp.pi * n ** 2 * mp.exp(5 * u / 2)) * mp.exp(-mp.pi * n * n * e2u) for n in range(1, N + 1))


def dPhi(u, k):
    return mp.diff(Phi, mp.mpf(u), k) if k > 0 else Phi(u)


def A_ij_odd(i, j, u, a):
    """<sin(i pi w/a), sin(j pi w/a)(.+u)> on the overlap, i,j >= 1."""
    u = mp.mpf(u)
    if u >= 2 * a: return mp.mpf(0)
    al = i * mp.pi / a; be = j * mp.pi / a
    lo, hi = -a, a - u
    # sin(al w) sin(be (w+u)) = [cos((al-be)w - be u) - cos((al+be)w + be u)]/2
    d_ = al - be; s_ = al + be
    if i == j:
        I1 = (hi - lo) * mp.cos(be * u)
    else:
        I1 = (mp.sin(d_ * hi - be * u) - mp.sin(d_ * lo - be * u)) / d_
    I2 = (mp.sin(s_ * hi + be * u) - mp.sin(s_ * lo + be * u)) / s_
    return (I1 - I2) / 2


def odd_min(x, N=28, dps=40):
    """lowest eigenvalue of the ODD-sector Weil form (sine basis) — pole term is -2 M0^2 for odd g."""
    mp.mp.dps = dps
    xm = mp.mpf(x); L = mp.log(xm); a = L / 2
    K0 = mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi)
    tail = mp.quad(m263.rho_mp, [L, mp.inf])
    Gd = [a for j in range(1, N + 1)]
    # M_- (odd) = int sin(j pi w/a) e^{-w/2}: closed form
    P = []
    for j in range(1, N + 1):
        b = j * mp.pi / a
        # int_{-a}^{a} sin(b w) e^{-w/2} dw
        val = mp.quad(lambda w: mp.sin(b * w) * mp.exp(-w / 2), [-a, 0, a])
        P.append(val)
    pts = [L * mp.mpf(k) / 32 for k in range(33)]
    ns = [n for n in range(2, int(mp.floor(xm)) + 1) if m263.vonMangoldt_mp(n) > 0]
    wts = {n: m263.vonMangoldt_mp(n) / mp.sqrt(n) for n in ns}
    Sx = sum(wts.values())
    Q = mp.matrix(N, N)
    for i in range(1, N + 1):
        for j in range(i, N + 1):
            gij = Gd[i - 1] if i == j else mp.mpf(0)
            e = mp.quad(lambda u: m263.rho_mp(u) * (gij - A_ij_odd(i, j, u, a)), pts) + gij * tail
            c = mp.mpf(0)
            for n, wn in wts.items():
                c += 2 * wn * (gij - A_ij_odd(i, j, mp.log(n), a))
            val = -2 * P[i - 1] * P[j - 1] + e + c + (K0 - 2 * Sx) * gij
            Q[i - 1, j - 1] = val; Q[j - 1, i - 1] = val
    D = mp.diag([1 / mp.sqrt(g) for g in Gd])
    M = D * Q * D
    E, V = mp.eigsy(M)
    idx = sorted(range(N), key=lambda k: E[k])
    v = [V[i, idx[0]] / mp.sqrt(Gd[i]) for i in range(N)]
    mp.mp.dps = 30
    return float(E[idx[0]]), [float(E[idx[k]]) for k in range(3)], [float(c) for c in v], float(a)


t0 = time.time()
import sys
XS = [float(v) for v in sys.argv[1:]] or [3.0, 4.0, 5.0, 6.0, 7.0]
OUTJ = os.path.join(HERE, '_out', '271_radical_ladder.json')
out = json.load(open(OUTJ)) if os.path.exists(OUTJ) else {}
for x in XS:
    a_f, vecs = m263.minimizers_mp(x, N=28, dps=40, nvec=3); mp.mp.dps = 30
    a = mp.mpf(a_f)
    lams = [float(v[0]) for v in vecs]
    rows = []
    for k, (lam, cfl) in enumerate(vecs):
        c = [mp.mpf(float(v)) for v in cfl]
        g = lambda w, c=c: mp.fsum(cj * mp.cos(j * mp.pi * mp.mpf(w) / a) for j, cj in enumerate(c))
        ng = mp.sqrt(mp.quad(lambda w: g(w) ** 2, [-a, 0, a]))
        ovs = {}
        for m in (0, 2, 4):
            f = lambda w, m=m: dPhi(w, m)
            nf = mp.sqrt(mp.quad(lambda w: f(w) ** 2, [-a, 0, a]))
            ov = mp.quad(lambda w: g(w) * f(w), [-a, 0, a]) / (ng * nf)
            ovs[f"Phi^({m})"] = float(abs(ov))
        gs = None
        if k >= 1:
            c1 = [mp.mpf(float(v)) for v in vecs[0][1]]
            g1 = lambda w, c1=c1: mp.fsum(cj * mp.cos(j * mp.pi * mp.mpf(w) / a) for j, cj in enumerate(c1))
            n1 = mp.sqrt(mp.quad(lambda w: g1(w) ** 2, [-a, 0, a]))
            m = 2 * k
            f = lambda w, m=m: dPhi(w, m)
            p1 = mp.quad(lambda w: f(w) * g1(w), [-a, 0, a]) / n1 ** 2
            fp = lambda w: f(w) - p1 * g1(w)
            nfp = mp.sqrt(mp.quad(lambda w: fp(w) ** 2, [-a, 0, a]))
            gs = float(abs(mp.quad(lambda w: g(w) * fp(w), [-a, 0, a]) / (ng * nfp)))
        rows.append(dict(k=k + 1, lam=lam, ratio_to_lam1=lam / lams[0], pred_ratio=float((2 * mp.pi * x) ** (4 * k)), overlaps=ovs, overlap_Phi2k_perp_g1=gs))
    lo, lo3, vo, ao = odd_min(x)
    go = lambda w: mp.fsum(cj * mp.sin((j + 1) * mp.pi * mp.mpf(w) / a) for j, cj in enumerate(vo))
    ngo = mp.sqrt(mp.quad(lambda w: go(w) ** 2, [-a, 0, a]))
    f1 = lambda w: dPhi(w, 1)
    nf1 = mp.sqrt(mp.quad(lambda w: f1(w) ** 2, [-a, 0, a]))
    ov1 = float(abs(mp.quad(lambda w: go(w) * f1(w), [-a, 0, a]) / (ngo * nf1)))
    out[str(x)] = dict(a=float(a), even=rows, odd=dict(lam_odd=lo, three=lo3, overlap_Phi1=ov1, ratio_odd_even=lo / lams[0], pred=float((2 * mp.pi * x) ** 2)))
    print(f"x={x:.0f}: even lam1..3 = {lams[0]:.3e} {lams[1]:.3e} {lams[2]:.3e} | lam2/lam1={lams[1]/lams[0]:.2e} (pred (2pi x)^4={float((2*mp.pi*x)**4):.2e}) lam3/lam1={lams[2]/lams[0]:.2e} (pred {float((2*mp.pi*x)**8):.2e})")
    for r in rows:
        print(f"    k={r['k']}: overlap Phi={r['overlaps']['Phi^(0)']:.4f} Phi''={r['overlaps']['Phi^(2)']:.4f} Phi''''={r['overlaps']['Phi^(4)']:.4f}  | Phi^(2k-2) orth to g1: {r['overlap_Phi2k_perp_g1']}")
    print(f"    odd: lam_odd={lo:.3e} ratio odd/even={lo/lams[0]:.2e} (pred (2pi x)^2={float((2*mp.pi*x)**2):.1e}) overlap with Phi'={ov1:.4f}   {time.time()-t0:.0f}s", flush=True)
    json.dump(out, open(OUTJ, "w"), indent=1)
print("saved")
