"""Quick test (not a receipt): the Born witness's difference version, against zeta's Hecke-2 deficit.
Tom, 2026-11-19: "born neg for what? diff did you try it". 2026-11-12_born_exact was negative for the Born witness itself
(B = 2 sum_i ghat(theta_i/log 2)^2 over the cusp Satake angles, against W): it grows with the Brandt dimension. Here the
deficit at q = 2, the input of RH.BoundGivesHeat.riemannHypothesis_of_ramanujanAt and the pinned latch:
  zeta:  D_zeta(g) = 8 W(g) - W(T_2 g) = (1/pi) int 8 sin^2(tau L) ghat^2 k
                     - 2 (1/pi) int ghat^2 [8 sum_{n<=x} w_n cos(tau log n) - 8 cos^2(tau L) sum_{n<=4x} w_n cos(tau log n)],
         L = log 2, w_n = Lambda(n) n^{-1/2} (pole term 2 M0^2 (8 - 9): M0 ~ 1e-13 here, dropped);
  Brandt: D_exact(p) = 2 sum_cusp (8 - t_i^2) ghat(theta_i / L)^2,  D_per(p) = sum over the lifts (+-theta_i + 2 pi k)/L of
         (8 - t_i^2) ghat^2 (born_exact's B_exact, B_per with each cusp form's term times 8 sin^2 theta_i = 8 - t_i^2).
The pencil latch allows one scale per level: the test is whether D_B(p)/D_zeta is the same number at every window as p grows.
Imports compute/sage/born_exact/born_exact.py unchanged. Run: sage -python intake/raw/plans_2026-11-19/heat_step/scratch/born_deficit.py
"""
import os, sys, importlib.util, json
import numpy as np
from multiprocessing import Pool

spec = importlib.util.spec_from_file_location('be', os.path.join('compute', 'sage', 'born_exact', 'born_exact.py'))
be = importlib.util.module_from_spec(spec); sys.modules['be'] = be; spec.loader.exec_module(be)
XS = [2.0, 3.0, 5.0, 11.0]
LEVELS = [101, 167, 263, 389, 503, 701, 1009, 1511, 2003, 3001]
T1 = 3000.0
L2 = np.log(2.0)
WIN = {}


def window(x):
    L = np.log(x) / 2
    wn, wt = be.nodes(L)
    gv = be.qbump(wn, L)
    taus, tw = be.tau_grid(T1)
    fh = be.cos_transform(gv, wn, wt, taus)
    f2 = fh ** 2 * tw
    k = be.archK(taus)
    s2 = np.sin(taus * L2) ** 2; c2 = np.cos(taus * L2) ** 2
    comb_x = sum(be.vonmangoldt(n) / np.sqrt(n) * np.cos(taus * np.log(n)) for n in range(2, int(x) + 1))
    comb_4x = sum(be.vonmangoldt(n) / np.sqrt(n) * np.cos(taus * np.log(n)) for n in range(2, int(4 * x) + 1))
    D = (1 / np.pi) * np.sum(f2 * 8 * s2 * k) - 2 * (1 / np.pi) * np.sum(f2 * (8 * comb_x - 8 * c2 * comb_4x))
    W = (1 / np.pi) * np.sum(f2 * k) - 2 * (1 / np.pi) * np.sum(f2 * comb_x)
    return x, dict(wn=wn, wt=wt, gv=gv, D=float(D), W=float(W))


def eig(p):
    return be.brandt_eigs(p)


def init():
    for x in XS:
        _, d = window(x); WIN[x] = d


def task(args):
    p, x, eig = args
    d = WIN[x]
    t = np.array(eig["re"]); iph = int(np.argmin(np.abs(t - 3.0))); cusp = np.delete(t, iph)
    th = np.arccos(np.clip(cusp / (2 * np.sqrt(2.0)), -1, 1))
    wgt = 8 - cusp ** 2
    gh = be.cos_transform(d['gv'], d['wn'], d['wt'], th / L2)
    D_exact = 2 * np.sum(wgt * gh ** 2)
    K = int(T1 * L2 / (2 * np.pi)) + 2
    ks = np.arange(-K, K + 1)
    out = 0.0
    for s in (1, -1):
        fr = ((s * th)[:, None] + 2 * np.pi * ks[None, :]) / L2
        ww = np.repeat(wgt[:, None], len(ks), axis=1)
        m = np.abs(fr) <= T1
        out += np.sum(ww[m] * be.cos_transform(d['gv'], d['wn'], d['wt'], np.abs(fr[m])) ** 2)
    return dict(p=p, x=x, dim=eig["dim"], D_exact=float(D_exact), D_per=float(out))


if __name__ == '__main__':
    with Pool(15) as pool:
        eigs = pool.map(eig, LEVELS)
    init()
    for x in XS:
        print(f"window x = {x:g}: D_zeta = {WIN[x]['D']:.6e}  (W = {WIN[x]['W']:.6e}, D_zeta/W = {WIN[x]['D'] / WIN[x]['W']:.4f})", flush=True)
    tasks = [(e['p'], x, e) for e in eigs for x in XS]
    with Pool(15, initializer=init) as pool:
        rows = pool.map(task, tasks)
    print("\nratios R = D_B(p)/D_zeta at each window, and their spread max/min over the four windows (1 = one scale fits all):")
    for e in eigs:
        rs = [r for r in rows if r['p'] == e['p']]
        Re = [r['D_exact'] / WIN[r['x']]['D'] for r in rs]; Rp = [r['D_per'] / WIN[r['x']]['D'] for r in rs]
        print(f"p {e['p']:5d} dim {e['dim']:4d}: exact " + " ".join(f"{v:9.4g}" for v in Re) + f"  spread {max(Re) / min(Re):7.3f} |"
              f" per " + " ".join(f"{v:9.4g}" for v in Rp) + f"  spread {max(Rp) / min(Rp):7.3f} | exact/dim at x=2 {Re[0] / e['dim']:.4g}", flush=True)
    json.dump(dict(windows={str(x): dict(D=WIN[x]['D'], W=WIN[x]['W']) for x in XS}, rows=rows),
              open('intake/raw/plans_2026-11-19/heat_step/scratch/born_deficit.json', 'w'), indent=1)
