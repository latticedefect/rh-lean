"""Quick test (not a receipt): five choices of Brandt forms and weights, made without the zeros, against zeta's Hecke-2 deficit.
Tom, 2026-11-20: "why would you not test a bunch of stuff", "yes that sounds good". The pinned latch's open input
(RH.PinnedLatch.riemannHypothesis_of_pinned_limit, hconv): pinned deficits converging to zeta's deficit at q = 2 on every
pole-free window. One scale per level is allowed, so the score is the spread max/min over the windows of D_B(p, x)/D_zeta(x)
(1 = the shape matches). As in born_deficit.py (heat_step/scratch, read end to end; same windows' construction):
  D_zeta(x) = (1/pi) int 8 sin^2(tau L) ghat^2 k - 2 (1/pi) int ghat^2 [8 comb_x - 8 cos^2(tau L) comb_4x],  L = log 2,
  D_B(p, x) = sum_f w_f (8 - t2_f^2) sum over the lifts tau = (+-theta_f + 2 pi k)/L, |tau| <= T1, of r(tau) ghat_x(tau)^2.
Choices: W0 w = 1, r = 1 (born_deficit's D_per); W1 r(tau) = max(log(|tau|/2 pi), 0)/(2 pi), the smooth zero density
(Riemann-von Mangoldt, no zeros); W2 w = 12 - t3^2 (the Hecke-3 deficit, the across-primes data); W3 w = prod_{p=2,3}
1/(1 - t_p/p + 1/p), the partial Euler product of L(f, s) at the centre s = 1; W4 w = 1 on the forms with integer t2, t3
(elliptic curves), 0 elsewhere. t2, t3 from one eigenbasis of T2 + pi T3 of BrandtModule(p) (Sage), photon (3, 4) removed.
Run (repository root): sage -python intake/raw/plans_2026-11-20/latch_battery/scratch/battery.py
"""
import os, sys, json, time, importlib.util
import numpy as np
from multiprocessing import Pool

spec = importlib.util.spec_from_file_location('be', os.path.join('compute', 'sage', 'born_exact', 'born_exact.py'))
be = importlib.util.module_from_spec(spec); sys.modules['be'] = be; spec.loader.exec_module(be)
XS = [2.0, 2.5, 3.0, 4.0, 5.0, 7.0, 11.0, 17.0]
LEVELS = [101, 263, 503, 1009, 2003]
T1 = 3000.0
L2 = np.log(2.0)
HERE = os.path.dirname(os.path.abspath(__file__))


def window(x):
    L = np.log(x) / 2
    wn, wt = be.nodes(L)
    gv = be.qbump(wn, L)
    taus, tw = be.tau_grid(T1)
    f2 = be.cos_transform(gv, wn, wt, taus) ** 2 * tw
    k = be.archK(taus)
    s2 = np.sin(taus * L2) ** 2; c2 = np.cos(taus * L2) ** 2
    comb_x = sum(be.vonmangoldt(n) / np.sqrt(n) * np.cos(taus * np.log(n)) for n in range(2, int(x) + 1))
    comb_4x = sum(be.vonmangoldt(n) / np.sqrt(n) * np.cos(taus * np.log(n)) for n in range(2, int(4 * x) + 1))
    D = (1 / np.pi) * np.sum(f2 * 8 * s2 * k) - 2 * (1 / np.pi) * np.sum(f2 * (8 * comb_x - 8 * c2 * comb_4x))
    return dict(x=x, D=float(D), wn=wn, wt=wt, gv=gv)


def eig(p):
    from sage.all import BrandtModule
    M = BrandtModule(p)
    A2 = np.array(M.hecke_matrix(2).numpy(dtype=float)); A3 = np.array(M.hecke_matrix(3).numpy(dtype=float))
    ev, V = np.linalg.eig(A2 + np.pi * A3)
    Vi = np.linalg.inv(V)
    t2 = np.real(np.diag(Vi @ A2 @ V)); t3 = np.real(np.diag(Vi @ A3 @ V))
    iph = int(np.argmin(np.abs(t2 - 3) + np.abs(t3 - 4)))
    keep = [i for i in range(len(t2)) if i != iph]
    return dict(p=p, dim=len(t2), t2=t2[keep].tolist(), t3=t3[keep].tolist(),
                comm=float(np.max(np.abs(A2 @ A3 - A3 @ A2))))


WIN = {}


def init():
    for x in XS:
        WIN[x] = window(x)


def task(args):
    e, x = args
    d = WIN[x]
    t2 = np.array(e['t2']); t3 = np.array(e['t3'])
    th = np.arccos(np.clip(t2 / (2 * np.sqrt(2.0)), -1, 1))
    K = int(T1 * L2 / (2 * np.pi)) + 2
    ks = np.arange(-K, K + 1)
    # per form: sum over lifts of ghat^2 (r = 1) and of r(tau) ghat^2
    s_flat = np.zeros(len(th)); s_dens = np.zeros(len(th))
    for s in (1, -1):
        fr = ((s * th)[:, None] + 2 * np.pi * ks[None, :]) / L2
        m = np.abs(fr) <= T1
        g2 = np.zeros_like(fr)
        g2[m] = be.cos_transform(d['gv'], d['wn'], d['wt'], np.abs(fr[m])) ** 2
        r = np.maximum(np.log(np.maximum(np.abs(fr), 1e-300) / (2 * np.pi)), 0) / (2 * np.pi)
        s_flat += g2.sum(axis=1); s_dens += (g2 * r).sum(axis=1)
    base = 8 - t2 ** 2
    rational = (np.abs(t2 - np.round(t2)) < 1e-7) & (np.abs(t3 - np.round(t3)) < 1e-7)
    w3 = 1 / ((1 - t2 / 2 + 1 / 2) * (1 - t3 / 3 + 1 / 3))
    out = dict(W0=np.sum(base * s_flat), W1=np.sum(base * s_dens), W2=np.sum(base * (12 - t3 ** 2) * s_flat),
               W3=np.sum(base * w3 * s_flat), W4=np.sum(base * rational * s_flat))
    return dict(p=e['p'], x=x, n_rational=int(rational.sum()), **{k: float(v) for k, v in out.items()})


if __name__ == '__main__':
    t0 = time.time()
    with Pool(15) as pool:
        eigs = pool.map(eig, LEVELS)
    init()
    print(f"windows {XS}; D_zeta/1: " + " ".join(f"{WIN[x]['D']:.4g}" for x in XS), flush=True)
    with Pool(15, initializer=init) as pool:
        rows = pool.map(task, [(e, x) for e in eigs for x in XS])
    res = {}
    for e in eigs:
        rs = [r for r in rows if r['p'] == e['p']]
        line = f"p {e['p']:5d} dim {e['dim']:4d} rational {rs[0]['n_rational']:3d} [T2,T3] {e['comm']:.0e}:"
        for k in ('W0', 'W1', 'W2', 'W3', 'W4'):
            R = np.array([r[k] / WIN[r['x']]['D'] for r in sorted(rs, key=lambda r: r['x'])])
            spread = (R.max() / R.min()) if R.min() > 0 else float('inf')
            res.setdefault(k, {})[e['p']] = dict(R=R.tolist(), spread=float(spread))
            line += f"  {k} spread {spread:7.3f}"
        print(line, flush=True)
    print("\nper window, the largest level (D_B/D_zeta normalised to its mean over the windows):")
    for k in ('W0', 'W1', 'W2', 'W3', 'W4'):
        R = np.array(res[k][LEVELS[-1]]['R'])
        print(f"  {k}: " + " ".join(f"{v / R.mean():6.3f}" for v in R))
    json.dump(dict(windows={str(x): WIN[x]['D'] for x in XS}, results=res, seconds=time.time() - t0),
              open(os.path.join(HERE, 'battery.json'), 'w'), indent=1)
    print(f"elapsed {time.time() - t0:.0f} s")
