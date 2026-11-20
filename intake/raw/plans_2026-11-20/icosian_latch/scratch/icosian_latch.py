"""Quick test (not a receipt): the latch with icosian Brandt towers (the H4 fold's icosians) against zeta of Q(sqrt5).
Tom, 2026-11-20: "fold into the latch". The record's E8 -> H4 fold lands on the icosian ring (plans_2026-11-18/h4_fold); its
Eichler orders of prime level l give Brandt towers over K = Q(sqrt5) (compute/sage/icosian_167, read end to end; ic_core
imported unchanged, its build and class steps redone here with the level l as a parameter). RH for zeta_K gives RH for zeta.
Hecke prime q = (2), inert, N(q) = 4: Ramanujan |t| <= 4, photon 5.
  zeta_K: D_K(x) = (1/pi) int ghat^2 16 sin^2(tau log 4) k_K - 2 (1/pi) int ghat^2 [16 comb_x - 16 cos^2(tau log 4) comb_16x],
          k_K = 2 (Re psi(1/4 + i tau/2) - log pi) + log 5,  comb_y = sum_{n <= y} Lambda(n)(1 + chi_5(n)) n^{-1/2} cos(tau log n)
          (the explicit formula of zeta_K = zeta L(chi_5); no zero used);
  Brandt: D_B(l, x) = sum_cusp (16 - t^2) sum over the lifts (+-theta + 2 pi k)/log 4, |tau| <= T1, of r(tau) ghat_x(tau)^2,
          t = 4 cos theta the eigenvalues of B((2)) on the level-(l) Eichler order, the photon 5 removed;
  W0: r = 1;  W1: r = (2 log(|tau|/2 pi) + log 5)/(2 pi), the smooth zero density of zeta_K.
Score as in latch_battery: spread max/min over the windows of D_B/D_K (1 = the latch's input met), as l grows.
Run (repository root): sage -python intake/raw/plans_2026-11-20/icosian_latch/scratch/icosian_latch.py
"""
import os, sys, json, time, importlib.util
import numpy as np
from multiprocessing import Pool

ROOT = os.getcwd()
sys.path.insert(0, os.path.join(ROOT, 'compute', 'sage', 'icosian_167'))
spec = importlib.util.spec_from_file_location('be', os.path.join('compute', 'sage', 'born_exact', 'born_exact.py'))
be = importlib.util.module_from_spec(spec); sys.modules['be'] = be; spec.loader.exec_module(be)
HERE = os.path.dirname(os.path.abspath(__file__))
LEVELS = [47, 67, 97, 127, 167, 227, 257]
XS = [2.0, 2.5, 3.0, 4.0, 5.0, 7.0, 11.0]
T1 = 3000.0
LQ = np.log(4.0)
TINV = 40


def chi5(n):
    return {0: 0, 1: 1, 4: 1, 2: -1, 3: -1}[n % 5]


def lamK(n):
    return be.vonmangoldt(n) * (1 + chi5(n))


def build_and_B2(l):
    """ic_build.py and ic_classes.py run_classes at level l: the Eichler order O = I cap pi I pi^-1, nrd pi = l, its right
    ideal classes by (2)-neighbours, the mass check (l^2 + 1)/60, and B((2))."""
    from ic_core import (icosian_units, coords, hnf, is_order, Ideal, A, qi, qj, qk, intersect, is_sub, elt, invariant,
                         equivalent, left_order_units, PrimeData, neighbours)
    from sage.all import QQ, ZZ, matrix
    t0 = time.time()
    MI = hnf(matrix(QQ, [coords(u) for u in icosian_units()]))
    r = int(l ** 0.5) + 1
    cands = sorted([(a, b, c, -b - c) for a in range(0, r) for b in range(-r, r + 1) for c in range(-r, r + 1)
                    if a * a + b * b + c * c + (b + c) ** 2 == l], key=lambda t: (-t[0], t))
    a, b, c, d = cands[0]
    pi = A(a) + b * qi + c * qj + d * qk
    assert pi.reduced_norm() == l
    pinv = pi ** -1
    Mconj = hnf(matrix(QQ, [coords(pi * elt(rr) * pinv) for rr in MI.rows()]))
    MO = intersect(MI, Mconj)
    assert is_order(MO) and is_sub(l * MI, MO)
    O = Ideal(MO, 1)
    P2 = PrimeData(O, 2, 2, True)
    classes, invs, bucket, rows = [O], [invariant(O, TINV)], {}, []
    bucket.setdefault(invs[0], []).append(0)
    i = 0
    while i < len(classes):
        row = {}
        for J in neighbours(classes[i], P2):
            inv = invariant(J, TINV)
            hit = next((cc for cc in bucket.get(inv, []) if equivalent(classes[cc], J)), None)
            if hit is None:
                classes.append(J); invs.append(inv); bucket.setdefault(inv, []).append(len(classes) - 1)
                hit = len(classes) - 1
            row[hit] = row.get(hit, 0) + 1
        rows.append(row)
        i += 1
    h = len(classes)
    e = [left_order_units(I) // 2 for I in classes]
    mass_ok = sum(QQ(1) / x for x in e) == QQ(l * l + 1) / 60
    B = np.array([[rows[a_].get(b_, 0) for b_ in range(h)] for a_ in range(h)], dtype=float)
    # self-adjoint for <x, y> = sum x_i y_i / e_i ... diag(1/e) B symmetric: eigenvalues of the symmetrised matrix
    s = np.sqrt(np.array(e, dtype=float))
    S = (B * s[None, :]) / s[:, None]      # E^{-1/2} B E^{1/2} = E^{1/2} M E^{1/2}, symmetric since B = E M, M = E^{-1} B symmetric
    assert np.max(np.abs(S - S.T)) < 1e-9
    S = (S + S.T) / 2
    t = np.linalg.eigvalsh(S)
    return dict(l=l, h=h, mass_ok=bool(mass_ok), sym_err=float(np.max(np.abs((B / np.array(e)[:, None]) - (B / np.array(e)[:, None]).T))),
                t=t.tolist(), secs=time.time() - t0)


def window(x):
    L = np.log(x) / 2
    wn, wt = be.nodes(L)
    gv = be.qbump(wn, L)
    taus, tw = be.tau_grid(T1)
    f2 = be.cos_transform(gv, wn, wt, taus) ** 2 * tw
    kK = 2 * be.archK(taus) + np.log(5.0)
    s2 = np.sin(taus * LQ) ** 2; c2 = np.cos(taus * LQ) ** 2
    comb = lambda y: sum(lamK(n) / np.sqrt(n) * np.cos(taus * np.log(n)) for n in range(2, int(y) + 1) if lamK(n))
    D = (1 / np.pi) * np.sum(f2 * 16 * s2 * kK) - 2 * (1 / np.pi) * np.sum(f2 * (16 * comb(x) - 16 * c2 * comb(16 * x)))
    return dict(x=x, D=float(D), wn=wn, wt=wt, gv=gv)


WIN = {}


def init():
    for x in XS:
        WIN[x] = window(x)


def task(args):
    t, x = args
    d = WIN[x]
    t = np.array(t)
    cusp = t[np.abs(t - 5.0) > 1e-6]
    assert len(cusp) == len(t) - 1
    th = np.arccos(np.clip(cusp / 4.0, -1, 1))
    K = int(T1 * LQ / (2 * np.pi)) + 2
    ks = np.arange(-K, K + 1)
    s_flat = np.zeros(len(th)); s_dens = np.zeros(len(th))
    for sg in (1, -1):
        fr = ((sg * th)[:, None] + 2 * np.pi * ks[None, :]) / LQ
        m = np.abs(fr) <= T1
        g2 = np.zeros_like(fr)
        g2[m] = be.cos_transform(d['gv'], d['wn'], d['wt'], np.abs(fr[m])) ** 2
        r = np.maximum(2 * np.log(np.maximum(np.abs(fr), 1e-300) / (2 * np.pi)) + np.log(5.0), 0) / (2 * np.pi)
        s_flat += g2.sum(axis=1); s_dens += (g2 * r).sum(axis=1)
    base = 16 - cusp ** 2
    return dict(x=x, W0=float(np.sum(base * s_flat)), W1=float(np.sum(base * s_dens)), max_t=float(np.max(np.abs(cusp))))


if __name__ == '__main__':
    t0 = time.time()
    with Pool(len(LEVELS)) as pool:
        towers = pool.map(build_and_B2, LEVELS)
    for tw in towers:
        print(f"level {tw['l']:4d}: h = {tw['h']:5d}, mass check {tw['mass_ok']}, Eichler symmetry err {tw['sym_err']:.0e}, "
              f"{tw['secs']:.0f} s", flush=True)
    init()
    print("windows " + " ".join(f"{x:g}" for x in XS) + "; D_K: " + " ".join(f"{WIN[x]['D']:.4g}" for x in XS), flush=True)
    with Pool(15, initializer=init) as pool:
        rows = pool.map(task, [(tw['t'], x) for tw in towers for x in XS])
    out = []
    for i, tw in enumerate(towers):
        rs = rows[i * len(XS):(i + 1) * len(XS)]
        line = f"level {tw['l']:4d} h {tw['h']:5d} max|t_cusp| {max(r['max_t'] for r in rs):.4f} (bound 4):"
        rec = dict(l=tw['l'], h=tw['h'])
        for k in ('W0', 'W1'):
            R = np.array([r[k] / WIN[r['x']]['D'] for r in rs])
            rec[k] = dict(R=R.tolist(), spread=float(R.max() / R.min()))
            line += f"  {k} spread {R.max() / R.min():7.3f} [" + " ".join(f"{v / R.mean():.2f}" for v in R) + "]"
        print(line, flush=True)
        out.append(rec)
    json.dump(dict(windows={str(x): WIN[x]['D'] for x in XS}, towers=[{k: v for k, v in t.items() if k != 't'} for t in towers],
                   results=out, seconds=time.time() - t0), open(os.path.join(HERE, 'icosian_latch.json'), 'w'), indent=1)
    print(f"elapsed {time.time() - t0:.0f} s")
