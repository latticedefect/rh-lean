# fv_run.py -- exp_fricke_parity_v2 driver: free-coefficient and fixed-map Gram fits of the odd window forms.
# Usage: sage -python fv_run.py  (reads data/qx_<p>.npz written by fv_qx.py; writes data/fits.json and prints the tables)
import json, math, time
import numpy as np
import fv_core as C

DST = "/Users/tomblackburn/Developer/rh-lean/compute/receipts/2026-10-29_fricke_parity_v2/data/"
rng = np.random.default_rng(20261029)
t0 = time.time()
ELL = 2
TG = 0.2 * np.arange(-40, 41)               # real-time grid
BG = 0.05 * np.arange(0, 81)                # imaginary-time grid
BETA_C = 0.5                                # complex time t + i beta
SGRID = np.exp(np.linspace(math.log(0.02), math.log(20.0), 241))
BGRID = np.linspace(-2.0, 2.0, 17)


def control_spec(n):
    z = rng.normal(size=n) + 1j * rng.normal(size=n); z /= np.linalg.norm(z)
    a = {q: rng.uniform(-2 * math.sqrt(q), 2 * math.sqrt(q), size=n) for q in C.PR}
    return dict(w=6 * np.abs(z) ** 2, a=a, eps=None, chk={})


def rows_of(spec):
    out = {'eta': spec['w']}
    if spec['eps'] is not None: out['eta_Wodd'] = np.where(spec['eps'] < 0, spec['w'], 0.0)
    return out


def families(a, N):
    lam = (ELL + 1) - a[ELL]
    fam = {
        'real time e^{itH}': np.exp(1j * np.outer(lam, TG)),
        'imag time e^{-bH}': np.exp(-np.outer(lam, BG)),
        'complex time e^{i(t+i.5)H}': np.exp(1j * np.outer(lam, TG)) * np.exp(-BETA_C * lam)[:, None],
        'primes 2357 exps<=3 (no window)': np.array([C.a_n(a, n) for n in C.smooth(10 ** 9, 3)]).T,
        'primes 2357 window n<N': np.array([C.a_n(a, n) for n in C.smooth(N)]).T,
        'prime 2 window 2^j<N (2026-10-26)': np.array([C.a_n(a, 2 ** j) for j in range(20) if 2 ** j < N]).T,
    }
    return fam, lam


def fixed_maps(Tt, Li, a, mu, lam, N):
    """best scalar fits of the fixed (no free coefficient) maps; returns {name: (d, params)}"""
    res = {}
    best = (9.0, None); bestc = (9.0, None)
    for s in SGRID:
        Gv = C.g_odd(N, s * lam)                  # (15, forms)
        for b in BGRID:
            wt = mu * np.exp(-2 * b * s * lam)
            R = Li @ ((Gv * wt[None, :]) @ Gv.T) @ Li.T
            d, c = C.scalar_fit(Tt, R)
            if b == 0 and d < best[0]: best = (d, dict(s=float(s), c=c))
            if d < bestc[0]: bestc = (d, dict(s=float(s), beta=float(b), c=c))
    res['F1 2pi g(sH)P'] = best
    res['F3 complex/heat g(sH)e^{-bsH}P'] = bestc
    ns = C.smooth(N); An = np.array([C.a_n(a, n) / math.sqrt(n) for n in ns])     # (n, forms)
    best4 = (9.0, None)
    for s in SGRID:
        gx = C.g_odd(N, s * np.log(np.array(ns, float)))     # (15, n)
        V = gx @ An                                           # (15, forms): v_g in the eigenbasis
        R = Li @ ((V * mu[None, :]) @ V.T) @ Li.T
        d, c = C.scalar_fit(Tt, R)
        if d < best4[0]: best4 = (d, dict(s=float(s), c=c))
    res['F4 sum_n g(s log n) n^-1/2 T(n)P, n<N'] = best4
    return res


def targets(p, N):
    out = {}
    Q, A0 = C.target_eta(N); out['Q_eta (mp)'] = C.ortho(Q, A0)
    try:
        Z = np.load(DST + "qx_%d.npz" % p)
        for X in (2.5, 3.5, 5.0):
            out['Q^(%g)' % X] = C.ortho(Z['QX_%g' % X], Z['A0'])
        out['_gate Q_eta float vs mp'] = float(np.linalg.norm(C.ortho(Z['Qeta'], Z['A0'])[0] - out['Q_eta (mp)'][0])
                                              / np.linalg.norm(out['Q_eta (mp)'][0]))
    except FileNotFoundError:
        pass
    return out


ALL = {}
for p in (1013, 5003, 20021):
    N = C.NOF[p]
    spec = C.spectral(p)
    big = spec['w'] > 1e-12 * spec['w'].max()
    ctrl = control_spec(int(big.sum()))
    TT = targets(p, N)
    gate = TT.pop('_gate Q_eta float vs mp', None)
    ALL[p] = dict(N=N, checks=spec['chk'], gate_Qeta_float_vs_mp=gate, targets={}, fits=[])
    for tn, (Tt, Li) in TT.items():
        ev = np.linalg.eigvalsh(Tt)
        ALL[p]['targets'][tn] = dict(eig_low=[float(x) for x in ev[:3]], n_neg=int(np.sum(ev < -1e-9 * np.max(np.abs(ev)))))
    for src, sp in (('Brandt', spec), ('control', ctrl)):
        a = {q: sp['a'][q][big] if src == 'Brandt' else sp['a'][q] for q in C.PR}
        rows = {k: (v[big] if src == 'Brandt' else v) for k, v in rows_of(sp).items()}
        fam, lam = families(a, N)
        for rn, w in rows.items():
            for metric, mu in (('E', w), ('Pen2', w * (4 * ELL - a[ELL] ** 2))):
                for tn, (Tt, Li) in TT.items():
                    for fn, F in fam.items():
                        r = C.free_fit(Tt, F, mu)
                        ALL[p]['fits'].append(dict(src=src, row=rn, metric=metric, target=tn, family=fn, kind='free', **r))
                    for fn, (d, par) in fixed_maps(Tt, Li, a, mu, lam, N).items():
                        ALL[p]['fits'].append(dict(src=src, row=rn, metric=metric, target=tn, family=fn, kind='fixed', d=d, par=par))
    print("p=%d done (%.0fs)" % (p, time.time() - t0), flush=True)

json.dump(ALL, open(DST + "fits.json", "w"), indent=1, default=float)
# compact table
for p, R in ALL.items():
    print("\n== p = %d (N = %d); targets: %s; gate Q_eta float vs mp: %s" % (p, R['N'], {k: (round(v['eig_low'][0], 6), v['n_neg']) for k, v in R['targets'].items()}, R['gate_Qeta_float_vs_mp']))
    for f in R['fits']:
        if f['kind'] == 'free':
            print("%-7s %-8s %-4s %-12s %-36s d=%.2e  d_expl=%.2e  rank=%d/%d  fit inertia=%s" % (f['src'], f['row'], f['metric'], f['target'], f['family'], f['d'], f['d_explicit'], f['rank'], f['m'], f['inertia_fit']))
        else:
            print("%-7s %-8s %-4s %-12s %-36s d=%.3f  %s" % (f['src'], f['row'], f['metric'], f['target'], f['family'], f['d'], f['par']))
print("seconds %.0f" % (time.time() - t0))
