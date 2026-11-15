# mp_orbital_235.py -- exp mp_orbital_235 (registered 2026-11-15, compute/receipts/2026-11-15_mp_orbital_235/proposal.md).
# Where are (log 2, log 3, log 5) the frequencies of a circular orbit of a Myers-Perry black hole, dimension by dimension?
# Metric: Emparan-Reall (42)-(44), mu = 1.  Frequencies: from the metric alone, by the linearised geodesic flow
#   H_qq = u^T dG G^-1 dG u - 1/2 u^T ddG u,   H_qp = -G^-1 dG u,   H_pp = G^-1,   u = (1, Omega)   (per unit t).
# Cases: A one spin, orbit in the spinning plane; B one spin, orbit in a plane that does not spin; E all spins equal.
# Usage (repository root):
#   sage -python compute/sage/mp_orbital_235/mp_orbital_235.py OUTDIR          the registered run
#   sage -python compute/sage/mp_orbital_235/mp_orbital_235.py OUTDIR smoke    code paths at d = 12 and at
#        unregistered points of d = 4 only (not registered values)
import os, sys, json, math, time, random, itertools
import numpy as np
import sympy as sp
import mpmath as mp
from scipy.optimize import brentq, fsolve, minimize_scalar
from scipy.integrate import solve_ivp

L2, L3, L5 = math.log(2.0), math.log(3.0), math.log(5.0)
SEED = 20261115
np.seterr(all='ignore')


def planes(d):
    return (d - 1) // 2, (1 if d % 2 == 0 else 2)


def a_ext(d):
    """extremal equal spin and its horizon radius (mu = 1): double root of (r^2 + a^2)^N = r^eps."""
    N, eps = planes(d)
    re = (eps / (2.0 * N)) ** (N / (2.0 * N - eps))
    return re * math.sqrt(2.0 * N / eps - 1.0), re


def spins(case, a):
    return {'A': (a, 0.0, 0.0), 'B': (0.0, a, 0.0), 'E': (a, a, a)}[case]


def horizon(d, case, a):
    """largest root of Pi(r) = r^eps, or None."""
    N, eps = planes(d)
    a1, a2, a3 = spins(case, a)

    def f(r):
        Pi = r * r + a1 * a1
        if N >= 2:
            Pi = Pi * (r * r + a2 * a2) * (r * r + a3 * a3) ** (N - 2)
        return Pi - r ** eps
    grid = np.geomspace(1e-7, 20.0 * max(1.0, a), 6000)
    v = f(grid)
    k = np.where((v[:-1] <= 0) & (v[1:] > 0))[0]
    if len(k) == 0:
        return None
    return brentq(f, grid[k[-1]], grid[k[-1] + 1], xtol=1e-15)


class Model:
    """Symbolic reduced metric on the totally geodesic slice (t, phi, r [, x, y] [, al]) and the Hessian blocks."""

    def __init__(self, d, case, wrong=False):
        self.d, self.case = d, case
        N, eps = planes(d)
        if wrong:
            eps = eps + 1
        self.N, self.eps = N, eps
        self.has_xy, self.has_al = (N >= 2), (d % 2 == 0)
        r, a = sp.symbols('r a', positive=True)
        Om, x, y, al = sp.symbols('Om x y al', real=True)
        a1, a2, a3 = {'A': (a, 0, 0), 'B': (0, a, 0), 'E': (a, a, a)}[case]
        s = x ** 2 + y ** 2 if self.has_xy else 0
        m1sq = 1 - s - (al ** 2 if self.has_al else 0)
        Pi = r ** 2 + a1 ** 2
        if self.has_xy:
            Pi = Pi * (r ** 2 + a2 ** 2) * (r ** 2 + a3 ** 2) ** (N - 2)
        F = 1 - a1 ** 2 * m1sq / (r ** 2 + a1 ** 2) - (a2 ** 2 * s / (r ** 2 + a2 ** 2) if self.has_xy else 0)
        U = r ** eps / (Pi * F)
        coords = ['t', 'ph', 'r'] + (['x', 'y'] if self.has_xy else []) + (['al'] if self.has_al else [])
        sym = {'r': r, 'x': x, 'y': y, 'al': al}
        ix = {c: i for i, c in enumerate(coords)}
        n = len(coords)
        th = [0] * n
        th[ix['t']] = 1
        th[ix['ph']] = -a1 * m1sq
        if self.has_xy:
            th[ix['x']] = a2 * y
            th[ix['y']] = -a2 * x
        dm = [0] * n
        if self.has_xy:
            dm[ix['x']] = x
            dm[ix['y']] = y
        if self.has_al:
            dm[ix['al']] = al
        G = sp.zeros(n, n)
        for i in range(n):
            for j in range(n):
                G[i, j] = U * th[i] * th[j] + (r ** 2 + a1 ** 2) * dm[i] * dm[j] / m1sq
        G[ix['t'], ix['t']] += -1
        G[ix['r'], ix['r']] += Pi * F / (Pi - r ** eps)
        G[ix['ph'], ix['ph']] += (r ** 2 + a1 ** 2) * m1sq
        if self.has_xy:
            G[ix['x'], ix['x']] += r ** 2 + a2 ** 2
            G[ix['y'], ix['y']] += r ** 2 + a2 ** 2
        if self.has_al:
            G[ix['al'], ix['al']] += r ** 2
        self.coords, self.ix, self.n = coords, ix, n
        self.nc = [c for c in coords if c not in ('t', 'ph')]
        base = {x: 0, y: 0, al: 0}
        G0 = G.subs(base)
        dG = {q: G.diff(sym[q]).subs(base) for q in self.nc}
        d2G = {(p, q): G.diff(sym[p], sym[q]).subs(base) for p in self.nc for q in self.nc}
        Gi = sp.zeros(n, n)
        t, ph = ix['t'], ix['ph']
        det = G0[t, t] * G0[ph, ph] - G0[t, ph] ** 2
        Gi[t, t], Gi[ph, ph], Gi[t, ph], Gi[ph, t] = G0[ph, ph] / det, G0[t, t] / det, -G0[t, ph] / det, -G0[t, ph] / det
        for c in self.nc:
            Gi[ix[c], ix[c]] = 1 / G0[ix[c], ix[c]]
        u = sp.zeros(n, 1)
        u[t], u[ph] = 1, Om
        Hqq = {(p, q): (u.T * dG[p] * Gi * dG[q] * u)[0] - sp.Rational(1, 2) * (u.T * d2G[(p, q)] * u)[0]
               for p in self.nc for q in self.nc}
        Hqp = {(p, k): -(Gi * dG[p] * u)[ix[k]] for p in self.nc for k in self.nc}
        ex = {'A0': dG['r'][t, t], 'A1': dG['r'][t, ph], 'A2': dG['r'][ph, ph],
              'gtt': G0[t, t], 'gtp': G0[t, ph], 'gpp': G0[ph, ph],
              'wr2': Gi[ix['r'], ix['r']] * Hqq[('r', 'r')]}
        if self.has_al:
            ex['wal2'] = Gi[ix['al'], ix['al']] * Hqq[('al', 'al')]
        if self.has_xy:
            ex['alc'] = Gi[ix['x'], ix['x']]
            ex['gam'] = Hqq[('x', 'x')]
            ex['bet'] = Hqp[('x', 'y')]
        args = (r, a, Om)
        self.fnp = {k: sp.lambdify(args, v, 'numpy', cse=True) for k, v in ex.items()}
        self.fmp = {k: sp.lambdify(args, v, 'mpmath', cse=True) for k, v in ex.items()}
        m = len(self.nc)
        self.Hqq_m = sp.lambdify(args, sp.Matrix(m, m, lambda i, j: Hqq[(self.nc[i], self.nc[j])]), 'numpy', cse=True)
        self.Hqp_m = sp.lambdify(args, sp.Matrix(m, m, lambda i, j: Hqp[(self.nc[i], self.nc[j])]), 'numpy', cse=True)
        self.Hpp_m = sp.lambdify(args, sp.Matrix(m, m, lambda i, j: Gi[ix[self.nc[i]], ix[self.nc[j]]]), 'numpy', cse=True)
        full = (r, x, y, al, a)
        self.G_full = sp.lambdify(full, G, 'numpy', cse=True)
        self.dG_full = {q: sp.lambdify(full, G.diff(sym[q]), 'numpy', cse=True) for q in self.nc}
        if case == 'A':
            self.names = ['Om', 'r', 'perp']
        elif case == 'B':
            self.names = ['Om', 'r', '+', '-']
        else:
            self.names = ['Om', 'r', '+', '-'] + (['al'] if self.has_al else [])
        self.dirs = [1] if case == 'B' else [1, -1]

    # ---- numpy evaluation on arrays (or floats): returns dict of frequencies (nan where not real) and masks
    def freqs(self, a, r, sgn):
        a = np.asarray(a, dtype=float)
        r = np.asarray(r, dtype=float)
        z = np.zeros(np.broadcast(a, r).shape)
        f = self.fnp
        A0, A1, A2 = f['A0'](r, a, 0.0) + z, f['A1'](r, a, 0.0) + z, f['A2'](r, a, 0.0) + z
        disc = A1 * A1 - A0 * A2
        Om = (-A1 + sgn * np.sqrt(np.where(disc >= 0, disc, np.nan))) / A2
        norm = -((f['gtt'](r, a, 0.0) + z) + 2 * (f['gtp'](r, a, 0.0) + z) * Om + (f['gpp'](r, a, 0.0) + z) * Om * Om)
        valid = (disc >= 0) & (norm > 0) & (A2 > 0)
        sq = {}
        wr2 = f['wr2'](r, a, Om) + z
        sq['r'] = wr2
        out = {'Om': np.abs(Om), 'r': np.sqrt(np.where(wr2 > 0, wr2, np.nan))}
        if self.has_al:
            wal2 = f['wal2'](r, a, Om) + z
            sq['al'] = wal2
            out['al'] = np.sqrt(np.where(wal2 > 0, wal2, np.nan))
        if self.has_xy:
            k2 = (f['alc'](r, a, Om) + z) * (f['gam'](r, a, Om) + z)
            bet = f['bet'](r, a, Om) + z
            sq['xy'] = k2
            kap = np.sqrt(np.where(k2 >= 0, k2, np.nan))
            out['+'] = np.abs(kap + bet)
            out['-'] = np.abs(kap - bet)
        if self.case == 'A':
            out['perp'] = out['+'] if self.has_xy else out['al']
        for k in out:
            out[k] = np.where(valid, out[k], np.nan)
        return out, valid, sq

    # ---- mpmath evaluation at one point
    def freqs_mp(self, a, r, sgn):
        f = self.fmp
        A0, A1, A2 = f['A0'](r, a, 0), f['A1'](r, a, 0), f['A2'](r, a, 0)
        Om = (-A1 + sgn * mp.sqrt(A1 * A1 - A0 * A2)) / A2
        out = {'Om': abs(Om), 'r': mp.sqrt(f['wr2'](r, a, Om))}
        if self.has_al:
            out['al'] = mp.sqrt(f['wal2'](r, a, Om))
        if self.has_xy:
            kap = mp.sqrt(f['alc'](r, a, Om) * f['gam'](r, a, Om))
            bet = f['bet'](r, a, Om)
            out['+'], out['-'] = abs(kap + bet), abs(kap - bet)
        if self.case == 'A':
            out['perp'] = out['+'] if self.has_xy else out['al']
        return out

    def orbit(self, a, r, sgn):
        f = self.fnp
        A0, A1, A2 = float(f['A0'](r, a, 0.0)), float(f['A1'](r, a, 0.0)), float(f['A2'](r, a, 0.0))
        Om = (-A1 + sgn * math.sqrt(A1 * A1 - A0 * A2)) / A2
        norm = -(float(f['gtt'](r, a, 0.0)) + 2 * float(f['gtp'](r, a, 0.0)) * Om + float(f['gpp'](r, a, 0.0)) * Om * Om)
        return Om, norm


def triples(names):
    return list(itertools.permutations(names, 3))          # (n2, n3, n5): which frequency is log 2, log 3, log 5


def rel_errors(F, tr, targets=(L2, L3, L5)):
    """the two relative errors of the frequency ratios, to Omega if it is among the three, else to the log-5 one."""
    asg = dict(zip(tr, targets))
    ref = 'Om' if 'Om' in tr else tr[2]
    oth = [n for n in tr if n != ref]
    return [F[n] / F[ref] / (asg[n] / asg[ref]) - 1.0 for n in oth]


def delta(F, tr, targets=(L2, L3, L5)):
    e = rel_errors(F, tr, targets)
    return np.maximum(np.abs(e[0]), np.abs(e[1]))


def spin_grid(d, case, na):
    if case == 'E':
        amax = 2.0 * a_ext(d)[0]
    else:
        amax = 1.5 if d == 4 else (3.0 if d == 5 else 30.0)
    return np.geomspace(amax / 1000.0, amax, na), amax


def radius_grid(d, case, avals, nr):
    R = np.zeros((len(avals), nr))
    hor = []
    for j, a in enumerate(avals):
        rp = horizon(d, case, a)
        hor.append(rp)
        lo = rp * (1 + 1e-6) if rp else 0.02
        R[j] = np.geomspace(lo, 100.0 * max(1.0, a), nr)
    return R, hor


def describe(d, case, a, r):
    rp = horizon(d, case, a)
    o = {'a': a, 'r': r, 'horizon': rp is not None}
    if d == 4:
        o['a_over_M'], o['r_over_M'] = 2 * a, 2 * r
    if rp:
        o['r_plus'], o['a_over_rplus'], o['r_over_rplus'], o['Dstar'] = rp, a / rp, r / rp, 1.0 + (rp / a) ** 2
    if case == 'E':
        o['a_over_aext'] = a / a_ext(d)[0]
    return o


def map_case(d, case, na, nr, log):
    """M1 (where the frequencies are real) and M2 (the exact matches) for one dimension and case."""
    M = Model(d, case)
    avals, amax = spin_grid(d, case, na)
    R, hor = radius_grid(d, case, avals, nr)
    Aa = np.repeat(avals[:, None], nr, axis=1)
    hasH = np.array([h is not None for h in hor])
    m1, sols = {}, []
    for sgn in M.dirs:
        F, valid, sq = M.freqs(Aa, R, sgn)
        stable = valid.copy()
        for k in sq:
            stable &= (sq[k] > 0) if k != 'xy' else (sq[k] >= 0)
        nv = int(valid.sum())
        rec = {'valid_points': nv, 'stable_points': int(stable.sum()),
               'stable_points_with_horizon': int((stable & hasH[:, None]).sum()),
               'unreal_share': {k: (float(((sq[k] < 0) & valid).sum()) / nv if nv else None) for k in sq}}
        rows = np.where(stable.any(axis=1))[0]
        if len(rows):
            rec['least_spin_with_stable_orbit_grid'] = float(avals[rows[0]])
            rec['largest_spin_with_stable_orbit_grid'] = float(avals[rows[-1]])
            rowsH = [j for j in rows if hasH[j]]
            rec['least_spin_with_stable_orbit_and_horizon_grid'] = float(avals[rowsH[0]]) if rowsH else None
            wins = []
            for j in sorted(set([rows[0], rows[len(rows) // 4], rows[len(rows) // 2], rows[3 * len(rows) // 4], rows[-1]])):
                kk = np.where(stable[j])[0]
                wins.append({'a': float(avals[j]), 'horizon': bool(hasH[j]), 'r_in': float(R[j, kk[0]]),
                             'r_out': float(R[j, kk[-1]]), 'one_window': bool(len(kk) == kk[-1] - kk[0] + 1)})
            rec['stable_windows'] = wins
        m1['pro' if sgn > 0 else 'retro'] = rec
        # ---- exact matches
        for tr in triples(M.names):
            e = rel_errors(F, tr)
            ok = np.isfinite(e[0]) & np.isfinite(e[1])
            c = ok[:-1, :-1] & ok[1:, :-1] & ok[:-1, 1:] & ok[1:, 1:]

            def span(v):
                s = np.stack([v[:-1, :-1], v[1:, :-1], v[:-1, 1:], v[1:, 1:]])
                return (np.nanmin(s, axis=0) < 0) & (np.nanmax(s, axis=0) > 0)
            cand = np.argwhere(c & span(np.where(ok, e[0], 0.0)) & span(np.where(ok, e[1], 0.0)))
            seen = set()
            for (j, k) in cand[:400]:
                def fun(v):
                    Fv, val, _ = M.freqs(math.exp(v[0]), math.exp(v[1]), sgn)
                    ev = rel_errors(Fv, tr)
                    return [float(ev[0]), float(ev[1])]
                v0 = [math.log(math.sqrt(avals[j] * avals[j + 1])), math.log(math.sqrt(R[j, k] * R[j, k + 1]))]
                try:
                    v, info, ier, msg = fsolve(fun, v0, full_output=True, xtol=1e-13)
                except Exception:
                    continue
                res = fun(v)
                if ier != 1 or not np.all(np.isfinite(res)) or max(abs(res[0]), abs(res[1])) > 1e-9:
                    continue
                a_s, r_s = math.exp(v[0]), math.exp(v[1])
                rp = horizon(d, case, a_s)
                if a_s > amax * 1.0001 or r_s < (rp if rp else 0.02) or r_s > 100.0 * max(1.0, a_s):
                    continue
                key = (round(v[0], 5), round(v[1], 5))
                if key in seen:
                    continue
                seen.add(key)
                # polish at 30 digits
                mp.mp.dps = 30
                try:
                    def fmp(la, lr):
                        Fm = M.freqs_mp(mp.e ** la, mp.e ** lr, sgn)
                        asg = dict(zip(tr, (mp.log(2), mp.log(3), mp.log(5))))
                        ref = 'Om' if 'Om' in tr else tr[2]
                        oth = [nm for nm in tr if nm != ref]
                        return [Fm[nm] / Fm[ref] / (asg[nm] / asg[ref]) - 1 for nm in oth]
                    sol = mp.findroot(fmp, (mp.mpf(v[0]), mp.mpf(v[1])))
                    a_p, r_p = float(mp.e ** sol[0]), float(mp.e ** sol[1])
                    if abs(a_p / a_s - 1) < 1e-6 and abs(r_p / r_s - 1) < 1e-6:
                        a_s, r_s = a_p, r_p
                        polished = True
                    else:
                        polished = False
                except Exception:
                    polished = False
                Fv, val, sqv = M.freqs(a_s, r_s, sgn)
                o = {'d': d, 'case': case, 'direction': 'pro' if sgn > 0 else 'retro',
                     'log2_log3_log5': list(tr), 'polished_30_digits': polished,
                     'all_frequencies_real': bool(all(np.isfinite(float(Fv[nm])) for nm in M.names)),
                     'frequencies_over_Omega': {nm: float(Fv[nm] / Fv['Om']) for nm in M.names}}
                o.update(describe(d, case, a_s, r_s))
                sols.append(o)
    log('map d=%d case %s: stable points %s; exact matches %d' % (
        d, case, {k: v['stable_points'] for k, v in m1.items()}, len(sols)))
    return m1, sols


def extremal_cell(d, nr, log):
    """M3: least mismatch over the radius at the extremal equal-spin cell (d = 4: extremal Kerr)."""
    case = 'A' if d == 4 else 'E'
    M = Model(d, case)
    ae, re_ = a_ext(d)
    rr = np.geomspace(re_ * (1 + 1e-6), 100.0, nr)
    out = {'a_ext': ae, 'r_ext': re_, 'rows': []}
    cache = {}
    for sgn in M.dirs:
        F, valid, sq = M.freqs(ae, rr, sgn)
        cache[sgn] = F
        st = valid.copy()
        for k in sq:
            st &= (sq[k] > 0) if k != 'xy' else (sq[k] >= 0)
        kk = np.where(st)[0]
        out['stable_' + ('pro' if sgn > 0 else 'retro')] = (
            {'r_in': float(rr[kk[0]]), 'r_out': float(rr[kk[-1]]), 'points': int(len(kk))} if len(kk) else None)
        out['real_' + ('pro' if sgn > 0 else 'retro')] = {
            nm: int(np.isfinite(F[nm]).sum()) for nm in M.names}
        for tr in triples(M.names):
            dl = delta(F, tr)
            if not np.isfinite(dl).any():
                continue
            k = int(np.nanargmin(dl))
            lo, hi = rr[max(k - 1, 0)], rr[min(k + 1, nr - 1)]

            def g(x):
                Fv, val, _ = M.freqs(ae, x, sgn)
                v = float(delta(Fv, tr))
                return v if math.isfinite(v) else 1e9
            best_r, best = float(rr[k]), float(dl[k])
            try:
                o = minimize_scalar(g, bounds=(lo, hi), method='bounded', options={'xatol': 1e-13})
                if o.fun < best:
                    best_r, best = float(o.x), float(o.fun)
            except Exception:
                pass
            out['rows'].append({'direction': 'pro' if sgn > 0 else 'retro', 'log2_log3_log5': list(tr),
                                'delta': best, 'r': best_r, 'r_over_rext': best_r / re_})
    out['rows'].sort(key=lambda z: z['delta'])
    out['least'] = out['rows'][0] if out['rows'] else None
    log('extremal cell d=%d: a_ext=%.6f r_ext=%.6f least delta %s' % (
        d, ae, re_, ('%.4g %s %s at r=%.5f' % (out['least']['delta'], out['least']['direction'],
                                              out['least']['log2_log3_log5'], out['least']['r'])) if out['least'] else None))
    return out, M, rr, cache


def chance_rate(M, rr, cache, thr, n=1000):
    rng = np.random.default_rng(SEED)
    hits = 0
    trs = triples(M.names)
    for _ in range(n):
        t = (1.0, (L3 / L2) * (1 + rng.uniform(-0.5, 0.5)), (L5 / L2) * (1 + rng.uniform(-0.5, 0.5)))
        best = np.inf
        for sgn, F in cache.items():
            for tr in trs:
                dl = delta(F, tr, t)
                if np.isfinite(dl).any():
                    best = min(best, float(np.nanmin(dl)))
        hits += (best <= thr)
    return hits / float(n)


# ------------------------------------------------------------------ controls
def kerr_ratios2(aM, x):
    return (1.0 - 6.0 / x + 8.0 * aM * x ** -1.5 - 3.0 * aM * aM / x ** 2,
            1.0 - 4.0 * aM * x ** -1.5 + 3.0 * aM * aM / x ** 2)


def c1_points(points):
    M = Model(4, 'A')
    rows, worst = [], 0.0
    for aM, x in points:
        F, val, sq = M.freqs(abs(aM) / 2.0, x / 2.0, 1 if aM >= 0 else -1)
        rr, tt = kerr_ratios2(aM, x)
        e = max(abs(float(sq['r']) / float(F['Om']) ** 2 - rr), abs(float(sq['al']) / float(F['Om']) ** 2 - tt))
        worst = max(worst, e)
        rows.append({'a_over_M': aM, 'r_over_M': x, 'max_abs_diff_of_squared_ratios': e})
    return rows, worst


def full_metric(d, sp_list, X, wrong=False):
    """the whole Myers-Perry metric (all coordinates) at the point X, mpmath; d = 4, 5, 6, 7."""
    N, eps = planes(d)
    if wrong:
        eps += 1
    t, r = X[0], X[1]
    if d == 4:
        th = X[2]
        mu, dmu = [mp.sin(th)], [[mp.cos(th)]]
        alp, dalp = mp.cos(th), [-mp.sin(th)]
        nang = 1
    elif d == 5:
        th = X[2]
        mu, dmu = [mp.sin(th), mp.cos(th)], [[mp.cos(th)], [-mp.sin(th)]]
        alp, dalp, nang = None, None, 1
    elif d == 6:
        th, ch = X[2], X[3]
        mu = [mp.sin(th) * mp.cos(ch), mp.sin(th) * mp.sin(ch)]
        dmu = [[mp.cos(th) * mp.cos(ch), -mp.sin(th) * mp.sin(ch)], [mp.cos(th) * mp.sin(ch), mp.sin(th) * mp.cos(ch)]]
        alp, dalp, nang = mp.cos(th), [-mp.sin(th), mp.mpf(0)], 2
    elif d == 7:
        th, ch = X[2], X[3]
        mu = [mp.sin(th) * mp.cos(ch), mp.sin(th) * mp.sin(ch), mp.cos(th)]
        dmu = [[mp.cos(th) * mp.cos(ch), -mp.sin(th) * mp.sin(ch)], [mp.cos(th) * mp.sin(ch), mp.sin(th) * mp.cos(ch)],
               [-mp.sin(th), mp.mpf(0)]]
        alp, dalp, nang = None, None, 2
    else:
        raise ValueError
    Pi = mp.mpf(1)
    F = mp.mpf(1)
    for i in range(N):
        Pi *= r * r + sp_list[i] ** 2
        F -= sp_list[i] ** 2 * mu[i] ** 2 / (r * r + sp_list[i] ** 2)
    U = r ** eps / (Pi * F)
    g = mp.zeros(d, d)
    iph = 2 + nang
    one = [mp.mpf(0)] * d
    one[0] = mp.mpf(1)
    for i in range(N):
        one[iph + i] = -sp_list[i] * mu[i] ** 2
    for i in range(d):
        for j in range(d):
            g[i, j] = U * one[i] * one[j]
    g[0, 0] += -1
    g[1, 1] += Pi * F / (Pi - r ** eps)
    for i in range(N):
        c = r * r + sp_list[i] ** 2
        g[iph + i, iph + i] += c * mu[i] ** 2
        for p in range(nang):
            for q in range(nang):
                g[2 + p, 2 + q] += c * dmu[i][p] * dmu[i][q]
    if alp is not None:
        for p in range(nang):
            for q in range(nang):
                g[2 + p, 2 + q] += r * r * dalp[p] * dalp[q]
    return g


STENCIL = [(1, mp.mpf(4) / 5), (2, -mp.mpf(1) / 5), (3, mp.mpf(4) / 105), (4, -mp.mpf(1) / 280)]


def ricci_ratio(d, sp_list, X, wrong=False):
    """max |R_bc| / max sum |Gamma Gamma|, by 8th-order central differences at 60 digits."""
    mp.mp.dps = 60
    h = mp.mpf(10) ** (-7)
    X = [mp.mpf(v) for v in X]

    def gfun(Y):
        return full_metric(d, sp_list, Y, wrong)

    def dfun(fun, Y, c):
        acc = None
        for k, w in STENCIL:
            Yp, Ym = list(Y), list(Y)
            Yp[c] += k * h
            Ym[c] -= k * h
            term = (fun(Yp) - fun(Ym)) * (w / h)
            acc = term if acc is None else acc + term
        return acc

    def gamma(Y):
        g = gfun(Y)
        gi = g ** -1
        dg = [dfun(gfun, Y, c) for c in range(d)]
        G = [mp.zeros(d, d) for _ in range(d)]            # G[a][b, c]
        for b in range(d):
            for c in range(b, d):
                v = [dg[b][e, c] + dg[c][e, b] - dg[e][b, c] for e in range(d)]
                for a_ in range(d):
                    sm = mp.mpf(0)
                    for e in range(d):
                        sm += gi[a_, e] * v[e]
                    G[a_][b, c] = G[a_][c, b] = sm / 2
        return G

    def gamma_flat(Y):
        G = gamma(Y)
        return mp.matrix([[G[a_][b, c] for c in range(d) for b in range(d)] for a_ in range(d)])

    G = gamma(X)
    dG = [dfun(gamma_flat, X, c) for c in range(d)]           # dG[e][a, b + d*c]

    def D(e, a_, b, c):
        return dG[e][a_, b + d * c]
    worst, scale = mp.mpf(0), mp.mpf(0)
    for b in range(d):
        for c in range(b, d):
            R = mp.mpf(0)
            S = mp.mpf(0)
            for a_ in range(d):
                R += D(a_, a_, b, c) - D(b, a_, a_, c)
                for e in range(d):
                    t1 = G[a_][a_, e] * G[e][b, c]
                    t2 = G[a_][b, e] * G[e][a_, c]
                    R += t1 - t2
                    S += abs(t1) + abs(t2)
            worst, scale = max(worst, abs(R)), max(scale, S)
    return float(worst / scale)


def c3_structure(d, case, npts, rng):
    M = Model(d, case)
    worst, rows = 0.0, []
    ae = a_ext(d)[0]
    while len(rows) < npts:
        a = (rng.uniform(0.2, 0.8) * ae) if case == 'E' else rng.uniform(0.2, 0.8)
        r = rng.uniform(1.5, 4.0)
        sgn = rng.choice(M.dirs)
        Om, norm = M.orbit(a, r, sgn)
        if not (norm > 0):
            continue
        Hqq, Hqp, Hpp = (np.array(M.Hqq_m(r, a, Om), dtype=float), np.array(M.Hqp_m(r, a, Om), dtype=float),
                         np.array(M.Hpp_m(r, a, Om), dtype=float))
        Mat = np.block([[Hqp.T, Hpp], [-Hqq, -Hqp]])
        ev = np.linalg.eigvals(Mat) ** 2
        f = M.fnp
        pred = [-float(f['wr2'](r, a, Om))] * 2
        if M.has_al:
            pred += [-float(f['wal2'](r, a, Om))] * 2
        if M.has_xy:
            kap = np.sqrt(complex(float(f['alc'](r, a, Om)) * float(f['gam'](r, a, Om))))
            bet = float(f['bet'](r, a, Om))
            pred += [(1j * (bet + kap)) ** 2] * 2 + [(1j * (bet - kap)) ** 2] * 2
        pred = np.array(pred, dtype=complex)
        ev = list(ev)
        err = 0.0
        for pv in pred:                                    # greedy matching of the two multisets
            k = int(np.argmin([abs(x - pv) for x in ev]))
            err = max(err, abs(ev[k] - pv))
            ev.pop(k)
        err /= max(abs(pred).max(), 1e-300)
        worst = max(worst, err)
        rows.append({'a': a, 'r': r, 'direction': sgn, 'rel_err': err})
    return worst, rows


def integrate_freq(M, a, r0, sgn, mode, periods=40):
    """frequency per unit t of one small oscillation, from the full geodesic flow."""
    Om, norm = M.orbit(a, r0, sgn)
    ut = 1.0 / math.sqrt(norm)
    n, ix, nc = M.n, M.ix, M.nc
    m = len(nc)
    G0 = np.array(M.G_full(r0, 0.0, 0.0, 0.0, a), dtype=float)
    u0 = np.zeros(n)
    u0[ix['t']], u0[ix['ph']] = ut, ut * Om
    p0 = G0 @ u0
    F, val, sq = M.freqs(a, r0, sgn)
    f = M.fnp
    eps_ = 1e-6
    q = np.array([r0] + [0.0] * (m - 1))
    pn = np.zeros(m)
    if mode == 'r':
        q[0] = r0 * (1 + eps_)
        pred = float(F['r'])
        ev_i, ev_kind = nc.index('r'), 'p'
    elif mode == 'al':
        q[nc.index('al')] = eps_
        pred = float(F['al'])
        ev_i, ev_kind = nc.index('al'), 'p'
    else:
        s = 1.0 if mode == '+' else -1.0
        alc, gam, bet = float(f['alc'](r0, a, Om)), float(f['gam'](r0, a, Om)), float(f['bet'](r0, a, Om))
        q[nc.index('x')] = eps_
        pn[nc.index('y')] = s * eps_ * math.sqrt(gam / alc) * ut
        pred = abs(math.sqrt(alc * gam) * s + bet)
        ev_i, ev_kind = nc.index('y'), 'q'
    pos = {c: nc.index(c) for c in nc}

    def rhs(tau, sv):
        qq, pp = sv[:m], sv[m:]
        r_ = qq[pos['r']]
        x_ = qq[pos['x']] if 'x' in pos else 0.0
        y_ = qq[pos['y']] if 'y' in pos else 0.0
        al_ = qq[pos['al']] if 'al' in pos else 0.0
        Gm = np.array(M.G_full(r_, x_, y_, al_, a), dtype=float)
        p = p0.copy()
        for c in nc:
            p[ix[c]] = pp[pos[c]]
        u = np.linalg.solve(Gm, p)
        dq = np.array([u[ix[c]] for c in nc])
        dp = np.array([0.5 * u @ np.array(M.dG_full[c](r_, x_, y_, al_, a), dtype=float) @ u for c in nc])
        return np.concatenate([dq, dp])

    def event(tau, sv):
        return sv[m + ev_i] if ev_kind == 'p' else sv[ev_i]
    event.direction = 1.0
    T = periods * 2 * math.pi / (pred * ut)
    sol = solve_ivp(rhs, (0.0, T), np.concatenate([q, pn]), method='DOP853', rtol=1e-12, atol=1e-20, events=event,
                    max_step=2 * math.pi / (pred * ut) / 10.0)
    te = sol.t_events[0]
    te = te[te > 1e-9 * T]
    meas_tau = 2 * math.pi * (len(te) - 1) / (te[-1] - te[0])
    return {'mode': mode, 'predicted': pred, 'measured': meas_tau / ut, 'rel_diff': abs(meas_tau / ut / pred - 1.0),
            'crossings': int(len(te))}


def c4_igata():
    mp.mp.dps = 40
    M = Model(6, 'B')
    f = M.fmp

    def w2(a, r):
        A0, A2 = f['A0'](r, a, 0), f['A2'](r, a, 0)
        Om = mp.sqrt(-A0 / A2)
        return f['wr2'](r, a, Om)
    sol = mp.findroot(lambda a, r: [w2(a, r), mp.diff(lambda rr: w2(a, rr), r)], (mp.mpf('1.63'), mp.mpf('1.27')))
    a_s, r_s = sol[0], sol[1]
    a_ref = (15 * mp.sqrt(2 * mp.sqrt(10) - 5) / 4) ** (mp.mpf(1) / 3)
    r_ref = ((5 + mp.sqrt(10)) / 4) ** (mp.mpf(1) / 3)
    F, val, sq = M.freqs(float(a_s), float(r_s) * 1.0000001, 1)
    return {'a_found': mp.nstr(a_s, 15), 'a_igata': mp.nstr(a_ref, 15), 'r_found': mp.nstr(r_s, 15),
            'r_igata': mp.nstr(r_ref, 15), 'abs_diff_a': float(abs(a_s - a_ref)), 'abs_diff_r': float(abs(r_s - r_ref)),
            'pair_real_there': bool(float(sq['xy']) >= 0),
            'pass': bool(abs(a_s - a_ref) < 1e-6 and abs(r_s - r_ref) < 1e-6)}


def main():
    outdir = sys.argv[1]
    smoke = len(sys.argv) > 2 and sys.argv[2] == 'smoke'
    os.makedirs(outdir, exist_ok=True)
    logf = open(os.path.join(outdir, 'log.txt'), 'w')

    def log(s):
        line = '%s  %s' % (time.strftime('%H:%M:%S'), s)
        print(line, flush=True)
        logf.write(line + '\n')
        logf.flush()
    res = {'smoke': smoke, 'seed': SEED}
    if smoke:
        rows, worst = c1_points([(0.3, 7.0)])
        log('smoke d=4 vs Kerr closed forms at (0.3, 7): %.3e' % worst)
        log('smoke Ricci d=4 (Kerr), ratio %.3e ; wrong power %.3e' % (
            ricci_ratio(4, [mp.mpf('0.31')], ['0.1', '2.3', '0.9', '0.4']),
            ricci_ratio(4, [mp.mpf('0.31')], ['0.1', '2.3', '0.9', '0.4'], wrong=True)))
        M4 = Model(4, 'A')
        for mode in ('r', 'al'):
            log('smoke integration d=4 a/M=0.3 r=9M %s' % json.dumps(integrate_freq(M4, 0.15, 4.5, 1, mode, periods=12)))
        rng = random.Random(1)
        for case in ('A', 'B', 'E'):
            w, _ = c3_structure(12, case, 2, rng)
            log('smoke structure d=12 case %s: %.3e' % (case, w))
            m1, sols = map_case(12, case, 60, 200, log)
            log('smoke map d=12 %s: %s' % (case, json.dumps(m1)[:400]))
        ex, M, rr, cache = extremal_cell(12, 2001, log)
        log('smoke chance rate d=12 at 0.05: %.3f' % chance_rate(M, rr, cache, 0.05, n=20))
        logf.close()
        return
    t0 = time.time()
    # ---------------- controls
    C = {}
    rows, worst = c1_points([(0.5, 8.0), (0.9, 4.0), (-0.5, 10.0)])
    C['C1'] = {'points': rows, 'worst': worst}
    log('C1 points: worst %.3e' % worst)
    rng = random.Random(SEED)
    c2 = []
    for d in (5, 6, 7):
        N, eps = planes(d)
        sl = [mp.mpf(rng.uniform(0.2, 0.9)) for _ in range(N)]
        X = [rng.uniform(-1, 1), rng.uniform(1.5, 3.0)] + [rng.uniform(0.3, 1.2) for _ in range(d - 2)]
        good, bad = ricci_ratio(d, sl, X), ricci_ratio(d, sl, X, wrong=True)
        c2.append({'d': d, 'spins': [float(v) for v in sl], 'point': X, 'ratio': good, 'ratio_wrong_power': bad})
        log('C2 d=%d Ricci ratio %.3e, wrong power %.3e' % (d, good, bad))
    C['C2'] = {'rows': c2, 'pass': bool(all(z['ratio'] < 1e-25 and z['ratio_wrong_power'] > 1e-8 for z in c2))}
    c3 = {'structure': {}}
    for d, case in ((5, 'A'), (6, 'B'), (7, 'E')):
        w, rws = c3_structure(d, case, 5, rng)
        c3['structure']['%d%s' % (d, case)] = {'worst': w, 'rows': rws}
        log('C3(i) d=%d case %s worst %.3e' % (d, case, w))
    M4 = Model(4, 'A')
    integ = [dict(integrate_freq(M4, 0.45, 3.0, 1, mode), d=4, a=0.45, r=3.0) for mode in ('r', 'al')]
    M6 = Model(6, 'B')
    chosen = None
    for a in (2.0, 2.5, 3.0, 4.0):
        rp = horizon(6, 'B', a)
        rr = np.geomspace(rp * (1 + 1e-6), 100.0 * a, 40001)
        F, val, sq = M6.freqs(a, rr, 1)
        st = val & (sq['r'] > 0) & (sq['al'] > 0) & (sq['xy'] >= 0)
        kk = np.where(st)[0]
        if len(kk):
            chosen = (a, 0.5 * (rr[kk[0]] + rr[kk[-1]]), float(rr[kk[0]]), float(rr[kk[-1]]))
            break
    if chosen:
        for mode in ('r', '+', '-'):
            integ.append(dict(integrate_freq(M6, chosen[0], chosen[1], 1, mode), d=6, a=chosen[0], r=chosen[1],
                              window=[chosen[2], chosen[3]]))
    for z in integ:
        log('C3(ii) %s' % json.dumps(z))
    c3['integration'] = integ
    c3['pass'] = bool(all(v['worst'] < 1e-10 for v in c3['structure'].values()) and chosen is not None
                      and all(z['rel_diff'] < 1e-5 for z in integ))
    C['C3'] = c3
    C['C4'] = c4_igata()
    log('C4 %s' % json.dumps(C['C4']))
    # ---------------- the map
    M1, M2, M3 = {}, [], {}
    for d in range(4, 12):
        for case in (['A'] if d == 4 else ['A', 'B', 'E']):
            m1, sols = map_case(d, case, 400, 1200, log)
            M1['%d%s' % (d, case)] = m1
            M2 += sols
    for d in (16, 24):
        m1, sols = map_case(d, 'E', 400, 1200, log)
        M1['%dE' % d] = m1
        M2 += sols
    F1 = []
    for d in list(range(4, 12)) + [16, 24]:
        ex, M, rr, cache = extremal_cell(d, 20001, log)
        if d != 4 and ex['least'] and ex['least']['delta'] <= 1e-3:
            ex['chance_rate'] = chance_rate(M, rr, cache, ex['least']['delta'])
            F1.append({'d': d, 'least': ex['least'], 'chance_rate': ex['chance_rate']})
            log('F1 hit d=%d chance rate %.4f' % (d, ex['chance_rate']))
        M3[str(d)] = ex
    # ---------------- C1 second half: the earlier run's numbers at d = 4
    nat = [z for z in M3['4']['rows'] if z['direction'] == 'pro' and z['log2_log3_log5'] == ['r', 'perp', 'Om']][0]
    want = [(('r', 'perp', 'Om'), 1.04025, 2.49627), (('r', 'perp', 'Om'), 1.12917, 0.88110), (('r', 'Om', 'perp'), 2.64655, 2.17247)]
    found = []
    for tr, aM, rM in want:
        hit = [z for z in M2 if z['d'] == 4 and z['direction'] == 'pro' and tuple(z['log2_log3_log5']) == tr
               and abs(z['a_over_M'] - aM) < 1.5e-5 and abs(z['r_over_M'] - rM) < 1.5e-5]
        found.append({'log2_log3_log5': list(tr), 'a_over_M': aM, 'r_over_M': rM, 'found': bool(hit)})
    C['C1'].update({'extremal_delta': nat['delta'], 'extremal_r_over_M': 2 * nat['r'], 'earlier_solutions': found,
                    'd4_solutions_found': [(z['log2_log3_log5'], z['direction'], z['a_over_M'], z['r_over_M'])
                                           for z in M2 if z['d'] == 4]})
    C['C1']['pass'] = bool(worst < 1e-10 and abs(nat['delta'] - 0.0454) < 5e-5 and abs(2 * nat['r'] - 2.697) < 1e-3
                           and all(z['found'] for z in found))
    log('C1 %s' % json.dumps({k: C['C1'][k] for k in ('worst', 'extremal_delta', 'extremal_r_over_M', 'earlier_solutions', 'pass')}))
    F2 = [z for z in M2 if z['d'] >= 5 and z['horizon'] and z['all_frequencies_real']]
    F2_any = [z for z in M2 if z['d'] >= 5 and z['horizon']]
    controls = bool(C['C1']['pass'] and C['C2']['pass'] and C['C3']['pass'] and C['C4']['pass'])
    f1ok = [z for z in F1 if z['chance_rate'] <= 0.01]
    verdict = 'INCONCLUSIVE' if not controls else ('POS' if f1ok else ('MIXED' if F2_any else 'NEG'))
    res.update({'controls': C, 'controls_pass': controls, 'M1': M1, 'M2': M2, 'M3': M3, 'F1': F1,
                'F2_count_horizon': len(F2_any), 'F2_count_horizon_all_real': len(F2), 'verdict': verdict,
                'wall_s': time.time() - t0})
    json.dump(res, open(os.path.join(outdir, 'results.json'), 'w'), indent=1, default=float)
    log('matches: %d in all; d>=5 with a horizon %d (every frequency of the orbit real: %d); F1 hits %d' % (
        len(M2), len(F2_any), len(F2), len(F1)))
    log('controls C1 %s C2 %s C3 %s C4 %s   VERDICT %s   wall %.0f s' % (
        C['C1']['pass'], C['C2']['pass'], C['C3']['pass'], C['C4']['pass'], verdict, time.time() - t0))
    logf.close()


if __name__ == '__main__':
    main()
