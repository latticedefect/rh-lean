# mp_orbital_235_v2.py -- exp mp_orbital_235_v2 (registered 2026-11-15, compute/receipts/2026-11-15_mp_orbital_235_v2/
# proposal.md).  The dimension map of mp_orbital_235 again, with the guard `d g_phiphi/dr > 0` removed: an orbit is each
# real, timelike root Omega of the circular-orbit equation; its direction is read from the sign of Omega.  For equal spins
# the member of the pair (omega_+, omega_-) that equals Omega is dropped (`p` is the other one).  Everything unchanged is
# imported from mp_orbital_235.py (the metric, the Hessian blocks, the controls' routines).
# Usage (repository root):
#   sage -python compute/sage/mp_orbital_235/mp_orbital_235_v2.py OUTDIR          the registered run
#   sage -python compute/sage/mp_orbital_235/mp_orbital_235_v2.py OUTDIR smoke    d = 12, and d = 4 with the target
#        (log 2, log 3, log 7) and one unregistered excluded point (not registered values)
import os, sys, json, math, time, random
import numpy as np
import mpmath as mp
from scipy.optimize import fsolve, minimize_scalar
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mp_orbital_235 as v1
from mp_orbital_235 import (L2, L3, L5, SEED, planes, a_ext, horizon, triples, rel_errors, delta, spin_grid, radius_grid,
                            describe, kerr_ratios2, c1_points, ricci_ratio, c3_structure, integrate_freq, chance_rate)

LOGS = (L2, L3, L5)


class Model2(v1.Model):
    def __init__(self, d, case):
        super().__init__(d, case)
        if case == 'E':
            self.names = ['Om', 'r', 'p'] + (['al'] if self.has_al else [])
        self.roots = [1] if case == 'B' else [1, -1]

    def freqs(self, a, r, root):
        a = np.asarray(a, dtype=float)
        r = np.asarray(r, dtype=float)
        z = np.zeros(np.broadcast(a, r).shape)
        f = self.fnp
        A0, A1, A2 = f['A0'](r, a, 0.0) + z, f['A1'](r, a, 0.0) + z, f['A2'](r, a, 0.0) + z
        disc = A1 * A1 - A0 * A2
        Om = (-A1 + root * np.sqrt(np.where(disc >= 0, disc, np.nan))) / A2
        norm = -((f['gtt'](r, a, 0.0) + z) + 2 * (f['gtp'](r, a, 0.0) + z) * Om + (f['gpp'](r, a, 0.0) + z) * Om * Om)
        valid = (disc >= 0) & (norm > 0) & np.isfinite(Om)                       # no guard on d g_phiphi / dr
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
            if self.case == 'E':
                dp, dm = np.abs(out['+'] / out['Om'] - 1.0), np.abs(out['-'] / out['Om'] - 1.0)
                out['p'] = np.where(dp >= dm, out['+'], out['-'])
                out['_dev'] = np.minimum(dp, dm)
        if self.case == 'A':
            out['perp'] = out['+'] if self.has_xy else out['al']
        for k in out:
            out[k] = np.where(valid, out[k], np.nan)
        out['_Oms'] = np.where(valid, Om, np.nan)
        return out, valid, sq

    def freqs_mp(self, a, r, root):
        f = self.fmp
        A0, A1, A2 = f['A0'](r, a, 0), f['A1'](r, a, 0), f['A2'](r, a, 0)
        Om = (-A1 + root * mp.sqrt(A1 * A1 - A0 * A2)) / A2
        out = {'Om': abs(Om)}
        w = f['wr2'](r, a, Om)
        out['r'] = mp.sqrt(w) if w > 0 else mp.nan
        if self.has_al:
            w = f['wal2'](r, a, Om)
            out['al'] = mp.sqrt(w) if w > 0 else mp.nan
        if self.has_xy:
            k2 = f['alc'](r, a, Om) * f['gam'](r, a, Om)
            if k2 >= 0:
                kap, bet = mp.sqrt(k2), f['bet'](r, a, Om)
                out['+'], out['-'] = abs(kap + bet), abs(kap - bet)
                if self.case == 'E':
                    out['p'] = out['+'] if abs(out['+'] / out['Om'] - 1) >= abs(out['-'] / out['Om'] - 1) else out['-']
            else:
                out['+'] = out['-'] = out['p'] = mp.nan
        if self.case == 'A':
            out['perp'] = out['+'] if self.has_xy else out['al']
        return out


def polish(M, tr, root, la, lr, targets):
    """refine a double-precision solution at 30 digits; returns (a, r, note)."""
    mp.mp.dps = 30
    T = [mp.log(2), mp.log(3), mp.log(5)] if targets is LOGS else [mp.mpf(t) for t in targets]
    asg = dict(zip(tr, T))
    ref = 'Om' if 'Om' in tr else tr[2]
    oth = [nm for nm in tr if nm != ref]

    def fmp(x, y):
        Fm = M.freqs_mp(mp.e ** x, mp.e ** y, root)
        return [Fm[nm] / Fm[ref] / (asg[nm] / asg[ref]) - 1 for nm in oth]
    try:
        sol = mp.findroot(fmp, (mp.mpf(la), mp.mpf(lr)), tol=mp.mpf(10) ** (-40), maxsteps=40, verify=False)
        res = fmp(sol[0], sol[1])
        if max(abs(res[0]), abs(res[1])) < mp.mpf(10) ** (-20) and abs(sol[0] - la) < 1e-5 and abs(sol[1] - lr) < 1e-5:
            return float(mp.e ** sol[0]), float(mp.e ** sol[1]), 'refined at 30 digits'
        return None, None, 'refinement moved or did not converge'
    except Exception as ex:                                              # noqa
        return None, None, 'refinement raised %s' % type(ex).__name__


def map_case(d, case, na, nr, log, targets=LOGS):
    M = Model2(d, case)
    avals, amax = spin_grid(d, case, na)
    R, hor = radius_grid(d, case, avals, nr)
    Aa = np.repeat(avals[:, None], nr, axis=1)
    hasH = np.array([h is not None for h in hor])
    dnames = ['pro'] if case == 'B' else ['pro', 'retro']
    agg = {dn: {'valid': 0, 'stable': np.zeros(R.shape, dtype=bool), 'unreal': {}} for dn in dnames}
    sols, dev = [], 0.0
    for root in M.roots:
        F, valid, sq = M.freqs(Aa, R, root)
        stable = valid.copy()
        for k in sq:
            stable &= (sq[k] > 0) if k != 'xy' else (sq[k] >= 0)
        co = F['_Oms'] > 0
        for dn in dnames:
            dm = np.ones(R.shape, dtype=bool) if case == 'B' else (co if dn == 'pro' else ~co)
            agg[dn]['valid'] += int((valid & dm).sum())
            agg[dn]['stable'] |= (stable & dm)
            for k in sq:
                agg[dn]['unreal'][k] = agg[dn]['unreal'].get(k, 0) + int(((sq[k] < 0) & valid & dm).sum())
        if '_dev' in F and valid.any():
            dev = max(dev, float(np.nanmax(F['_dev'][valid])))
        for tr in triples(M.names):
            e = rel_errors(F, tr, targets)
            ok = np.isfinite(e[0]) & np.isfinite(e[1])
            c = ok[:-1, :-1] & ok[1:, :-1] & ok[:-1, 1:] & ok[1:, 1:]

            def span(v):
                s = np.stack([v[:-1, :-1], v[1:, :-1], v[:-1, 1:], v[1:, 1:]])
                return (s.min(axis=0) < 0) & (s.max(axis=0) > 0)
            seeds = [(math.log(math.sqrt(avals[j] * avals[j + 1])), math.log(math.sqrt(R[j, k] * R[j, k + 1])))
                     for (j, k) in np.argwhere(c & span(np.where(ok, e[0], 0.0)) & span(np.where(ok, e[1], 0.0)))[:400]]
            mis = np.where(ok, np.maximum(np.abs(e[0]), np.abs(e[1])), np.inf)
            if np.isfinite(mis).any():
                flat = np.argsort(mis, axis=None)[:5]
                for ind in flat:
                    j, k = np.unravel_index(ind, mis.shape)
                    if mis[j, k] < 0.05:
                        seeds.append((math.log(avals[j]), math.log(R[j, k])))
            seen = set()
            for v0 in seeds:
                def fun(v):
                    Fv, val, _ = M.freqs(math.exp(v[0]), math.exp(v[1]), root)
                    ev = rel_errors(Fv, tr, targets)
                    return [float(ev[0]), float(ev[1])]
                try:
                    v, info, ier, msg = fsolve(fun, list(v0), full_output=True, xtol=1e-13)
                except Exception:                                         # noqa
                    continue
                res = fun(v)
                if ier != 1 or not np.all(np.isfinite(res)) or max(abs(res[0]), abs(res[1])) > 1e-9:
                    continue
                a_s, r_s = math.exp(v[0]), math.exp(v[1])
                rp = horizon(d, case, a_s)
                if a_s > amax * 1.0001 or a_s < avals[0] * 0.9999 or r_s < (rp if rp else 0.02) or r_s > 100.0 * max(1.0, a_s):
                    continue
                key = (round(v[0], 5), round(v[1], 5))
                if key in seen:
                    continue
                seen.add(key)
                a_p, r_p, note = polish(M, tr, root, v[0], v[1], targets)
                if a_p is not None:
                    a_s, r_s = a_p, r_p
                Fv, val, sqv = M.freqs(a_s, r_s, root)
                st = bool(val) and all((float(sqv[k]) > 0) if k != 'xy' else (float(sqv[k]) >= 0) for k in sqv)
                o = {'d': d, 'case': case, 'root': root,
                     'direction': 'pro' if (case == 'B' or float(Fv['_Oms']) > 0) else 'retro',
                     'log2_log3_log5': list(tr), 'refinement': note, 'stable_orbit': st,
                     'dg_phiphi_dr': float(M.fnp['A2'](r_s, a_s, 0.0)),
                     'frequencies_over_Omega': {nm: float(Fv[nm] / Fv['Om']) for nm in M.names}}
                o.update(describe(d, case, a_s, r_s))
                sols.append(o)
    m1 = {}
    for dn in dnames:
        st = agg[dn]['stable']
        nv = agg[dn]['valid']
        rec = {'valid_points': nv, 'stable_points': int(st.sum()),
               'stable_points_with_horizon': int((st & hasH[:, None]).sum()),
               'unreal_share': {k: (v / float(nv) if nv else None) for k, v in agg[dn]['unreal'].items()}}
        rows = np.where(st.any(axis=1))[0]
        if len(rows):
            rec['least_spin_with_stable_orbit_grid'] = float(avals[rows[0]])
            rec['largest_spin_with_stable_orbit_grid'] = float(avals[rows[-1]])
            rec['spins_with_stable_orbit'] = int(len(rows))
            rowsH = [j for j in rows if hasH[j]]
            rec['least_spin_with_stable_orbit_and_horizon_grid'] = float(avals[rowsH[0]]) if rowsH else None
            rec['largest_spin_with_stable_orbit_and_horizon_grid'] = float(avals[rowsH[-1]]) if rowsH else None
            wins = []
            pick = sorted(set([rows[0], rows[len(rows) // 4], rows[len(rows) // 2], rows[3 * len(rows) // 4], rows[-1]]
                              + ([rowsH[0], rowsH[-1]] if rowsH else [])))
            for j in pick:
                kk = np.where(st[j])[0]
                wins.append({'a': float(avals[j]), 'horizon': bool(hasH[j]), 'r_plus': (float(hor[j]) if hasH[j] else None),
                             'r_in': float(R[j, kk[0]]), 'r_out': float(R[j, kk[-1]]),
                             'one_window': bool(len(kk) == kk[-1] - kk[0] + 1)})
            rec['stable_windows'] = wins
        m1[dn] = rec
    if case == 'E':
        m1['dropped_member_max_deviation_from_Omega'] = dev
    log('map d=%d case %s: stable %s, with horizon %s; exact matches %d%s' % (
        d, case, {dn: m1[dn]['stable_points'] for dn in dnames}, {dn: m1[dn]['stable_points_with_horizon'] for dn in dnames},
        len(sols), ('; dropped member dev %.2e' % dev) if case == 'E' else ''))
    return m1, sols


def extremal_cell(d, nr, log):
    case = 'A' if d == 4 else 'E'
    M = Model2(d, case)
    ae, re_ = a_ext(d)
    rr = np.geomspace(re_ * (1 + 1e-6), 100.0, nr)
    out = {'a_ext': ae, 'r_ext': re_, 'rows': []}
    cache = {}
    for root in M.roots:
        F, valid, sq = M.freqs(ae, rr, root)
        cache[root] = {k: v for k, v in F.items() if not k.startswith('_')}
        st = valid.copy()
        for k in sq:
            st &= (sq[k] > 0) if k != 'xy' else (sq[k] >= 0)
        kk = np.where(st)[0]
        tag = 'root%+d' % root
        out['valid_' + tag] = int(valid.sum())
        out['corotating_' + tag] = int((F['_Oms'] > 0).sum())
        out['stable_' + tag] = ({'r_in': float(rr[kk[0]]), 'r_out': float(rr[kk[-1]]), 'points': int(len(kk))} if len(kk) else None)
        out['radial_sq_over_Omega_sq_minmax_' + tag] = (
            [float(np.nanmin((sq['r'] / F['Om'] ** 2)[valid])), float(np.nanmax((sq['r'] / F['Om'] ** 2)[valid]))]
            if valid.any() else None)
        for tr in triples(M.names):
            dl = delta(F, tr)
            if not np.isfinite(dl).any():
                continue
            k = int(np.nanargmin(dl))
            lo, hi = rr[max(k - 1, 0)], rr[min(k + 1, nr - 1)]

            def g(x):
                Fv, val, _ = M.freqs(ae, x, root)
                v = float(delta(Fv, tr))
                return v if math.isfinite(v) else 1e9
            best_r, best = float(rr[k]), float(dl[k])
            try:
                o = minimize_scalar(g, bounds=(lo, hi), method='bounded', options={'xatol': 1e-13})
                if o.fun < best:
                    best_r, best = float(o.x), float(o.fun)
            except Exception:                                             # noqa
                pass
            Fv, val, sqv = M.freqs(ae, best_r, root)
            out['rows'].append({'root': root, 'direction': 'pro' if float(Fv['_Oms']) > 0 else 'retro',
                                'log2_log3_log5': list(tr), 'delta': best, 'r': best_r, 'r_over_rext': best_r / re_,
                                'stable_orbit': bool(all((float(sqv[q]) > 0) if q != 'xy' else (float(sqv[q]) >= 0) for q in sqv))})
    out['rows'].sort(key=lambda z: z['delta'])
    out['least'] = out['rows'][0] if out['rows'] else None
    log('extremal cell d=%d: a_ext=%.6f r_ext=%.6f stable %s least %s' % (
        d, ae, re_, {k: v for k, v in out.items() if k.startswith('stable_')},
        ('%.4g %s %s r=%.5f stable=%s' % (out['least']['delta'], out['least']['direction'], out['least']['log2_log3_log5'],
                                          out['least']['r'], out['least']['stable_orbit'])) if out['least'] else None))
    return out, M, rr, cache


def c4():
    mp.mp.dps = 40
    M = v1.Model(6, 'B')
    f = M.fmp

    def w2(a, r):
        A0, A2 = f['A0'](r, a, 0), f['A2'](r, a, 0)
        return f['wr2'](r, a, mp.sqrt(-A0 / A2))
    sol = mp.findroot(lambda a, r: [w2(a, r), mp.diff(lambda x: w2(a, x), r)], (mp.mpf('1.63'), mp.mpf('1.4')))
    a_ref = (15 * mp.sqrt(2 * mp.sqrt(10) - 5) / 4) ** (mp.mpf(1) / 3)
    r_ref = ((5 + 2 * mp.sqrt(10)) / 4) ** (mp.mpf(1) / 3)
    return {'a_found': mp.nstr(sol[0], 20), 'a_igata_eq64': mp.nstr(a_ref, 20), 'r_found': mp.nstr(sol[1], 20),
            'r_reference_mine': mp.nstr(r_ref, 20), 'abs_diff_a': float(abs(sol[0] - a_ref)),
            'abs_diff_r': float(abs(sol[1] - r_ref)),
            'pass': bool(abs(sol[0] - a_ref) < 1e-6 and abs(sol[1] - r_ref) < 1e-6)}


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
    if smoke:
        L7 = math.log(7.0)
        m1, sols = map_case(4, 'A', 400, 1200, lambda s: None, targets=(L2, L3, L7))      # d = 4 stability counts not printed
        for z in sols:
            log('smoke d=4 target (2,3,7): %s %s a/M=%.6f r/M=%.6f dgphiphi/dr=%.3f stable=%s %s' % (
                z['log2_log3_log5'], z['direction'], z['a_over_M'], z['r_over_M'], z['dg_phiphi_dr'], z['stable_orbit'], z['refinement']))
        # the same by the Kerr closed forms, brute force (prograde a > 0, retrograde a < 0), for comparison
        brute = set()
        rng = random.Random(3)
        for tr in triples(['r', 'perp', 'Om']):
            asg = dict(zip(tr, (L2, L3, L7)))
            tr2, tt2 = (asg['r'] / asg['Om']) ** 2, (asg['perp'] / asg['Om']) ** 2
            for _ in range(600):
                a0, x0 = rng.uniform(-3, 3), math.exp(rng.uniform(math.log(0.05), math.log(60)))
                try:
                    v, info, ier, msg = fsolve(lambda q: [kerr_ratios2(q[0], q[1])[0] - tr2, kerr_ratios2(q[0], q[1])[1] - tt2],
                                               [a0, x0], full_output=True, xtol=1e-13)
                except Exception:                                         # noqa
                    continue
                if ier == 1 and abs(v[0]) <= 3 and 0.04 < v[1] < 200 and (1 - 3 / v[1] + 2 * v[0] * v[1] ** -1.5) > 0:
                    brute.add((tr, round(v[0], 5), round(v[1], 5)))
        for b in sorted(brute):
            log('smoke brute force (closed forms): %s a/M=%.5f r/M=%.5f' % (list(b[0]), b[1], b[2]))
        M4 = Model2(4, 'A')
        rr = np.geomspace(0.05, 0.6, 400)
        F, val, sq = M4.freqs(0.65, rr, 1)
        A2 = M4.fnp['A2'](rr, 0.65, 0.0)
        kk = np.where(val & (sq['r'] > 0) & (sq['al'] > 0) & (A2 < 0))[0]
        log('smoke excluded region d=4 a/M=1.3: %d stable points with dgphiphi/dr < 0' % len(kk))
        if len(kk):
            r0 = float(rr[kk[len(kk) // 2]])
            for mode in ('r', 'al'):
                log('smoke integration d=4 a/M=1.3 r/M=%.4f %s' % (2 * r0, json.dumps(integrate_freq(M4, 0.65, r0, 1, mode, periods=10))))
        for case in ('A', 'B', 'E'):
            m1, sols = map_case(12, case, 60, 200, log)
            log('smoke map d=12 %s: %s' % (case, json.dumps(m1)[:500]))
        ex, M, rr, cache = extremal_cell(12, 2001, log)
        log('smoke chance rate d=12 at 0.05: %.3f' % chance_rate(M, rr, cache, 0.05, n=20))
        logf.close()
        return
    t0 = time.time()
    res = {'seed': SEED}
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
        c2.append({'d': d, 'ratio': good, 'ratio_wrong_power': bad})
        log('C2 d=%d Ricci ratio %.3e, wrong power %.3e' % (d, good, bad))
    C['C2'] = {'rows': c2, 'pass': bool(all(z['ratio'] < 1e-25 and z['ratio_wrong_power'] > 1e-8 for z in c2))}
    c3 = {'structure': {}}
    for d, case in ((5, 'A'), (6, 'B'), (7, 'E')):
        w, rws = c3_structure(d, case, 5, rng)
        c3['structure']['%d%s' % (d, case)] = {'worst': w}
        log('C3(i) d=%d case %s worst %.3e' % (d, case, w))
    M4 = Model2(4, 'A')
    integ = [dict(integrate_freq(M4, 0.45, 3.0, 1, mode), d=4, a=0.45, r=3.0) for mode in ('r', 'al')]
    M6 = Model2(6, 'B')
    chosen = None
    for a in (2.0, 2.5, 3.0, 4.0):
        rp = horizon(6, 'B', a)
        rr = np.geomspace(rp * (1 + 1e-6), 100.0 * a, 40001)
        F, val, sq = M6.freqs(a, rr, 1)
        st = val & (sq['r'] > 0) & (sq['al'] > 0) & (sq['xy'] >= 0)
        kk = np.where(st)[0]
        if len(kk):
            chosen = (a, 0.5 * (rr[kk[0]] + rr[kk[-1]]))
            break
    if chosen:
        for mode in ('r', '+', '-'):
            integ.append(dict(integrate_freq(M6, chosen[0], chosen[1], 1, mode), d=6, a=chosen[0], r=chosen[1]))
    for z in integ:
        log('C3(ii) %s' % json.dumps(z))
    c3['integration'] = integ
    c3['pass'] = bool(all(v['worst'] < 1e-10 for v in c3['structure'].values()) and chosen is not None
                      and all(z['rel_diff'] < 1e-5 for z in integ))
    C['C3'] = c3
    C['C4'] = c4()
    log('C4 %s' % json.dumps(C['C4']))
    c6 = [dict(integrate_freq(M4, 1.12917 / 2, 0.88110 / 2, 1, mode, periods=12), a_over_M=1.12917, r_over_M=0.88110)
          for mode in ('r', 'al')]          # 12 periods: the integration is slow near the ring
    C['C6'] = {'dg_phiphi_dr': float(M4.fnp['A2'](0.88110 / 2, 1.12917 / 2, 0.0)), 'integration': c6,
               'pass': bool(all(z['rel_diff'] < 1e-5 for z in c6))}
    log('C6 %s' % json.dumps(C['C6']))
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
    nat = [z for z in M3['4']['rows'] if z['direction'] == 'pro' and z['log2_log3_log5'] == ['r', 'perp', 'Om']]
    nat = min(nat, key=lambda z: z['delta'])
    want = [(('r', 'perp', 'Om'), 1.04025, 2.49627), (('r', 'perp', 'Om'), 1.12917, 0.88110), (('r', 'Om', 'perp'), 2.64655, 2.17247)]
    found = []
    for tr, aM, rM in want:
        hit = [z for z in M2 if z['d'] == 4 and z['direction'] == 'pro' and tuple(z['log2_log3_log5']) == tr
               and abs(z['a_over_M'] - aM) < 1.5e-5 and abs(z['r_over_M'] - rM) < 1.5e-5]
        found.append({'log2_log3_log5': list(tr), 'a_over_M': aM, 'r_over_M': rM, 'found': bool(hit)})
    C['C1'].update({'extremal_delta': nat['delta'], 'extremal_r_over_M': 2 * nat['r'], 'earlier_solutions': found})
    C['C1']['pass'] = bool(worst < 1e-10 and abs(nat['delta'] - 0.0454) < 5e-5 and abs(2 * nat['r'] - 2.697) < 1e-3
                           and all(z['found'] for z in found))
    log('C1 %s' % json.dumps(C['C1']))
    F2_hor = [z for z in M2 if z['d'] >= 5 and z['horizon']]
    F2_stable = [z for z in F2_hor if z['stable_orbit']]
    controls = bool(C['C1']['pass'] and C['C2']['pass'] and C['C3']['pass'] and C['C4']['pass'] and C['C6']['pass'])
    f1ok = [z for z in F1 if z['chance_rate'] <= 0.01]
    verdict = 'INCONCLUSIVE' if not controls else ('POS' if f1ok else ('MIXED' if F2_hor else 'NEG'))
    res.update({'controls': C, 'controls_pass': controls, 'M1': M1, 'M2': M2, 'M3': M3, 'F1': F1,
                'F2_count_horizon': len(F2_hor), 'F2_count_horizon_stable_orbit': len(F2_stable), 'verdict': verdict,
                'wall_s': time.time() - t0})
    json.dump(res, open(os.path.join(outdir, 'results.json'), 'w'), indent=1, default=float)
    log('matches: %d in all; d>=5 with a horizon %d (stable orbit: %d); F1 hits %d' % (len(M2), len(F2_hor), len(F2_stable), len(F1)))
    log('controls C1 %s C2 %s C3 %s C4 %s C6 %s   VERDICT %s   wall %.0f s' % (
        C['C1']['pass'], C['C2']['pass'], C['C3']['pass'], C['C4']['pass'], C['C6']['pass'], verdict, time.time() - t0))
    logf.close()


if __name__ == '__main__':
    main()
