# slot_posthoc.py -- after the run of slot_rule (post hoc, not registered).
#  (1) The run's flag `outermost` (no root of Pi(r) = r above the double root r_e) was evaluated from r_e (1 + 1e-9), where
#      Pi - r is below rounding; it is recomputed from r_e (1 + 1e-4).  (Pi(r) - r is convex for r > 0, so a double root is
#      its minimum and is always the outermost root; this recomputation only confirms it.)
#  (2) N = 6, the primary assignment (half, plane, orbit) on (log 2, log 3, log 5): the least mismatch over the whole
#      extremal family on stable orbits, and where it is.
# Usage (repository root): sage -python compute/sage/slot_rule/slot_posthoc.py OUTFILE
import sys, json, math
import numpy as np
sys.path.insert(0, 'compute/sage/slot_rule')
import slot_rule as S

R = json.load(open('compute/receipts/2026-11-15_slot_rule/data/results.json'))
out = {'outermost_recomputed': []}
for z in R['N6'] + R['N8']:
    spins = [z['a1'], z['a2']] + ([z['a3']] if 'a3' in z else [])
    rr = np.geomspace(z['r_e'] * (1 + 1e-4), 60.0, 200000)
    Pi = np.ones_like(rr)
    for a in spins:
        Pi = Pi * (rr * rr + a * a)
    out['outermost_recomputed'].append({'N': z['N'], 'primes': z.get('primes_on_half_plane_orbit', z.get('primes_on_half_plane2_plane3_orbit')),
                                        'run_flag': z['horizon']['outermost'], 'recomputed': bool(np.all(Pi - rr > 0)),
                                        'min_Pi_minus_r': float((Pi - rr).min())})
print('outermost:', [(q['primes'], q['run_flag'], q['recomputed']) for q in out['outermost_recomputed']])
M6 = S.GModel(6)
re = np.linspace(0.02, S.RE6 * (1 - 1e-9), 2000)
lt = np.linspace(math.log(1 + 1e-6), math.log(40.0), 2000)
RE, LT = np.meshgrid(re, lt, indexing='ij')
best = None
for branch in (1, -1):
    a1, a2 = S.ext6(RE, branch)
    for root in (1, -1):
        F, valid, stable = M6.freqs(a1, a2, 0.0, RE * np.exp(LT), root)
        E = S.errs(F, ['al', 'p2', 'Om'], [S.LG[2], S.LG[3], S.LG[5]])
        dl = np.where(stable, np.maximum(np.abs(E[0]), np.abs(E[1])), np.inf)
        j, k = np.unravel_index(np.argmin(dl), dl.shape)
        rec = {'mismatch': float(dl[j, k]), 'r_e': float(re[j]), 'a1': float(a1[j, k]), 'a2': float(a2[j, k]),
               'a2_over_a1': float(a2[j, k] / a1[j, k]), 'r_over_r_e': float(math.exp(lt[k])), 'branch': branch, 'root': root,
               'at_the_equal_spin_end': bool(j == len(re) - 1), 'stable_points': int(stable.sum())}
        print(rec)
        if best is None or rec['mismatch'] < best['mismatch']:
            best = rec
out['N6_primary_least_mismatch_over_the_extremal_family'] = best

#  (3) The run's solver accepts a grid cell only if both equations change sign inside it, so it misses a solution lying in
#      a thin region (the two zero sets crossing at a small angle between grid lines).  Here every grid point with mismatch
#      below 0.03 on a finer grid is used as a starting point for the same refinement (the same equations, tolerance 1e-10):
#      N = 6, every order; N = 8, the primary orders.
from scipy.optimize import fsolve
import itertools


def refine6(slots, targets, seeds, branch, root):
    found = {}
    for v0 in seeds:
        def fun(v):
            b1, b2 = S.ext6(v[0], branch)
            Fv, val, st = M6.freqs(b1, b2, 0.0, v[0] * math.exp(v[1]), root)
            return [float(e) for e in S.errs(Fv, slots, targets)]
        try:
            v, info, ier, msg = fsolve(fun, list(v0), full_output=True, xtol=1e-13)
        except Exception:
            continue
        r_ = fun(v)
        if ier != 1 or not np.all(np.isfinite(r_)) or max(abs(q) for q in r_) > 1e-10 or not (0.02 <= v[0] <= S.RE6 and 0 < v[1] <= math.log(40.0)):
            continue
        b1, b2 = S.ext6(v[0], branch)
        Fv, val, st = M6.freqs(b1, b2, 0.0, v[0] * math.exp(v[1]), root)
        found[(round(v[0], 8), round(v[1], 8))] = {
            'a1': float(b1), 'a2': float(b2), 'a2_over_a1': float(b2 / b1), 'r_e': float(v[0]), 'r_over_r_e': float(math.exp(v[1])),
            'stable_orbit': bool(st), 'direction': 'pro' if float(Fv['Oms']) > 0 else 'retro',
            'over_Omega': {q: float(Fv[q] / Fv['Om']) for q in ('r', 'al', 'p2', 'o2')}}
    return list(found.values())


six = []
re = np.concatenate([np.linspace(0.02, 0.39, 1500), np.linspace(0.39, S.RE6 * (1 - 1e-12), 2500)])
lt = np.linspace(math.log(1 + 1e-6), math.log(40.0), 2500)
RE, LT = np.meshgrid(re, lt, indexing='ij')
for branch in (1, -1):
    a1, a2 = S.ext6(RE, branch)
    for root in (1, -1):
        F, valid, stable = M6.freqs(a1, a2, 0.0, RE * np.exp(LT), root)
        for perm in itertools.permutations((2, 3, 5)):
            T = [S.LG[q] for q in perm]
            E = S.errs(F, ['al', 'p2', 'Om'], T)
            dl = np.where(np.isfinite(E[0]) & np.isfinite(E[1]), np.maximum(np.abs(E[0]), np.abs(E[1])), np.inf)
            idx = np.argwhere(dl < 0.03)
            if len(idx) > 400:
                idx = idx[np.argsort(dl[idx[:, 0], idx[:, 1]])[:400]]
            for z in refine6(['al', 'p2', 'Om'], T, [(re[j], lt[k]) for j, k in idx], branch, root):
                z['primes_on_half_plane_orbit'] = list(perm)
                six.append(z)
uniq = {}
for z in six:
    uniq[(tuple(z['primes_on_half_plane_orbit']), round(z['r_e'], 7), round(z['r_over_r_e'], 6))] = z
out['N6_every_order_fine_search'] = list(uniq.values())
for z in out['N6_every_order_fine_search']:
    print('N=6 fine search %s: a1=%.6f a2=%.6f a2/a1=%.5f r_e=%.6f r/r_e=%.5f stable=%s %s' % (
        z['primes_on_half_plane_orbit'], z['a1'], z['a2'], z['a2_over_a1'], z['r_e'], z['r_over_r_e'], z['stable_orbit'], z['direction']))
M8 = S.GModel(8)
g = S.grid8(M8, 120, 180, 200)
re8, lu8, lt8, G8 = g
eight = {}
for root in (1, -1):
    F, stable = G8[root]
    for pr in itertools.permutations((3, 5, 7)):
        perm = (2,) + pr
        T = [S.LG[q] for q in perm]
        E = S.errs(F, ['al', 'p2', 'p3', 'Om'], T)
        dl = np.where(np.isfinite(E[0]) & np.isfinite(E[1]) & np.isfinite(E[2]), np.maximum.reduce([np.abs(e) for e in E]), np.inf)
        idx = np.argwhere(dl < 0.03)
        if len(idx) > 300:
            idx = idx[np.argsort(dl[idx[:, 0], idx[:, 1], idx[:, 2]])[:300]]
        for (i, j, k) in idx:
            def fun(v):
                b1, b2, b3 = S.ext8(v[0], 2.0 * v[0] * v[0] * math.exp(v[1]))
                Fv, val, st = M8.freqs(b1, b2, b3, v[0] * math.exp(v[2]), root)
                return [float(e) for e in S.errs(Fv, ['al', 'p2', 'p3', 'Om'], T)]
            try:
                v, info, ier, msg = fsolve(fun, [re8[i], lu8[j], lt8[k]], full_output=True, xtol=1e-13)
            except Exception:
                continue
            r_ = fun(v)
            if ier != 1 or not np.all(np.isfinite(r_)) or max(abs(q) for q in r_) > 1e-10:
                continue
            if not (0.01 <= v[0] <= S.RE8 and 0 < v[1] <= 6.0 and 0 < v[2] <= math.log(40.0)):
                continue
            b1, b2, b3 = S.ext8(v[0], 2.0 * v[0] * v[0] * math.exp(v[1]))
            Fv, val, st = M8.freqs(b1, b2, b3, v[0] * math.exp(v[2]), root)
            eight[(perm, round(v[0], 6), round(v[2], 6))] = {
                'primes_on_half_plane2_plane3_orbit': list(perm), 'a1': float(b1), 'a2': float(b2), 'a3': float(b3), 'r_e': float(v[0]),
                'r_over_r_e': float(math.exp(v[2])), 'stable_orbit': bool(st), 'direction': 'pro' if float(Fv['Oms']) > 0 else 'retro',
                'over_Omega': {q: float(Fv[q] / Fv['Om']) for q in ('r', 'al', 'p2', 'o2', 'p3', 'o3')}}
out['N8_primary_orders_fine_search'] = list(eight.values())
for z in out['N8_primary_orders_fine_search']:
    print('N=8 fine search %s: a1=%.6f a2=%.6f a3=%.6f r_e=%.6f r/r_e=%.5f stable=%s %s' % (
        z['primes_on_half_plane2_plane3_orbit'], z['a1'], z['a2'], z['a3'], z['r_e'], z['r_over_r_e'], z['stable_orbit'], z['direction']))
json.dump(out, open(sys.argv[1], 'w'), indent=1)
