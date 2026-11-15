# kerr_orbital_235.py -- exp kerr_orbital_235 (registered 2026-11-15, compute/receipts/2026-11-15_kerr_orbital_235/
# proposal.md).  Are (log 2, log 3, log 5) proportional to the orbital frequencies (Omega_r, Omega_theta, Omega_phi) of an
# equatorial circular geodesic of a ladder Kerr black hole a/M = 2 sqrt(D-1)/D?  M = 1 throughout; x = r/M.
#   (Omega_theta/Omega_phi)^2 = 1 - 4 a x^-3/2 + 3 a^2 x^-2
#   (Omega_r/Omega_phi)^2     = 1 - 6/x + 8 a x^-3/2 - 3 a^2 x^-2          (a > 0 prograde, a < 0 retrograde)
# Usage (repository root):  sage -python compute/sage/kerr_orbital_235/kerr_orbital_235.py OUTDIR [smoke]
# `smoke` checks the control routines at a = 0.3, 0.7 and D = 3, 7 only (not registered values).
import os, sys, json, math, itertools
import numpy as np
from scipy.optimize import brentq, fsolve, minimize_scalar

LOGS = [math.log(2.0), math.log(3.0), math.log(5.0)]
NAMES = ['log2', 'log3', 'log5']
NAMED = [2.0, 4.0, 5.0, 8.0, 16.0, 24.0, 32.0, (5.0 + math.sqrt(5.0)) / 2.0]


def ratios2(a, x):
    rr = 1.0 - 6.0 / x + 8.0 * a * x ** -1.5 - 3.0 * a * a / x ** 2
    tt = 1.0 - 4.0 * a * x ** -1.5 + 3.0 * a * a / x ** 2
    return rr, tt


def spin(D):
    return 2.0 * math.sqrt(D - 1.0) / D


def isco_bpt(a):
    """Bardeen-Press-Teukolsky: a > 0 prograde, a < 0 retrograde."""
    s = abs(a)
    z1 = 1.0 + (1.0 - s * s) ** (1.0 / 3.0) * ((1.0 + s) ** (1.0 / 3.0) + (1.0 - s) ** (1.0 / 3.0))
    z2 = math.sqrt(3.0 * s * s + z1 * z1)
    sg = -1.0 if a >= 0 else 1.0
    return 3.0 + z2 + sg * math.sqrt((3.0 - z1) * (3.0 + z1 + 2.0 * z2))


def isco_root(a):
    xs = np.linspace(1.0001 if a > 0 else 5.0, 12.0, 400001)
    v = np.array([ratios2(a, x)[0] for x in xs[::400]])
    f = lambda x: ratios2(a, x)[0]
    grid = xs[::400]
    k = max(i for i in range(len(grid) - 1) if v[i] < 0 <= v[i + 1])      # the outermost sign change
    return brentq(f, grid[k], grid[k + 1], xtol=1e-14)


def photon_orbit(a):
    return 2.0 * (1.0 + math.cos(2.0 / 3.0 * math.acos(-a)))


def delta(a, x, tr, tt_target):
    rr, tt = ratios2(a, x)
    if rr < 0 or tt < 0:
        return float('inf')
    return max(abs(math.sqrt(rr) - tr) / tr, abs(math.sqrt(tt) - tt_target) / tt_target)


def best_radius(a, xmin, tr, tth):
    xs = xmin * np.exp(np.linspace(1e-9, math.log(60.0 / xmin), 20001))
    rr, tt = ratios2(a, xs)
    ok = (rr >= 0) & (tt >= 0)
    d = np.full(len(xs), np.inf)
    d[ok] = np.maximum(np.abs(np.sqrt(rr[ok]) - tr) / tr, np.abs(np.sqrt(tt[ok]) - tth) / tth)
    i = int(np.argmin(d))
    if not np.isfinite(d[i]):
        return float('inf'), None
    lo, hi = xs[max(i - 1, 0)], xs[min(i + 1, len(xs) - 1)]
    r = minimize_scalar(lambda x: delta(a, x, tr, tth), bounds=(lo, hi), method='bounded', options={'xatol': 1e-13})
    return (float(r.fun), float(r.x)) if r.fun < d[i] else (float(d[i]), float(xs[i]))


def main():
    outdir = sys.argv[1]
    smoke = len(sys.argv) > 2 and sys.argv[2] == 'smoke'
    os.makedirs(outdir, exist_ok=True)
    res = {'smoke': smoke}
    # controls
    aa = [0.3, 0.7] if smoke else [0.5, 0.9, 0.999, -0.5]
    c1 = max(abs(ratios2(0.0, x)[1] - 1.0) for x in (3.0, 6.0, 20.0)), abs(ratios2(0.0, 6.0)[0])
    c2 = max(abs(isco_root(a) - isco_bpt(a)) for a in aa)
    dd = [3.0, 7.0] if smoke else NAMED
    c3 = max(max(abs(math.sqrt(max(1.0 - spin(D) ** 2, 0.0)) - (D - 2.0) / D),
                 abs(1.0 + math.sqrt(max(1.0 - spin(D) ** 2, 0.0)) - 2.0 * (D - 1.0) / D)) for D in dd)
    res['C1'] = {'a0_theta': c1[0], 'a0_isco_at_6': c1[1], 'pass': bool(c1[0] < 1e-12 and c1[1] < 1e-12)}
    res['C2'] = {'isco_root_vs_closed_form': c2, 'pass': bool(c2 < 1e-9)}
    res['C3'] = {'rung_relations': c3, 'pass': bool(c3 < 1e-7)}
    print('C1 %.1e %.1e   C2 %.2e   C3 %.2e' % (c1[0], c1[1], c2, c3), flush=True)
    if smoke:
        json.dump(res, open(os.path.join(outdir, 'results.json'), 'w'), indent=1)
        return

    perms = list(itertools.permutations(range(3)))            # (i_r, i_theta, i_phi)
    Ds = [round(2.0 + 0.01 * i, 2) for i in range(3801)]
    table, best = [], None
    for p in perms:
        tr, tth = LOGS[p[0]] / LOGS[p[2]], LOGS[p[1]] / LOGS[p[2]]
        label = 'r=%s theta=%s phi=%s' % (NAMES[p[0]], NAMES[p[1]], NAMES[p[2]])
        for sg in (1.0, -1.0):
            bestD = (float('inf'), None, None)
            for D in Ds:
                a = sg * spin(D)
                d, x = best_radius(a, 2.0 * (D - 1.0) / D, tr, tth)
                if d < bestD[0]: bestD = (d, D, x)
            named = {}
            for D in NAMED:
                a = sg * spin(D)
                d, x = best_radius(a, 2.0 * (D - 1.0) / D, tr, tth)
                named['%.6g' % D] = {'delta': d, 'x': x}
            d, D, x = bestD
            a = sg * spin(D) if D else None
            row = {'assignment': label, 'spin_sign': 'prograde' if sg > 0 else 'retrograde', 'target_r': tr, 'target_theta': tth,
                   'best_delta': d, 'best_D': D, 'best_x': x, 'a': a,
                   'photon_orbit': photon_orbit(a) if a is not None else None,
                   'isco': isco_bpt(a) if a is not None and abs(a) < 1 else (1.0 if a is not None and a >= 1 else None),
                   'named_rungs': named}
            table.append(row)
            if best is None or d < best['best_delta']: best = row
            print('%-34s %-10s best delta %.4e at D = %s (a = %s), x = %s' % (
                label, row['spin_sign'], d, D, None if a is None else '%.5f' % a, None if x is None else '%.5f' % x), flush=True)
    res['ladder'] = table
    # unconstrained solutions in (a, x)
    sols = {}
    for p in perms:
        tr, tth = LOGS[p[0]] / LOGS[p[2]], LOGS[p[1]] / LOGS[p[2]]
        label = 'r=%s theta=%s phi=%s' % (NAMES[p[0]], NAMES[p[1]], NAMES[p[2]])
        found = []
        f = lambda v: [ratios2(v[0], v[1])[0] - tr * tr, ratios2(v[0], v[1])[1] - tth * tth]
        for a0 in np.linspace(-3, 3, 25):
            for x0 in (0.8, 1.2, 2.0, 3.0, 5.0, 8.0, 15.0, 30.0):
                v, info, ier, _ = fsolve(f, [a0, x0], full_output=True, xtol=1e-13)
                if ier == 1 and abs(v[0]) <= 3 and 0.2 < v[1] <= 60 and max(abs(t) for t in f(v)) < 1e-10:
                    if not any(abs(v[0] - s['a']) < 1e-6 and abs(v[1] - s['x']) < 1e-6 for s in found):
                        hor = 1.0 + math.sqrt(1.0 - v[0] ** 2) if abs(v[0]) <= 1 else None
                        found.append({'a': float(v[0]), 'x': float(v[1]), 'sub_extremal': bool(abs(v[0]) <= 1),
                                      'horizon': hor, 'outside_horizon': bool(hor is not None and v[1] > hor),
                                      'rung_D': (None if abs(v[0]) > 1 or v[0] == 0 else
                                                 float(2.0 * (1.0 + math.sqrt(1.0 - v[0] ** 2)) / v[0] ** 2))})
        sols[label] = sorted(found, key=lambda s: s['a'])
        print('exact solutions, %s: %s' % (label, '; '.join('a = %.5f, x = %.5f%s' % (
            s['a'], s['x'], '' if s['sub_extremal'] else ' (beyond extremal)') for s in sols[label]) or 'none'), flush=True)
    res['exact_solutions'] = sols
    res['best'] = best
    res['H1'] = bool(best['best_delta'] <= 1e-3)
    near = lambda D: min(abs(D - round(D)) / D, min(abs(D - N) / N for N in NAMED))
    res['H2'] = bool(res['H1'] and near(best['best_D']) <= 0.01)
    controls = res['C1']['pass'] and res['C2']['pass'] and res['C3']['pass']
    res['controls_pass'] = bool(controls)
    res['verdict'] = 'INCONCLUSIVE' if not controls else ('POS' if (res['H1'] and res['H2']) else ('MIXED' if res['H1'] else 'NEG'))
    print('best: %s %s delta %.4e at D = %s, x = %.5f   H1 %s  H2 %s  controls %s  VERDICT %s' % (
        best['assignment'], best['spin_sign'], best['best_delta'], best['best_D'], best['best_x'], res['H1'], res['H2'],
        controls, res['verdict']), flush=True)
    json.dump(res, open(os.path.join(outdir, 'results.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
