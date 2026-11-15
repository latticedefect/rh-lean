# mp_posthoc.py -- after the run of mp_orbital_235 (post hoc, not registered): diagnosis of the two failed controls.
#  (1) C1: the earlier run's second solution (a/M, r/M) = (1.12917, 0.88110) at d = 4: is it a solution, and why was it not listed?
#  (2) how many grid points the script's guard `d g_phiphi/dr > 0` excluded, per dimension and case, with and without a horizon
#      (counts only: no frequency is computed on the excluded points);
#  (3) C4: the marginal orbit on the axis at d = 6 by an independent route (dL^2/dr = d^2L^2/dr^2 = 0 for the circular
#      orbits of -F dt^2 + r^2 dpsi^2, F = 1 - 1/(r (r^2 + a^2))), and the closed form of its radius.
# Usage (repository root): sage -python compute/sage/mp_orbital_235/mp_posthoc.py OUTFILE
import sys, json, math
import numpy as np, mpmath as mp, sympy as sp
sys.path.insert(0, 'compute/sage/mp_orbital_235')
import mp_orbital_235 as m

out = {}
M = m.Model(4, 'A')
a, r = 1.12917 / 2, 0.88110 / 2
F, val, sq = M.freqs(a, r, 1)
Om, norm = M.orbit(a, r, 1)
f = M.fnp
out['C1_second_solution'] = {
    'a_over_M': 1.12917, 'r_over_M': 0.88110, 'script_valid_flag': bool(val), 'timelike_norm': norm,
    'dgphiphi_dr': float(f['A2'](r, a, 0.0)),
    'squared_ratios_from_metric': [float(sq['r']) / Om ** 2, float(sq['al']) / Om ** 2],
    'squared_ratios_kerr_closed_form': list(m.kerr_ratios2(1.12917, 0.88110)),
    'targets': [(m.L2 / m.L5) ** 2, (m.L3 / m.L5) ** 2]}
print('C1 second solution', json.dumps(out['C1_second_solution']))

guard = {}
for d in list(range(4, 12)) + [16, 24]:
    for case in (['A'] if d == 4 else (['A', 'B', 'E'] if d < 12 else ['E'])):
        Mo = m.Model(d, case)
        avals, amax = m.spin_grid(d, case, 400)
        R, hor = m.radius_grid(d, case, avals, 1200)
        Aa = np.repeat(avals[:, None], 1200, axis=1)
        hasH = np.array([h is not None for h in hor])[:, None]
        A2 = Mo.fnp['A2'](R, Aa, 0.0) + np.zeros_like(R)
        bad = ~(A2 > 0)
        rows = np.where((bad & hasH).any(axis=1))[0]
        guard['%d%s' % (d, case)] = {
            'points': int(R.size), 'excluded': int(bad.sum()), 'excluded_with_horizon': int((bad & hasH).sum()),
            'least_spin_excluded_with_horizon': (float(avals[rows[0]]) if len(rows) else None)}
        print('guard', d, case, guard['%d%s' % (d, case)])
out['guard_excluded_points'] = guard

rr, aa = sp.symbols('r a', positive=True)
Fm = 1 - 1 / (rr * (rr ** 2 + aa ** 2))
Lsq = rr ** 3 * sp.diff(Fm, rr) / (2 * Fm - rr * sp.diff(Fm, rr))
g1 = sp.lambdify((aa, rr), sp.diff(Lsq, rr), 'mpmath')
g2 = sp.lambdify((aa, rr), sp.diff(Lsq, rr, 2), 'mpmath')
mp.mp.dps = 40
sol = mp.findroot(lambda A, Rr: [g1(A, Rr), g2(A, Rr)], (mp.mpf('1.63'), mp.mpf('1.4')))
a_ig = (15 * mp.sqrt(2 * mp.sqrt(10) - 5) / 4) ** (mp.mpf(1) / 3)
out['C4_independent'] = {
    'a': mp.nstr(sol[0], 30), 'r': mp.nstr(sol[1], 30), 'a_igata_eq64': mp.nstr(a_ig, 30),
    'abs_diff_a': float(abs(sol[0] - a_ig)),
    'r_registered_reference': mp.nstr(((5 + mp.sqrt(10)) / 4) ** (mp.mpf(1) / 3), 30),
    'r_cubed': mp.nstr(sol[1] ** 3, 30), 'five_plus_two_root_ten_over_four': mp.nstr((5 + 2 * mp.sqrt(10)) / 4, 30),
    'abs_diff_r_from_cuberoot_of_(5+2sqrt10)/4': float(abs(sol[1] - ((5 + 2 * mp.sqrt(10)) / 4) ** (mp.mpf(1) / 3)))}
print('C4 independent', json.dumps(out['C4_independent']))
# (4) two observations on the equal-spin family, read off the run's output and checked here:
#     whether one of the pair omega_+, omega_- equals Omega at every valid point, by direction; and at d = 5 whether the
#     radial frequency vanishes at the extremal spin at every radius (the run counted 9712 of 20001 radii as "real").
eq = {}
for d in (5, 6, 7, 8, 9, 16):
    Mo = m.Model(d, 'E')
    ae, re_ = m.a_ext(d)
    A = np.repeat(np.geomspace(0.05 * ae, 2 * ae, 60)[:, None], 300, axis=1)
    Rr = np.repeat(np.geomspace(0.3, 50.0, 300)[None, :], 60, axis=0)
    worst = {}
    for sgn in (1, -1):
        F, val, sq = Mo.freqs(A, Rr, sgn)
        worst['pro' if sgn > 0 else 'retro'] = {
            'plus': float(np.nanmax(np.abs(F['+'] / F['Om'] - 1.0))), 'minus': float(np.nanmax(np.abs(F['-'] / F['Om'] - 1.0)))}
    eq[str(d)] = worst
out['equal_spin_max_abs_omega_pm_over_Omega_minus_1'] = eq
print('max |omega_pm / Omega - 1|, equal spins, by direction:', eq)
M5 = m.Model(5, 'E')
ae, re_ = m.a_ext(5)
rr5 = np.geomspace(re_ * 1.001, 100.0, 2001)
marg = {}
for label, fac in (('0.99', 0.99), ('1', 1.0), ('1.01', 1.01)):
    F, val, sq = M5.freqs(ae * fac, rr5, 1)
    q = (sq['r'] / F['Om'] ** 2)[val]
    marg[label] = [float(np.nanmin(q)), float(np.nanmax(q))]
out['d5_equal_spin_prograde_radial_sq_over_Omega_sq_min_max_by_a_over_aext'] = marg
print('d = 5 equal spins, prograde, omega_r^2 / Omega^2 (min, max over radius):', marg)
json.dump(out, open(sys.argv[1], 'w'), indent=1)
