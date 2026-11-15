# ws_posthoc.py -- written after the run of exp ward_sections; arithmetic on data/results.json only (no new evaluation of
# zeta or of the products): the slope of log D^2 against log P for each strip, the same with the factor log^2 P removed,
# the gain in reach per decade of P, and the P at which the reach would pass the first zero's height 14.1347 if log D^2
# kept (a) the slope fitted between 10^2 and 10^6, (b) the slope between 10^5 and 10^6.
# Usage: sage -python compute/sage/ward_sections/ws_posthoc.py DATADIR   (writes DATADIR/posthoc.json)
import sys, os, json, math
import mpmath as mp

D = sys.argv[1]
R = json.load(open(os.path.join(D, 'results.json')))
K = R['K']; Ps = R['Ps']; G1 = 14.134725141734693


def g2(sg, t):
    return (K * abs(complex(mp.power(mp.pi, -mp.mpc(sg, t) / 2) * mp.gamma(mp.mpc(sg, t) / 2)))) ** 2


def mass(a, b, sg):
    return 1.0 / (2.0 * (sg - a)) + 1.0 / (2.0 * (b - sg))


out = {'lines': {}, 'strips': {}}
for sg in R['sigmas']:
    J = [R['J'][str(sg)][str(P)]['J_ward'] for P in Ps]
    lead = [j * math.log(P) ** 2 for j, P in zip(J, Ps)]
    out['lines'][str(sg)] = {
        'slope_logJ': (math.log(J[-1]) - math.log(J[0])) / (math.log(Ps[-1]) - math.log(Ps[0])),
        'slope_logJ_times_log2P': (math.log(lead[-1]) - math.log(lead[0])) / (math.log(Ps[-1]) - math.log(Ps[0])),
        'one_minus_two_sigma': 1.0 - 2.0 * sg}
for key, v in R['certificate'].items():
    a, b = [float(x) for x in key.split('-')]
    D2 = [v[str(P)]['D2_ward'] for P in Ps]
    reach = [v[str(P)]['reach'] for P in Ps]
    sg = v[str(Ps[-1])]['at_sigma']
    s_all = (math.log(D2[-1]) - math.log(D2[0])) / (math.log(Ps[-1]) - math.log(Ps[0]))
    s_last = (math.log(D2[-1]) - math.log(D2[-2])) / (math.log(Ps[-1]) - math.log(Ps[-2]))
    need = math.log(mass(a, b, sg) * D2[-1]) - math.log(g2(sg, G1))      # how far log(mass D^2) must still fall
    out['strips'][key] = {
        'sigma': sg, 'slope_logD2_all': s_all, 'slope_logD2_last_decade': s_last,
        'reach': reach, 'gain_per_decade': [reach[i + 1] - reach[i] for i in range(len(reach) - 1)],
        'log10_P_to_reach_first_zero_slope_all': (math.log(Ps[-1]) + need / (-s_all)) / math.log(10.0),
        'log10_P_to_reach_first_zero_slope_last': (math.log(Ps[-1]) + need / (-s_last)) / math.log(10.0)}
json.dump(out, open(os.path.join(D, 'posthoc.json'), 'w'), indent=1)
for sg, r in out['lines'].items():
    print('line %s: slope log J %.3f; with log^2 P removed %.3f; 1 - 2 sigma %.2f' % (sg, r['slope_logJ'], r['slope_logJ_times_log2P'], r['one_minus_two_sigma']))
for key, r in out['strips'].items():
    print('strip %s (sigma %.2f): slope log D^2 %.3f (last decade %.3f); gain per decade %s; log10 P to reach 14.13: %.1f / %.1f' % (
        key, r['sigma'], r['slope_logD2_all'], r['slope_logD2_last_decade'], ' '.join('%.2f' % x for x in r['gain_per_decade']),
        r['log10_P_to_reach_first_zero_slope_all'], r['log10_P_to_reach_first_zero_slope_last']))
