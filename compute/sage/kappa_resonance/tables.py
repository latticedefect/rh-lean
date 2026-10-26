"""tables.py -- markdown tables from analysis_*.json, targeted_crossings.json, kinks*.json -> tables.md"""
import json, math
out = []
P = out.append
for span in ('T', '0'):
    A = json.load(open('data/analysis_%s.json' % span))
    P('\n### Span %s: kappa along L in [%.3f, %.3f] (%d values, TOL %.0e)\n' % ({'T': 'S_T (cos^2 taper)', '0': 'S_0 (untapered)'}[span], A['L_range'][0], A['L_range'][1], A['n_L'], A['TOL']))
    P('| form | kappa min..max | first / last | # changes | first changes (L, from->to, d to nearest log p^k, d to own entry) |')
    P('|---|---|---|---|---|')
    for lab, k in A['kappa'].items():
        cr = A['crossings'][lab]
        s = '; '.join('%.4f %d->%d (%.3f, %s)' % (c['L'], c['from'], c['to'], c['d_primepow'], ('%.3f' % c['d_own']) if c['d_own'] == c['d_own'] else '-') for c in cr[:6])
        if len(cr) > 6: s += '; ...'
        P('| %s | %d..%d | %d / %d | %d | %s |' % (lab, k['min'], k['max'], k['at_L_first'], k['at_L_last'], len(cr), s))
    P('\nFeature statistics, L in [1.0, 3.6] (uniform-point null: median distance to nearest log p^k = %.4f, fraction within 0.02 = %.3f):\n' % (A['null']['median_d_primepow_uniform'], A['null']['frac_within_0.02_uniform']))
    for base in ('zeta', 'eta'):
        P('| %s, type | true: n, median d(log p^k), within 0.02, median offset above entry, median d(own entries) [uniform null for own] | shuffled (10 seeds): median d(log p^k) each | rank of true (1 = closest) | arch alone |' % base)
        P('|---|---|---|---|---|')
        for t in ('A', 'B', 'C'):
            st = A['stats'][base][t]
            sh = [A['stats']['%s_shuf%d' % (base, s)][t].get('median_d_primepow') for s in range(1, 11)]
            shv = [x for x in sh if x is not None]
            ar = A['stats']['arch_' + base][t]
            if st['n']:
                rank = 1 + sum(1 for x in shv if x < st['median_d_primepow'])
                P('| %s | n=%d, %.4f, %.2f, %.3f, own %.4f [%.4f] | %s | %d of %d | %s |' % (t, st['n'], st['median_d_primepow'], st['frac_within_0.02'], st['median_offset_below_primepow'],
                    st.get('median_d_own', float('nan')), st.get('median_d_own_uniform', float('nan')), ' '.join('%.3f' % x if x is not None else '-' for x in sh), rank, len(shv) + 1,
                    ('n=%d, %.4f' % (ar['n'], ar['median_d_primepow'])) if ar['n'] else 'n=0'))
            else:
                P('| %s | n=0 | %s | - | %s |' % (t, ' '.join('%.3f' % x if x is not None else '-' for x in sh), ('n=%d, %.4f' % (ar['n'], ar['median_d_primepow'])) if ar['n'] else 'n=0'))
        P('')
    if 'mirror' in A:
        m = A['mirror']
        P('Mirror mode / pole (zeta): cos_s in [%.6f, %.6f], cos_w in [%.4f, %.4f], Phi = -lam1/R_pole in [%.6f, %.6f], lam1 + R_pole in [%.3e, %.3e]; '
          'min eigenvalue of Q on M0-perp %.3e (at L = %.3f); min eigenvalue of W = Q + Pole %.3e (at L = %.3f).\n' % (
            m['cos_s']['min'], m['cos_s']['max'], m['cos_w']['min'], m['cos_w']['max'], m['Phi']['min'], m['Phi']['max'], m['lam1_plus_Rpole']['min'], m['lam1_plus_Rpole']['max'],
            A['perpM0_min_eig']['min'], A['perpM0_min_eig']['argmin_L'], A['W_min_eig']['min'], A['W_min_eig']['argmin_L']))
        P('| L | R_pole | lam1(Q_zeta) | Phi | cos_s | cos_w |')
        P('|---|---|---|---|---|---|')
        for L in ('0.50', '1.00', '2.00', '3.00', '4.00', '5.00', '6.00', '7.00'):
            if L in m['R_pole']['at']:
                P('| %s | %.6f | %.6f | %.8f | %.8f | %.6f |' % (L, m['R_pole']['at'][L], m['lam1']['at'][L], m['Phi']['at'][L], m['cos_s']['at'][L], m['cos_w']['at'][L]))
open('tables.md', 'w').write('\n'.join(out) + '\n')
print('\n'.join(out))
