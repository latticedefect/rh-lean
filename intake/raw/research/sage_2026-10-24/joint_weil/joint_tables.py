"""joint_tables.py -- markdown tables for RESULTS.md from joint_weil.json.  Usage: python3 joint_tables.py > tables.md"""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__))
J = json.load(open(os.path.join(HERE, 'joint_weil.json')))
LV = J['levels']
P = (5003, 20021, 50021)


def mn(r, k):
    return r['eig'][k][0]


def neg(r, k):
    return r['sig'][k][1]


def f(x):
    return '%+.3e' % x if x not in (float('inf'),) else 'inf'


for kind in ('thesis', 'cosine'):
    print('\n### basis = %s\n' % kind)
    print('Full forms (min generalized eigenvalue; all six/sixteen eigenvalues positive unless a count is shown)\n')
    print('| p | N | L | M | cond(N_gram) | W_eta min | W_0 min | W_joint min | W_c (cell trace) min | 3W_c - W_joint: (#+,#-) | pole 2 M0^T N^-1 M0 |')
    print('|---|---|---|---|---|---|---|---|---|---|---|')
    for p in P:
        r = LV['%s_%d' % (kind, p)]
        print('| %d | %d | %.4f | %d | %.1e | %s | %s | %s | %s | (%d, %d) | %.4f |' % (
            p, r['N'], r['L'], r['M'], r['cond_Nm'], f(mn(r, 'W_eta')), f(mn(r, 'W_0')), f(mn(r, 'W_joint')),
            f(mn(r, 'W_c')), r['sig']['3W_c - joint'][0], r['sig']['3W_c - joint'][1], r['pole_rayleigh_max']))
    for tag, lab in (('tau0', 'tau0 = 6.28984 (thesis)'), ('tau0_108', 'tau0_108 = 0.67804 (root of k_108)')):
        print('\nNear/far split at %s. Entries: min eigenvalue [# negative eigenvalues].\n' % lab)
        print('| p | N | NearB_eta | Pole_0 + 2NearB_eta | Joint NearB | Joint NearB w/o pole | pole-blind Joint NearB | NearA_eta | Pole_0 + 2NearA_eta | Joint NearA | pole-blind Joint NearA | Kfar = FarA | FarB_eta | Joint FarB |')
        print('|---|---|---|---|---|---|---|---|---|---|---|---|---|---|')
        for p in P:
            r = LV['%s_%d' % (kind, p)]
            c = lambda k: '%s [%d]' % (f(mn(r, tag + ': ' + k)), neg(r, tag + ': ' + k))
            print('| %d | %d | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s |' % (
                p, r['N'], c('NearB_eta'), c('Pole_0 + 2 NearB_eta'), c('Joint NearB'), c('Joint NearB without pole'),
                f(r[tag + ': pole-blind min of Joint NearB (compressed to M0-perp)']),
                c('NearA_eta'), c('Pole_0 + 2 NearA_eta'), c('Joint NearA = NearA_0 + 2 NearA_eta'),
                f(r[tag + ': pole-blind min of Joint NearA (compressed to M0-perp)']),
                c('Kfar (=FarA)'), c('FarB_eta'), c('Joint FarB')))
        print('\nPole multiple c* needed so that (Joint Near without pole) + c* Pole_0 is PSD at %s (actual pole: c = 1; inf = negative on M0-perp):\n' % lab)
        print('| p | N | c* NearB_0 alone | c* Joint NearB | c* NearA_0 alone | c* Joint NearA |')
        print('|---|---|---|---|---|---|')
        for p in P:
            r = LV['%s_%d' % (kind, p)]
            print('| %d | %d | %s | %s | %s | %s |' % (p, r['N'], f(r[tag + ': pole multiple needed for NearB_0 alone']), f(r[tag + ': pole multiple needed for Joint NearB']), f(r[tag + ': pole multiple needed for NearA_0 alone']), f(r[tag + ': pole multiple needed for Joint NearA'])))
        print('\nPole against the eta deficit at %s: pole Rayleigh quotient on the lowest eigenvector of Near_eta; pole multiple c* making c*Pole_0 + 2 Near_eta PSD (inf = impossible: 2 Near_eta is negative on M0-perp).\n' % lab)
        print('| p | B: lowest eig NearB_eta | B: 2(M0.v)^2 | B: c* | B: pole-blind min 2NearB_eta | A: lowest eig NearA_eta | A: 2(M0.v)^2 | A: c* | A: pole-blind min 2NearA_eta |')
        print('|---|---|---|---|---|---|---|---|---|')
        for p in P:
            r = LV['%s_%d' % (kind, p)]
            g = lambda s, k: r['%s: Near%s%s' % (tag, s, k)]
            print('| %d | %s | %.4f | %s | %s | %s | %.4f | %s | %s |' % (
                p, f(g('B', '_eta lowest eigenvalue')), g('B', '_eta lowest: pole Rayleigh 2(M0.v)^2'),
                f(g('B', ': pole multiple needed to pay 2 Near_eta')), f(g('B', ': pole-blind min of 2 Near_eta (compressed to M0-perp)')),
                f(g('A', '_eta lowest eigenvalue')), g('A', '_eta lowest: pole Rayleigh 2(M0.v)^2'),
                f(g('A', ': pole multiple needed to pay 2 Near_eta')), f(g('A', ': pole-blind min of 2 Near_eta (compressed to M0-perp)'))))

print('\n### Collapsed multipliers m_r(tau) = k_108(tau) - 2 D_r(tau) on [0, tau0] (basis-free)\n')
print('| p | N | min m_eta (at tau) | abs{m_eta<0} | min m_0 (at tau) | abs{m_0<0} | min m_joint (at tau) | abs{m_joint<0} | L abs{m_joint<0}/(2 pi) |')
print('|---|---|---|---|---|---|---|---|---|')
for p in P:
    r = LV['thesis_%d' % p]
    g = lambda k, q: r['multiplier %s: %s' % (k, q)]
    print('| %d | %d | %.3f (%.3f) | %.3f | %.3f (%.3f) | %.3f | %.3f (%.3f) | %.3f | %.3f |' % (
        p, r['N'], g('eta', 'min on [0,tau0]'), g('eta', 'argmin'), g('eta', '|{m<0}| in [0,tau0]'),
        g('0', 'min on [0,tau0]'), g('0', 'argmin'), g('0', '|{m<0}| in [0,tau0]'),
        g('joint', 'min on [0,tau0]'), g('joint', 'argmin'), g('joint', '|{m<0}| in [0,tau0]'),
        g('joint', 'L|{m<0}|/(2pi) (even cells)')))
