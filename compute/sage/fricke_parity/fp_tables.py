"""fp_tables.py -- markdown tables from fpa_<p>.json, fpl_<p>.json.  Usage: sage -python fp_tables.py 1013 5003 20021 > tables.md"""
import json, sys, os
ps = [int(x) for x in sys.argv[1:]]
A = {p: json.load(open('fpa_%d.json' % p)) for p in ps if os.path.exists('fpa_%d.json' % p)}
f3 = lambda x: '%.3f' % x
def g(x): return '%.2g' % x
print('## T0. Sector algebra (Part 0, (i)c)\n')
print('| p | N / N₀ | S(1), s₊(1), s₋(1) | max_{n<N₀}|s₊−s₋| | first n: s₊≠s₋ / D≠0 / S≠6a_η | max|S−(s₊+s₋)|, max|D−(s₊−s₋)| | max_{n<N₀}|c₊−c₋|, |c₊−Λ_η| | c₊(N₀), c₋(N₀), c_S(N₀), log N₀ | W P₀ = P₀ |')
print('|---|---|---|---|---|---|---|---|---|')
import math
for p, a in A.items():
    z = a['part0']; c = a['part_i_comb']
    s1 = z['S(1), D(1), s+(1), s-(1)']
    print('| %d | %d / %d | %.0f, %.3f, %.3f | %s | %s / %s / %s | %s, %s | %s, %s | %.4f, %.4f, %.4f, %.4f | %s |' % (
        p, a['N'], a['N0'], s1[0], s1[2], s1[3], g(z['max_{n<N0} |s+(n) - s-(n)|']), z['first n with s+ != s-'], z['first n with D != 0'],
        z['first n with S(n) != 6 a_eta(n)'], g(z['max_{n<=K4} |S - (s+ + s-)|, |D - (s+ - s-)|'][0]), g(z['max_{n<=K4} |S - (s+ + s-)|, |D - (s+ - s-)|'][1]),
        g(c['max_{n<N0} |c_+ - c_-|']), g(c['max_{n<N0} |c_+ - Lambda_eta|']), *c['c_+(N0), c_-(N0), Lambda_eta(N0), c_S(N0)'][:2],
        c['c_+(N0), c_-(N0), Lambda_eta(N0), c_S(N0)'][3], math.log(a['N0']), z['W P0 == P0']))
print('\n## T1. Zeros of the sector functions Λ± on Re s = 1 against the smooth counts\n')
print('| p | T | zeros Λ₊ (sign changes of Re Λ_S) | zeros Λ₋ (of Im Λ_S) | Δarg Λ_S(1+it)/π | N_sm(T; p) | N_sm(T; 108) |')
print('|---|---|---|---|---|---|---|')
for p in ps:
    fn = 'fpl_%d.json' % p
    if not os.path.exists(fn): print('| %d | not run |  |  |  |  |  |' % p); continue
    L = json.load(open(fn))
    for r in L['table']:
        print('| %d | %d | %d | %d | %.2f | %.2f | %.2f |' % (p, r['T'], r['zeros_Lambda_plus'], r['zeros_Lambda_minus'], r['darg_over_pi'], r['Nsm_p'], r['Nsm_108']))
print('\n## T2. Inertias (n₊, n₀, n₋)\n')
print('| p | object | inertia |'); print('|---|---|---|')
for p, a in A.items():
    for k, v in a['part_ii'].items():
        if 'min |ev|' in k: continue
        print('| %d | %s | %s |' % (p, k, v))
print('\n## T3. Window forms on the even (cos, 16) and odd (sin, 15) spans: inertia at 10× quadrature difference\n')
print('| N | span | Q_ζ | Q_Z₀ | Q_η | W_ζ (pole in) | W_Z₀ (pole in) | lowest Q_ζ | lowest Q_Z₀ | lowest Q_η | mirror cos Q_Z₀ / Q_ζ |')
print('|---|---|---|---|---|---|---|---|---|---|---|')
for p, a in A.items():
    if 'part_iv' not in a: continue
    for par in ('even', 'odd'):
        d = a['part_iv'][par]
        mc = d.get('mirror cos of lowest eigvec, Q_Z0 / Q_zeta')
        le = a['part_iii_rank'][par]['smallest eigenvalue']
        print('| %d | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s |' % (a['N'], par, d['zeta'], d['Z0'], d['eta'], d['W_zeta (pole in)'], d['W_Z0 (pole in)'],
              '%.3g' % float(d['lowest three Q_zeta'][0]), '%.3g' % float(d['lowest three Q_Z0'][0]), '%.3g' % float(le),
              ('%.4f / %.4f' % tuple(mc)) if mc else '–'))
print('\n## T4. FrickeParityGram rank test and the free-coefficient floor\n')
print('| N | span | rank of Q_η (resolved) | 7th, 9th largest eigenvalue | M_max ℓ=2, ℓ=3 | recipe possible for some coef map? | floor d(M) M = 2 / 4 / 5 / 6 / 8 |')
print('|---|---|---|---|---|---|---|')
for p, a in A.items():
    if 'part_iii_rank' not in a: continue
    for par in ('even', 'odd'):
        r = a['part_iii_rank'][par]; fl = r['free-coef floor d(M) = rank-M truncation']
        print('| %d | %s | %d | %.3f, %.3f | %d, %d | %s | %s |' % (a['N'], par, r['Q_eta inertia (+,0,-), resolved at 10x quadrature dev'][0],
              *r['7th / 9th largest eigenvalue'], *r['M_max(l=2), M_max(l=3)'], 'no' if r['rank > M_max for l = 2 and 3 (FrickeParityGram impossible for every coef map)'] else 'yes',
              ' / '.join(f3(fl[k]) for k in ('2', '4', '5', '6', '8'))))
print('\n## T5. Fixed-coefficient recipes: d = ‖Q̃_η − cX̃‖/‖Q̃_η‖ at the best real σ (dual frequency log(m/N₀)); in brackets the same with the dual switched off (= wrong frequency log m)\n')
for p, a in A.items():
    if 'recipes' not in a: continue
    rs = a['recipes']
    print('\n**p = %d (N = %d)**\n' % (p, a['N']))
    print('| row, sector | lit E even | lit E odd | lit Pen₂ even | lit Pen₂ odd | lin E even | lin E odd | lin Pen₂ even | lin Pen₂ odd | bil E even | bil E odd | R_ℓ ℓ=2 Pen₂ even / odd | R_ℓ ℓ=3 Pen₃ even / odd |')
    print('|---|---|---|---|---|---|---|---|---|---|---|---|---|')
    for row in ('eta', 'R'):
        for s in ('all', '+', '-'):
            cells = []
            for kind, met in (('lit', 'E'), ('lit', 'Pen2'), ('lin', 'E'), ('lin', 'Pen2'), ('bil', 'E')):
                for par in ('even', 'odd'):
                    r = [x for x in rs if x['row'] == row and x['sector'] == s and x['parity'] == par and x['recipe'] == kind and x['metric'] == met and x['freq'] == 'dualN0']
                    if not r or 'note' in r[0]: cells.append('–'); continue
                    r = r[0]
                    cells.append('%s (%s)' % (f3(r['d_best']), f3(r['d_dual_off'])))
            cells = cells[:2] + cells[2:4] + cells[4:6] + cells[6:8] + cells[8:10]
            for l in (2, 3):
                rl = {x['parity']: x for x in rs if x['recipe'] == 'R_l' and x['row'] == row and x['sector'] == s and x['freq'] == 'l=%d' % l}
                cells.append('%s / %s' % (f3(rl['even']['d_best']), f3(rl['odd']['d_best'])) if rl else '–')
            name = {'eta': 'η', 'R': 'random row R'}[row] + ', ' + {'all': 'unsplit', '+': 'W = +1', '-': 'W = −1'}[s]
            print('| %s | %s |' % (name, ' | '.join(cells)))
print('\n## T6. The trivial row (iv): e₀ = U^{1/2}P₀ is W-even (W-odd part exactly 0); lit recipe vs Q_Z₀\n')
print('| p | span | metric | d σ=+1 / −1 | d best (σ*) | dual off | inertia best | mirror cos best |')
print('|---|---|---|---|---|---|---|---|')
for p, a in A.items():
    if 'part_iv' not in a: continue
    for par in ('even', 'odd'):
        for met in ('E', 'Pen2'):
            e = a['part_iv'][par]['P0 lit %s vs Q_Z0' % met]
            print('| %d | %s | %s | %s / %s | %s (%.2g) | %s | %s | %s |' % (p, par, met, f3(e['d_sig_p1']), f3(e['d_sig_m1']), f3(e['d_best']), e['sigma_best'], f3(e['d_dual_off']), e['inertia_best'], f3(e['mirror cos best']) if 'mirror cos best' in e else '–'))
