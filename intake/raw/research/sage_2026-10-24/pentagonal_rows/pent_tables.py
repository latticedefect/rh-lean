"""pent_tables.py -- markdown tables from pentagonal_weil.json (+ pent_lfun.json, pent_brandt_<p>.json).
Usage: python3 pent_tables.py > tables.md"""
import json, os, glob
HERE = os.path.dirname(os.path.abspath(__file__))
J = json.load(open(os.path.join(HERE, 'pentagonal_weil.json')))
LF = json.load(open(os.path.join(HERE, 'pent_lfun.json')))
LV = J['levels']
P = (5003, 20021, 50021)


def f(x, d=3):
    if x is None:
        return '-'
    if x == float('inf'):
        return 'inf'
    return ('%+.' + str(d) + 'e') % x


print('# Tables (pent_tables.py from pentagonal_weil.json, pent_lfun.json, pent_brandt_<p>.json)\n')
print('## Inputs\n')
print('Dokchitser functional-equation residuals (53-bit, `pent_lfun.sage`):\n')
print('| object | residual |')
print('|---|---|')
for k, v in LF['functional_equation_residual'].items():
    print('| %s | %.1e |' % (k, v))
print('\nZeros to T = %g (`pent_lfun.sage`, %d-bit Dokchitser, step %g, 45 bisections):\n' % (LF['TMAX'], LF['PREC'], LF['STEP']))
print('| factor | # zeros in (0, T] | first three | FE at high prec | max off-part ratio on line |')
print('|---|---|---|---|---|')
for k, zs in LF['zeros'].items():
    if k == 'TMAX':
        continue
    zi = LF['zero_info'].get(k, {})
    fe = [v for kk, v in zi.items() if kk.startswith('FE')]
    im = [v for kk, v in zi.items() if kk.startswith('max')]
    print('| %s | %d | %s | %s | %s |' % (k, len(zs), ', '.join('%.10f' % z for z in zs[:3]),
                                        '%.1e' % fe[0] if fe else 'mpmath', '%.1e' % im[0] if im else '-'))
print('\nExplicit formula, Gaussian h(t) = exp(-t^2/2s^2) (`pentagonal_weil.py`; comb to n = 20000):\n')
print('| object | s | zero side | pole + arch - comb | diff |')
print('|---|---|---|---|---|')
for nm, r in J['explicit_formula'].items():
    for s, v in r.items():
        print('| %s | %s | %.12f | %.12f | %+.1e |' % (nm, s[6:], v['zero side'], v['pole + arch - comb'], v['diff']))
print('\nmax |diff| = %.1e\n' % J['explicit_formula_max_abs_diff'])
print('Window form vs zero sum (N = 463, thesis span; zeros to T, central zero included):\n')
print('| object | max abs(W - zero sum)/max abs(W) | min eig zero sum | min eig W | max ghat(T) |')
print('|---|---|---|---|---|')
for nm, v in J['zero_side_gram_N463_thesis'].items():
    print('| %s | %.1e | %+.3e | %+.3e | %.1e |' % (nm, v['max|W - zero sum(<=T)|/max|W|'], v['min eig zero-sum Gram'],
                                             v['min eig W'], v['ghat max at T']))
print('\nGate (generalized arch vs joint_weil.py): ' + ', '.join('%s %.1e' % kv for kv in J['gate_arch'].items()))

print('\n## Brandt CM rows (`pent_brandt.sage p`)\n')
print('| p | D | (D/p) | cells | units | S(1) = C | row (genus) | S(n) = C a(n) exact for n < | p/abs(D) | cross pairings first nonzero |')
print('|---|---|---|---|---|---|---|---|---|---|')
for fn in sorted(glob.glob(os.path.join(HERE, 'pent_brandt_*.json')), key=lambda s: int(s.split('_')[-1][:-5])):
    B = json.load(open(fn))
    p = int(B['p'])
    for D in B['split']:
        print('| %d | %s | +1 | none (split) | | | | | | |' % (p, D))
    for D, rec in B['D'].items():
        for r in rec.get('rows', []):
            print('| %d | %s | -1 | %s | %s | %s | L(chi_%d)L(chi_%d) | %s | %.1f | %s |' % (
                p, D, rec['cells'], rec['units'], r['S(1) = C'], int(r['matched L(chi_d1)L(chi_d2)'][0]),
                int(r['matched L(chi_d1)L(chi_d2)'][1]), r['first n with S(n) != C a(n)'], p / abs(int(D)),
                r['first nonzero cross pairing (per other char)']))

for kind in ('thesis', 'cosine'):
    print('\n## Basis = %s\n' % kind)
    print('Per-row minima (generalized eigenvalues; NearB/NearA at tau0 = 6.2898):\n')
    rows = list(LV['%s_5003' % kind]['per_row'].keys())
    print('| row | pole | ' + ' | '.join('W min N=%d | NearB min N=%d | NearA min N=%d' % ((LV['%s_%d' % (kind, p)]['N'],) * 3) for p in P) + ' |')
    print('|---|---|' + '---|' * 9)
    for nm in rows:
        print('| %s | %s | ' % (nm, 'yes' if LV['%s_5003' % kind]['per_row'][nm]['pole'] else '') +
              ' | '.join('%s | %s | %s' % (f(LV['%s_%d' % (kind, p)]['per_row'][nm]['W min']),
                                           f(LV['%s_%d' % (kind, p)]['per_row'][nm]['NearB min']),
                                           f(LV['%s_%d' % (kind, p)]['per_row'][nm]['NearA min'])) for p in P) + ' |')
    cfgs = list(LV['%s_5003' % kind]['configs'].keys())
    print('\nJoint forms, split B at tau0 (collapsed). "PF" = sum of the pole-free rows\' near blocks; "Ptot" = (number of pole rows) x 2 M0 M0^T; "mult" = least c with (joint near - Ptot) + c Ptot PSD (inf: negative on M0-perp; actual c = 1):\n')
    print('| config | N | #rows (#pole) | W_joint min [#neg] | PF min [#neg] | Ptot on PF lowest dir | PF + Ptot min | added pole-free rows alone min [#neg] | joint near min [#neg] | joint near w/o poles min | pole-blind min (M0-perp) | mult |')
    print('|---|---|---|---|---|---|---|---|---|---|---|---|')
    for cn in cfgs:
        for p in P:
            r = LV['%s_%d' % (kind, p)]; c = r['configs'][cn]
            ap = c.get('B: added pole-free rows alone, near min [#neg]')
            print('| %s | %d | %d (%d) | %s [%d] | %s [%d] | %.3f | %s | %s | %s [%d] | %s | %s | %s |' % (
                cn, r['N'], c['n_rows'], c['n_pole_rows'], f(c['W_joint min']), c['W_joint sig (+,-)'][1],
                f(c['B: pole-free near block min']), c['B: pole-free near block #neg'],
                c['B: total pole on its lowest direction npole*2(M0.v)^2'], f(c['B: pole-free near + total pole, min']),
                '%s [%d]' % (f(ap[0]), ap[1]) if ap else '-', f(c['B: joint near min']), c['B: joint near #neg'],
                f(c['B: joint near without poles, min']), f(c['B: joint near pole-blind min (M0-perp)']),
                f(c['B: total-pole multiple needed for the joint near block (actual = 1)'], 4) if c['B: total-pole multiple needed for the joint near block (actual = 1)'] not in (None, float('inf')) else ('inf' if c['B: total-pole multiple needed for the joint near block (actual = 1)'] == float('inf') else '-')))
    print('\nSplit A at tau0 (hpay: near = pole + near kernel - whole comb):\n')
    print('| config | N | PF min [#neg] | PF + Ptot min | joint near min [#neg] | pole-blind min | mult |')
    print('|---|---|---|---|---|---|---|')
    for cn in cfgs:
        for p in P:
            r = LV['%s_%d' % (kind, p)]; c = r['configs'][cn]
            m = c['A: total-pole multiple needed for the joint near block (actual = 1)']
            print('| %s | %d | %s [%d] | %s | %s [%d] | %s | %s |' % (
                cn, r['N'], f(c['A: pole-free near block min']), c['A: pole-free near block #neg'],
                f(c['A: pole-free near + total pole, min']), f(c['A: joint near min']), c['A: joint near #neg'],
                f(c['A: joint near pole-blind min (M0-perp)']), 'inf' if m == float('inf') else ('%.4f' % m if m is not None else '-')))
    print('\nReference: the eta rows\' near deficit (split B) against the total pole of each configuration, and the multiplier profile:\n')
    print('| config | N | 2NearB_eta min | Ptot on its lowest dir | 2NearB_eta + Ptot min | Ptot multiple needed | Ptot sup on span | m_joint min (at tau) | L abs{m_joint<0}/2pi | m_PF min | L abs{m_PF<0}/2pi |')
    print('|---|---|---|---|---|---|---|---|---|---|---|')
    for cn in cfgs:
        for p in P:
            r = LV['%s_%d' % (kind, p)]; c = r['configs'][cn]
            m = c['ref B: total-pole multiple needed for 2NearB_eta']
            print('| %s | %d | %s | %.3f | %s | %s | %.2f | %.2f (%.2f) | %.2f | %.2f | %.2f |' % (
                cn, r['N'], f(c['ref B: 2NearB_eta min']), c['ref B: total pole on eta lowest direction'],
                f(c['ref B: 2NearB_eta + total pole, min']), 'inf' if m == float('inf') else '%.3f' % m,
                c['total pole sup over span = npole * 2 M0^T N^-1 M0'], c['multiplier joint: min, argmin'][0],
                c['multiplier joint: min, argmin'][1], c['multiplier joint: L|{m<0}|/(2pi) cells'],
                c['multiplier pole-free: min, L|{m<0}|/(2pi)'][0], c['multiplier pole-free: min, L|{m<0}|/(2pi)'][1]))

print('\n## What the added rows put on the base deficit directions (split B, tau0)\n')
print('v_base = lowest direction of the base joint NearB, v_eta = lowest direction of 2NearB_eta (unit L2 norm). Entries: sum over the')
print('added rows of v^T NearB_r v (pole terms included), and in brackets the pole part (number of added pole rows x 2(M0.v)^2).\n')
print('| basis | N | base joint NearB on v_base | one pole on v_base | 2NearB_eta on v_eta | one pole on v_eta | ' +
      ' | '.join('%s: on v_base [poles] | on v_eta [poles]' % cn for cn in list(LV['thesis_5003']['configs'])[1:5]) + ' |')
print('|---|---|---|---|---|---|' + '---|' * 8)
for kind in ('thesis', 'cosine'):
    for p in P:
        r = LV['%s_%d' % (kind, p)]; b = r['base deficit directions']
        cells = []
        for cn in list(r['configs'])[1:5]:
            c = r['configs'][cn]
            x = c['added rows NearB on base joint lowest dir (total, of which poles)']; y = c['added rows NearB on eta lowest dir (total, of which poles)']
            cells.append('%+.4f [%.4f] | %+.4f [%.4f]' % (x[0], x[1], y[0], y[1]))
        print('| %s | %d | %+.3e | %.4f | %+.4f | %.4f | %s |' % (kind, r['N'], b['base joint NearB lowest: value'], b['base joint NearB lowest: one pole 2(M0.v)^2'],
                                                         b['2NearB_eta lowest: value'], b['2NearB_eta lowest: one pole 2(M0.v)^2'], ' | '.join(cells)))
