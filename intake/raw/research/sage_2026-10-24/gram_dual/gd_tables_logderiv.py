"""gd_tables_logderiv.py -- the section F table from gram_dual_logderiv.json. Usage: python3 gd_tables_logderiv.py > tables_logderiv.md"""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__))
R = json.load(open(os.path.join(HERE, 'gram_dual_logderiv.json')))
CASES = ['thesis_5003', 'thesis_20021', 'cosine_5003', 'cosine_20021']
ins = lambda x: '(%d,%d,%d)' % tuple(x)


def table(P, t0, others, duals, metrics=('E', 'Pen2', 'Pen3')):
    hdr = ['span, p', 'metric, dual', 'm₀', '‖dual‖/‖dir‖', 'inertia σ=+1 / −1', 'd %s σ=+1 / −1' % t0, 'd %s best (σ*)' % t0,
           'd %s free' % t0, 'd %s direct only' % t0] + ['d %s best' % o for o in others] + \
          ['mirror cos σ=+1 / −1', 'best-fit c·X: inertia, mirror cos']
    print('| ' + ' | '.join(hdr) + ' |'); print('|' + '---|' * len(hdr))
    for c in CASES:
        rows = R[c]['rows']
        for met in metrics:
            for dn in duals:
                k = '%s %s dual=%s' % (P, met, dn)
                if k not in rows: continue
                v = rows[k]; s1, s2, b = v['sigma=+1'], v['sigma=-1'], v['best ' + t0]
                tag = dn
                if dn.startswith('all orders'):
                    rd = v.get('rel diff all-orders h=2e-3 vs 1e-3')
                    tag += ' [h-check rel diff %s]' % ('overflow' if rd is None or rd != rd else '%.3g' % rd)
                if v.get('cut by cache'): tag += ' (dual cut at m = %d of %d)' % (v['dual m available'], v['dual m needed (lambda < L)'][1])
                line = ['%s %d' % (c.split('_')[0], R[c]['p']), '%s, %s' % (met, tag), str(v['m0']), '%.3g' % v['|dual|/|dir|'],
                        '%s / %s' % (ins(s1['inertia']), ins(s2['inertia'])), '%.3f / %.3f' % (s1['d ' + t0], s2['d ' + t0]),
                        '%.3f (%.3g)' % (b['d'], b['sigma']), '%.3f' % b['d free'], '%.3f' % v['direct only: d ' + t0]]
                line += ['%.3f' % v['best ' + o]['d'] for o in others]
                line += ['%.3f / %.3f' % (s1['mirror cos lowest'], s2['mirror cos lowest']),
                         '%s, %.3f' % (ins(b['inertia c X']), b['mirror cos lowest of c X'])]
                print('| ' + ' | '.join(line) + ' |')


if __name__ == '__main__':
    print('## P_η, targets Q_η, Arch₁₀₈, −Comb_η\n')
    table('Peta', 'Q_eta', ['Arch108', '-Comb_eta'], ['k1', 'k<=2 binned', 'all orders binned h=0.001'])
    print('\n## P₀~ (W P₀ = P₀: dual series = direct series, exact), targets Q_Z₀, −Comb_Z₀, −Pole\n')
    table('P0', 'Q_Z0', ['-Comb_Z0', '-Pole'], ['exact'])
    print('\n## photon (W1 = 1, exact; Pen_q = const·Eichler, so the three metrics give the same rows: E shown), targets Q_Z₀, −Comb_Z₀, −Pole\n')
    table('photon', 'Q_Z0', ['-Comb_Z0', '-Pole'], ['exact'], metrics=('E',))
    print('\nruntime of gram_dual_logderiv.py: %.1f s' % R['runtime_s'])
