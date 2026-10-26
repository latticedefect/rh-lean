"""where do the controls' kappa changes sit? shuffled combs: distance to own entries vs to log p^k (and uniform nulls), L <= 3.6 and all L;
arch alone: spacing."""
import json, numpy as np
out = {}
rng = np.random.default_rng(11)
for span in ('T', '0'):
    A = json.load(open('data/analysis_%s.json' % span))
    for base in ('zeta', 'eta'):
        rows = [c for s in range(1, 11) for c in A['crossings']['%s_shuf%d' % (base, s)]]
        for lim in (3.6, 7.0):
            r = [c for c in rows if c['L'] <= lim]
            dpp = np.array([c['d_primepow'] for c in r]); dow = np.array([c['d_own'] for c in r]); ob = np.array([c['off_below_own'] for c in r])
            key = '%s_%s_shuf_L<=%.1f' % (span, base, lim)
            out[key] = {'n': len(r), 'median_d_primepow': float(np.median(dpp)) if len(r) else None, 'median_d_own': float(np.median(dow)) if len(r) else None,
                        'median_offset_above_own_entry': float(np.nanmedian(ob)) if len(r) else None,
                        'frac_up': float(np.mean([c['to'] > c['from'] for c in r])) if len(r) else None}
            print(span, key, out[key])
        ar = [c['L'] for c in A['crossings']['arch_' + base]]
        out['%s_arch_%s' % (span, base)] = {'L': ar, 'spacing': list(np.diff(ar))}
        print(span, 'arch', base, ['%.4f' % x for x in ar], 'spacing', ['%.4f' % x for x in np.diff(ar)])
json.dump(out, open('data/crossing_stats.json', 'w'), indent=1)
