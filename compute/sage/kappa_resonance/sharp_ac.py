"""robustness of type B: only SHARP avoided crossings (log-gap minimum at least log 3 below both values 0.05 away), L in [1, 3.6]."""
import json, numpy as np
def ispp(n):
    m = n; ps = set(); d = 2
    while d * d <= m:
        while m % d == 0: ps.add(d); m //= d
        d += 1
    if m > 1: ps.add(m)
    return len(ps) == 1
lp = np.log(np.array([n for n in range(2, 1097) if ispp(n)], float))
res = {}
for span in ('T', '0'):
    recs = {}
    for line in open('data/sweep_%s.jsonl' % span):
        r = json.loads(line); recs[r['L']] = r
    Ls = np.array(sorted(recs)); R = [recs[L] for L in Ls]
    h = int(round(0.05 / (Ls[1] - Ls[0])))
    def sharp(lab, i0):
        ev = np.array([r['eig'][lab] for r in R]); out = []
        for i in range(i0, ev.shape[1] - 1):
            a, b = ev[:, i], ev[:, i + 1]
            ok = (a > 1e-70) & (b > 1e-70)
            g = np.where(ok, np.log(np.maximum(b, 1e-300)) - np.log(np.maximum(a, 1e-300)), np.nan)
            for j in range(h, len(g) - h):
                if not (ok[j - h:j + h + 1].all()): continue
                if g[j] < g[j - 1] and g[j] <= g[j + 1] and min(g[j - h], g[j + h]) - g[j] > np.log(3) and 1.0 <= Ls[j] <= 3.6:
                    out.append(Ls[j])
        d = np.array([np.min(np.abs(lp - x)) for x in out])
        return (len(out), float(np.median(d)) if len(out) else float('nan'), float(np.mean(d < 0.02)) if len(out) else float('nan'))
    for base in ('zeta', 'eta'):
        i0 = 1 if base == 'zeta' else 0
        t = sharp(base, i0); sh = [sharp('%s_shuf%d' % (base, s), i0) for s in range(1, 11)]
        rank = 1 + sum(1 for x in sh if x[0] and x[1] < t[1])
        res['%s_%s' % (span, base)] = {'true': t, 'shuffled': sh, 'rank': rank}
        print('span %s %-4s sharp avoided crossings: true n=%d med d=%.4f within.02=%.2f | shuffled: %s | rank %d of %d' % (
            span, base, t[0], t[1], t[2], ' '.join('%.3f(n%d)' % (x[1], x[0]) for x in sh), rank, 1 + sum(1 for x in sh if x[0])))
json.dump(res, open('data/sharp_ac.json', 'w'), indent=1)
