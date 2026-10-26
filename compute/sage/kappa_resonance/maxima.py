"""not pre-registered: local MAXIMA of the near-zero eigenvalue (and of every positive eigenvalue) vs log p^k, true vs shuffled (zeta)."""
import json, sys, numpy as np
sys.argv = ['x', 'T']
for span in ('T', '0'):
    recs = {}
    for line in open('data/sweep_%s.jsonl' % span):
        r = json.loads(line); recs[r['L']] = r
    Ls = np.array(sorted(recs)); R = [recs[L] for L in Ls]
    PP = [n for n in range(2, 1097) if len([p for p in range(2, int(n ** 0.5) + 2) if n % p == 0 and all(p % q for q in range(2, int(p ** 0.5) + 1))] or [n]) == 1]
    import math
    def ispp(n):
        m = n; ps = set(); d = 2
        while d * d <= m:
            while m % d == 0: ps.add(d); m //= d
            d += 1
        if m > 1: ps.add(m)
        return len(ps) == 1
    PP = [n for n in range(2, 1097) if ispp(n)]
    lp = np.log(np.array(PP, float))
    def maxima(lab, allidx):
        ev = np.array([r['eig'][lab] for r in R]); out = []
        idxs = range(1, ev.shape[1]) if allidx else [1]
        for i in idxs:
            y = np.log(np.maximum(np.abs(ev[:, i]), 1e-300))
            pos = ev[:, i] > 1e-70
            for j in range(1, len(y) - 1):
                if pos[j - 1] and pos[j] and pos[j + 1] and y[j] > y[j - 1] and y[j] >= y[j + 1] and 1.0 <= Ls[j] <= 3.6:
                    out.append(Ls[j])
        d = np.array([np.min(np.abs(lp - x)) for x in out])
        return len(out), (float(np.median(d)) if len(out) else float('nan')), (float(np.mean(d < 0.02)) if len(out) else float('nan'))
    for allidx in (False, True):
        t = maxima('zeta', allidx)
        sh = [maxima('zeta_shuf%d' % s, allidx) for s in range(1, 11)]
        print('span %s %s maxima: true n=%d med d=%.4f within.02=%.2f | shuffled med d: %s' % (span, 'all positive eigs' if allidx else 'lambda_2', t[0], t[1], t[2], ' '.join('%.3f(n%d)' % (x[1], x[0]) for x in sh)))
