import json, numpy as np, math
def ispp(n):
    m = n; ps = set(); d = 2
    while d * d <= m:
        while m % d == 0: ps.add(d); m //= d
        d += 1
    if m > 1: ps.add(m)
    return len(ps) == 1
PP = [n for n in range(2, 1097) if ispp(n)]; lp = np.log(np.array(PP, float))
for span in ('T', '0'):
    recs = {}
    for line in open('data/sweep_%s.jsonl' % span):
        r = json.loads(line); recs[r['L']] = r
    Ls = np.array(sorted(recs)); R = [recs[L] for L in Ls]
    ev = np.array([r['eig']['zeta'] for r in R]); h = 10
    rows = []
    for i in range(1, 15):
        a, b = ev[:, i], ev[:, i + 1]
        g = np.log(b) - np.log(a)
        for j in range(h, len(g) - h):
            if g[j] < g[j - 1] and g[j] <= g[j + 1] and min(g[j - h], g[j + h]) - g[j] > math.log(3) and 1.0 <= Ls[j] <= 3.6:
                k = int(np.argmin(np.abs(lp - Ls[j])))
                rows.append((Ls[j], i + 1, i + 2, math.exp(g[j]), min(g[j - h], g[j + h]) - g[j], PP[k], Ls[j] - lp[k]))
    print('span', span)
    for r in sorted(rows):
        print('  L=%.3f  lam%d/lam%d gap ratio %.3g (depth %.2f)  nearest p^k = %d, L - log p^k = %+.3f' % r)
