"""DH (no Euler product): kink size at its comb entries split into prime-power n and composite n (L in (0.6, 3.0))."""
import json, math, sys
import numpy as np
sys.path.insert(0, '.')
import core, mpmath as mp
mp.mp.dps = 30
d = core.lam_DH(40)
def ispp(n):
    m = n; ps = set(); k = 2
    while k * k <= m:
        while m % k == 0: ps.add(k); m //= k
        k += 1
    if m > 1: ps.add(m)
    return len(ps) == 1
W = 0.03; LO, HI = 0.6, 3.0
out = {}
for span in ('T', '0'):
    recs = {}
    for line in open('data/sweep_%s.jsonl' % span):
        r = json.loads(line); recs[r['L']] = r
    Ls = np.array(sorted(recs)); ev = np.array([recs[L]['eig']['DH'] for L in Ls])
    ent = [n for n in sorted(d) if abs(d[n]) > 1e-20 and LO + W < math.log(n) < HI - W]
    def jump(y, x0):
        l = (Ls >= x0 - W) & (Ls < x0 - 1e-9); r = (Ls > x0 + 1e-9) & (Ls <= x0 + W)
        return np.polyfit(Ls[r], y[r], 1)[0] - np.polyfit(Ls[l], y[l], 1)[0]
    rng = np.random.default_rng(9); rp = []
    while len(rp) < 300:
        x = rng.uniform(LO, HI)
        if min(abs(x - math.log(n)) for n in ent) > 2 * W: rp.append(x)
    res = []
    for i in range(0, 4):
        y = np.log(np.abs(ev[:, i]))
        jp = [abs(jump(y, math.log(n))) for n in ent if ispp(n)]; jc = [abs(jump(y, math.log(n))) for n in ent if not ispp(n)]
        jr = [abs(jump(y, x)) for x in rp]
        res.append((i + 1, np.median(jp), np.median(jc), np.median(jr)))
        print('span %s DH lam%d: median |slope jump| at prime-power entries %.3g (n=%d), at composite entries %.3g (n=%d: %s), at random L %.3g' % (
            span, i + 1, np.median(jp), len(jp), np.median(jc), len(jc), [n for n in ent if not ispp(n)], np.median(jr)))
    out[span] = res
json.dump({k: [[float(x) for x in r] for r in v] for k, v in out.items()}, open('data/kinks_dh.json', 'w'), indent=1)
