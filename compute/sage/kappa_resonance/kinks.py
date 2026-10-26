"""kinks.py -- the resonance made literal: the jump of d log|lambda_i|/dL across L = log n (comb entry), for every eigenvalue
index i, at the comb's own entry points vs at random L (background).  One-sided linear fits on [x0-0.03, x0) and (x0, x0+0.03].
Usage: sage -python kinks.py SPAN"""
import sys, json, math
import numpy as np
SPAN = sys.argv[1]
recs = {}
for line in open('data/sweep_%s.jsonl' % SPAN):
    r = json.loads(line); recs[r['L']] = r
Ls = np.array(sorted(recs)); R = [recs[L] for L in Ls]
W = 0.03; LO, HI = 0.6, 3.0
def pp(nmax):
    out = []
    for n in range(2, nmax + 1):
        f = [p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, int(p ** 0.5) + 1))]
        if len(f) == 1: out.append(n)
    return out
PPs = pp(40)
def eta_sup():
    import core, mpmath as mp
    return sorted(core.lam_eta(40))
sys.path.insert(0, '.')
ETA = eta_sup()
def jump(y, x0):
    l = (Ls >= x0 - W) & (Ls < x0 - 1e-9); r = (Ls > x0 + 1e-9) & (Ls <= x0 + W)
    if l.sum() < 3 or r.sum() < 3: return np.nan
    sl = np.polyfit(Ls[l], y[l], 1)[0]; sr = np.polyfit(Ls[r], y[r], 1)[0]
    return sr - sl
rng = np.random.default_rng(3)
def randpos(own, k=300):
    out = []
    while len(out) < k:
        x = rng.uniform(LO, HI)
        if np.min(np.abs(np.log(own) - x)) > 2 * W: out.append(x)
    return out
res = {}
for lab, own, i0 in (('zeta', PPs, 1), ('eta', ETA, 0), ('DH', None, 0)):
    ev = np.array([r['eig'][lab] for r in R])
    M = ev.shape[1]
    pos = [math.log(n) for n in (own if own else range(2, 21)) if LO + W < math.log(n) < HI - W]
    if lab == 'DH':
        import core, mpmath as mp
        d = core.lam_DH(40); pos = [math.log(n) for n in sorted(d) if abs(d[n]) > 1e-20 and LO + W < math.log(n) < HI - W]
        ownl = [n for n in sorted(d) if abs(d[n]) > 1e-20]
    else:
        ownl = own
    rp = randpos(ownl)
    rows = []
    for i in range(i0, M):
        y = np.log(np.maximum(np.abs(ev[:, i]), 1e-300))
        jo = np.array([jump(y, x) for x in pos]); jr = np.array([jump(y, x) for x in rp])
        rows.append({'i': i, 'median|jump| at entries': float(np.nanmedian(np.abs(jo))), 'median|jump| at random L': float(np.nanmedian(np.abs(jr))),
                     'ratio': float(np.nanmedian(np.abs(jo)) / np.nanmedian(np.abs(jr))), 'frac entries with jump<0': float(np.nanmean(jo < 0))})
    res[lab] = {'n_entries': len(pos), 'rows': rows}
    print('== span %s %s: %d comb entries in (%.2f, %.2f)' % (SPAN, lab, len(pos), LO, HI))
    for r in rows:
        print('   i=%2d  median|d slope of log|lam|| at entries %.3e  at random L %.3e  ratio %6.2f  frac(concave) %.2f' % (
            r['i'] + 1, r['median|jump| at entries'], r['median|jump| at random L'], r['ratio'], r['frac entries with jump<0']))
json.dump(res, open('data/kinks_%s.json' % SPAN, 'w'), indent=1)
