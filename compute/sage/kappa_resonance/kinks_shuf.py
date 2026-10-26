"""kinks follow the comb, not the primes? For each shuffled zeta comb: median |jump of d log|lambda_i|/dL| (all i) at its own entry
points, at prime-power points that are NOT its entry points, and at random L; same for the true comb.  Usage: sage -python kinks_shuf.py SPAN"""
import sys, json, math, random
import numpy as np
SPAN = sys.argv[1]
recs = {}
for line in open('data/sweep_%s.jsonl' % SPAN):
    r = json.loads(line); recs[r['L']] = r
Ls = np.array(sorted(recs)); R = [recs[L] for L in Ls]
W = 0.03; LO, HI = 0.6, 3.0
NMAX = 1096
def isPP(n):
    f = [p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, int(p ** 0.5) + 1))]
    return len(f) == 1
PP = [n for n in range(2, 41) if isPP(n)]
def shuffle_perm(seed):
    rng = random.Random(seed); perm = {}; j = 1
    while 2 ** j <= NMAX:
        blk = list(range(2 ** j, min(2 ** (j + 1), NMAX + 1))); img = blk[:]; rng.shuffle(img)
        for a, b in zip(blk, img): perm[a] = b
        j += 1
    return perm
def jump(y, x0):
    l = (Ls >= x0 - W) & (Ls < x0 - 1e-9); r = (Ls > x0 + 1e-9) & (Ls <= x0 + W)
    if l.sum() < 3 or r.sum() < 3: return np.nan
    return np.polyfit(Ls[r], y[r], 1)[0] - np.polyfit(Ls[l], y[l], 1)[0]
rng = np.random.default_rng(5)
inr = lambda x: LO + W < x < HI - W
out = {}
for lab in ['zeta'] + ['zeta_shuf%d' % s for s in range(1, 11)]:
    own = PP if lab == 'zeta' else sorted(shuffle_perm(1000 + int(lab[9:]))[n] for n in PP if n <= 40)
    own = [n for n in own if n <= 40]
    po = [math.log(n) for n in own if inr(math.log(n))]
    pp_not = [math.log(n) for n in PP if n not in own and inr(math.log(n)) and min(abs(math.log(n) - math.log(m)) for m in own) > 2 * W]
    allpos = np.log(np.array(sorted(set(own) | set(PP)), dtype=float))
    rp = []
    while len(rp) < 300:
        x = rng.uniform(LO, HI)
        if np.min(np.abs(allpos - x)) > 2 * W: rp.append(x)
    ev = np.array([r['eig'][lab] for r in R])
    J = {'own': [], 'prime_not_own': [], 'random': []}
    for i in range(ev.shape[1]):
        y = np.log(np.maximum(np.abs(ev[:, i]), 1e-300))
        # skip indices that cross zero in the range (log|lam| singular)
        for key, pos in (('own', po), ('prime_not_own', pp_not), ('random', rp)):
            J[key] += [abs(jump(y, x)) for x in pos]
    med = {k: float(np.nanmedian(v)) if v else float('nan') for k, v in J.items()}
    out[lab] = {'n_own': len(po), 'n_prime_not_own': len(pp_not), 'median|jump|': med,
                'ratio_own/random': med['own'] / med['random'], 'ratio_primeNotOwn/random': (med['prime_not_own'] / med['random']) if pp_not else None}
    print('%-12s own entries %2d  prime-not-own %2d   median|jump| own %.3g  prime-not-own %s  random %.3g   ratios %.2f / %s' % (
        lab, len(po), len(pp_not), med['own'], ('%.3g' % med['prime_not_own']) if pp_not else '-', med['random'], med['own'] / med['random'],
        ('%.2f' % (med['prime_not_own'] / med['random'])) if pp_not else '-'))
json.dump(out, open('data/kinks_shuf_%s.json' % SPAN, 'w'), indent=1)
