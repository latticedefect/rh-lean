# mp_posthoc_v2.py -- after the run of mp_orbital_235_v2 (post hoc, not registered): the chance rate of the near-misses at
# the extremal cells.  The proposal computes it only for a hit below 1e-3; none occurred.  Here, for d = 4, 6, 16: the share
# of 1000 random targets (two ratios uniform within +-50% of log 3/log 2, log 5/log 2, seed 20261115) whose least mismatch
# over the radius and over every choice of three frequencies is at most the observed one, (i) over all orbits with the three
# frequencies real, (ii) over radially stable orbits only.
# Usage (repository root): sage -python compute/sage/mp_orbital_235/mp_posthoc_v2.py OUTFILE
import sys, json, math
import numpy as np
sys.path.insert(0, 'compute/sage/mp_orbital_235')
import mp_orbital_235_v2 as m
from mp_orbital_235 import a_ext, triples, delta, L2, L3, L5, SEED

out = {}
for d, thr in ((4, 0.045417131273792544), (6, None), (16, None)):
    case = 'A' if d == 4 else 'E'
    M = m.Model2(d, case)
    ae, re_ = a_ext(d)
    rr = np.geomspace(re_ * (1 + 1e-6), 100.0, 20001)
    cache, cache_st = {}, {}
    for root in M.roots:
        F, valid, sq = M.freqs(ae, rr, root)
        st = valid.copy()
        for k in sq:
            st &= (sq[k] > 0) if k != 'xy' else (sq[k] >= 0)
        cache[root] = {k: v for k, v in F.items() if not k.startswith('_')}
        cache_st[root] = {k: np.where(st, v, np.nan) for k, v in cache[root].items()}
    trs = triples(M.names)

    def least(c, t):
        best = np.inf
        for root, F in c.items():
            for tr in trs:
                dl = delta(F, tr, t)
                if np.isfinite(dl).any():
                    best = min(best, float(np.nanmin(dl)))
        return best
    obs_all, obs_st = least(cache, (L2, L3, L5)), least(cache_st, (L2, L3, L5))
    rng = np.random.default_rng(SEED)
    hits_all = hits_st = 0
    for _ in range(1000):
        t = (1.0, (L3 / L2) * (1 + rng.uniform(-0.5, 0.5)), (L5 / L2) * (1 + rng.uniform(-0.5, 0.5)))
        hits_all += (least(cache, t) <= obs_all)
        hits_st += (least(cache_st, t) <= obs_st)
    out[str(d)] = {'observed_least_all_orbits_grid': obs_all, 'observed_least_stable_orbits_grid': obs_st,
                   'chance_rate_all_orbits': hits_all / 1000.0, 'chance_rate_stable_orbits': hits_st / 1000.0,
                   'choices': len(trs) * len(M.roots)}
    print(d, json.dumps(out[str(d)]), flush=True)
json.dump(out, open(sys.argv[1], 'w'), indent=1)
