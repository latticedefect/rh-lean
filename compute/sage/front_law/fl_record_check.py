# fl_record_check.py -- NEW AT PACKAGING (2026-10-26), not the agent's. |F - L(eta)| = |E(s)| / (6 |X^s Gamma(s)|), X = sqrt(p)/2pi, from the edge Mellin integral E (fl_common.EdgeMellin),
# at s = 0.55 and s = 0.557 + 0.011i, p = 5003, 20021, 50021, against the values in the record: LIVE_PROOF.md l.1266 ("measured: |F - L| = 6.8e-5, 1.3e-8, 1.8e-12 at s = 0.55",
# STRIP_RESULTS.md) and forward_zeros/RESULTS.md l.38 ("F_p - L(eta) at s = 0.557 + 0.011i: 6.73e-5, 1.24e-8, 1.76e-12"). Run from this folder: sage -python fl_record_check.py
# Reads the cached rows (fl_common.NP, read-only, new-physics) for the three levels.
# Part 2: the sealed RH.CMStrip.norm_F_sub_L_le at sigma = 1/2, t = 0 with the target-theta term set to 0 (its best case; fl_leanfront.py's bound: ||1/Gamma(s)|| * 480 X^3 e^{-N/(4X)} tailConst(1),
# X = sqrt(p)/2pi, N = p // 108, tailConst(1) = int_1^oo t e^{-t/4} dt) over p in [108, 10^6] (step 7): its minimum, and the p at which it first drops below 1e-6 and 1e-3 (bisection; the bound falls for p
# beyond about 5e4). fl_leanfront.py itself scans only the five levels and the decades 1e6 ... 1e9.
import sys, math, json
sys.dont_write_bytecode = True
import numpy as np
import fl_common as F
from scipy.special import loggamma
REC = {"0.55": [6.8e-5, 1.3e-8, 1.8e-12], "0.557+0.011i": [6.73e-5, 1.24e-8, 1.76e-12]}
out = {}
for name, s in (("0.55", 0.55 + 0j), ("0.557+0.011i", 0.557 + 0.011j)):
    row = []
    for p, rec in zip((5003, 20021, 50021), REC[name]):
        d = F.load(p); em = F.EdgeMellin(d, F.band_alpha(5.0), tmax=5.0)
        v = abs(em.E(s)[0] / (6 * np.exp(loggamma(s) + s * math.log(math.sqrt(p) / (2 * math.pi)))))
        row.append(dict(p=p, from_E=v, record=rec, ratio=v / rec))
        print("s = %-13s p = %6d: |F - L| from E %.4e ; record %.3g ; ratio %.4f" % (name, p, v, rec, v / rec))
    out[name] = row
import mpmath as mp
tail = float(mp.quad(lambda t: t * mp.exp(-t / 4), [1, mp.inf])); g0 = 1 / abs(float(mp.gamma(0.5)))
def bound0(p):
    Xs = math.sqrt(p) / (2 * math.pi); N = p // 108
    return g0 * 480 * Xs ** 3 * math.exp(-N / (4 * Xs)) * tail
mn = min((bound0(p), p) for p in range(108, 1000001, 7))
print("sealed bound at sigma = 1/2, t = 0, best case: minimum over p in [108, 1e6] is %.4g at p = %d" % mn)
cross = {}
for thr in (1e-3, 1e-6):
    lo, hi = 1e6, 1e8
    for _ in range(80):
        mid = math.sqrt(lo * hi); (lo, hi) = (lo, mid) if bound0(int(mid)) < thr else (mid, hi)
    cross["%g" % thr] = hi
    print("the bound at t = 0 first falls below %g at p = %.3g" % (thr, hi))
out["sealed_bound_t0"] = dict(min_over_108_to_1e6=mn[0], argmin=mn[1], p_below=cross)
json.dump(out, open("fl_record_check.json", "w"), indent=1)
