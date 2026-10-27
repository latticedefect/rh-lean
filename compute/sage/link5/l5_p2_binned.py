# l5_p2_binned.py -- P2: the binned (ii) Q_level at 20021 / 50021 on the fixed short spans; convergence across binnings.
import json, math, sys, glob, numpy as np
from l5core import gen_eig, SPANS, sub
res = {}
for fn in sorted(glob.glob("forms_2*_frac*.json") + glob.glob("forms_5*_frac*.json")):
    F = json.load(open(fn)); p = F['p']; N0 = F['N0']; ml = F['mlevels']
    if p == 5003: continue
    def fm(key):
        M = np.full((22, 22), np.nan)
        for kl, e in F['mats'].items():
            k, l = map(int, kl.split(',')); M[k, l] = M[l, k] = float(e[key])
        return M
    A0f = fm('A0'); base = fm('arch108') + math.log(p / 108) * A0f + fm('Gamma') - fm('comb_eta1') - math.log(N0) * A0f
    Qeta = fm('arch108') - 2 * fm('comb_eta1')
    for spn, idx in SPANS.items():
        A0 = sub(A0f, idx)
        evs = [gen_eig(sub(base - fm('combD_%d' % m), idx), A0) for m in ml]
        ee = gen_eig(sub(Qeta, idx), A0)
        key = "%d L=%.4f %s" % (p, float(F['L']), spn)
        res[key] = dict(binnings=ml, ev=[e.tolist() for e in evs], Qeta_lmin=float(ee[0]))
        print("%s: Q_eta lmin %.4g | Q_level by binning 2^%s: lmin %s ; n- %s ; |lambda|max %s"
              % (key, ee[0], ml, ["%.3g" % e[0] for e in evs], [int(np.sum(e < 0)) for e in evs], ["%.3g" % np.max(np.abs(e)) for e in evs]))
json.dump(res, open("p2_binned.json", "w"), indent=1)
