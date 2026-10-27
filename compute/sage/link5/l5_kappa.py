# l5_kappa.py -- per-eigenvalue inertia of Q_level at 5003: an eigenvalue counts as resolved when
# |lambda| > 10 * (max shift between the evaluations available: cs X=5, cs X=6, and at L/2 the receipt's binned (ii)).
import json, numpy as np
A = json.load(open("analysis_5003.json"))
out = {}
for k, r in A.items():
    e5 = np.array(r['Qlevel_cs']['ev']); e6 = np.array(r['Qlevel_cs_X6']['ev'])
    sh = np.abs(e5 - e6)
    if 'Qlevel_ii_receipt' in r: sh = np.maximum(sh, np.abs(e5 - np.array(r['Qlevel_ii_receipt']['ev'])))
    res = np.abs(e5) > 10 * sh + 1e-12
    npos = int(np.sum(res & (e5 > 0))); nneg = int(np.sum(res & (e5 < 0))); nun = int(np.sum(~res))
    out[k] = dict(inertia=(npos, nun, nneg), neg=[float(x) for x in e5[e5 < 0]], neg_err=[float(s) for s, x in zip(sh, e5) if x < 0],
                  lmin_pos=float(e5[e5 > 0][0]), lmin_pos_err=float(sh[e5 > 0][0]))
    print("%-11s kappa(Q_level) = %d  inertia (n+, unresolved, n-) = %s  negatives %s  (shifts %s)  smallest positive %.4g ± %.1g"
          % (k, nneg, out[k]['inertia'], ["%.6g" % x for x in out[k]['neg']], ["%.1g" % s for s in out[k]['neg_err']], out[k]['lmin_pos'], out[k]['lmin_pos_err']))
json.dump(out, open("kappa_5003.json", "w"), indent=1)
