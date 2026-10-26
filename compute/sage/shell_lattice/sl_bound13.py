# sl_bound13.py : how large a (1,3)/(3,1) term could be hidden in the measured edge, given the lattice prediction (no fit)
import sys, json, math
import numpy as np
sys.path.insert(0, "/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/exp_front_law")
import fl_common as fc
out = {}
for p in (5003, 10007, 20021):
    J = json.load(open("sl_%d.json" % p)); rows = J["coef_over_sqrt_p108"]
    X = 2 * math.pi * math.sqrt(p) / 108; sq = math.sqrt(p / 108)
    jj = np.array([r["j"] for r in rows], float); mm = np.array([r["m"] for r in rows], float); cc = np.array([r["re"] for r in rows]) * sq
    us = np.exp(np.linspace(math.log(1 / 3), math.log(3), 121))
    gm = fc.g_edge(fc.load(p), us).real
    gl = np.array([np.sum(cc * np.exp(-X * (jj * u + mm / u))) / u for u in us])
    res = np.abs(gm - gl)
    s13 = np.exp(-X * (us + 3 / us)) / us; s31 = np.exp(-X * (3 * us + 1 / us)) / us
    # a pair (c13, c31): bound each from the u where its shape dominates the other
    b13 = np.min(res[us > 1.5] / s13[us > 1.5]); b31 = np.min(res[us < 1 / 1.5] / s31[us < 1 / 1.5])
    b13 = float(np.max(res[us > 1.5] / (s13[us > 1.5] - 0 * s31[us > 1.5])))
    out[p] = dict(max_abs_residual=float(res.max()), c13_bound_over_sqrt=float(np.max(res[us > 1.2] / s13[us > 1.2]) / sq),
                  c31_bound_over_sqrt=float(np.max(res[us < 1 / 1.2] / s31[us < 1 / 1.2]) / sq), c14_over_sqrt=float(cc[(jj == 1) & (mm == 4)][0] / sq))
    print(p, out[p])
json.dump(out, open("bound13.json", "w"), indent=1)
