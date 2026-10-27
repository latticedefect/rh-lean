# l5_strip.py -- refinement (iv), the limit-compatible form Q_eta + Z_strip(level) - Z_eta (same height cut) on the FIXED
# spans at 5003, 20021, 50021 (Q_eta is p-independent on a fixed span; taken from weil_5003.npz).
import json, math
import numpy as np
from l5core import *
W = np.load("weil_5003.npz")
Leta = json.load(open(INTAKE + "/joint_weil/lfun_zeros.json"))["zeros"]["L_eta"]
L5 = math.log(46); AS = {'L/2': L5 / 2, 'L/4': L5 / 4, 'L/8': L5 / 8}
res = {}
for p in (5003, 20021, 50021):
    Zs = json.load(open(INTAKE + "/forward_zeros/zeros_%d.json" % p))
    strip = [(z["re"], z["im"], z["mult"]) for z in Zs["eta"]["zeros"]]
    H = max(z[1] for z in strip)
    offl = sum(1 for z in strip if abs(z[0] - 0.5) > 1e-6)
    for tag, a in AS.items():
        sp = Span(a)
        D = zero_form(sp, strip) - zero_form(sp, [(0.5, g, 1) for g in Leta if g <= H])
        for spn, idx in SPANS.items():
            A0 = sub(sp.A0, idx); Qe = sub(W['%s_Qeta' % tag], idx)
            evd = gen_eig(sub(D, idx), A0); ev = gen_eig(Qe + sub(D, idx), A0); eve = gen_eig(Qe, A0)
            tol = 1e-12 * np.max(np.abs(ev))
            r = dict(nstrip=len(strip), offline=offl, H=H, strip_diff_norm=float(np.max(np.abs(evd))), strip_diff_lmin=float(evd[0]),
                     Qiv_inertia=inertia(ev, tol), Qiv_lmin=float(ev[0]), Qeta_lmin=float(eve[0]))
            res['%d %s %s' % (p, tag, spn)] = r
            print("p=%5d %s %-6s strip zeros %d (off-line %d, H %.1f): |Zst-Zeta| %.3g lmin %.3g | Q_iv inertia %s lmin %.3g (Q_eta lmin %.3g)"
                  % (p, tag, spn, len(strip), offl, H, r['strip_diff_norm'], r['strip_diff_lmin'], r['Qiv_inertia'], r['Qiv_lmin'], r['Qeta_lmin']), flush=True)
json.dump(res, open("strip_iv.json", "w"), indent=1)
