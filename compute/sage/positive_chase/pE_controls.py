# pE_controls.py -- (E1) Q_DH on the same spans (zero side: dh_control's 71 line zeros + both members of the two off-line pairs,
# height <= 130); (E2) the sensitivity of each span to an off-line displacement: Q_eta - Z_eta(<=H) + Z_eta(displaced by y),
# all L(eta) zeros below H = 40.3 moved to 1/2 + y (uniform), or only the k-th lowest (k = 1..5), y = +-; threshold y* = smallest
# |y| with kappa >= 1 (bisection on a grid). Spans: the fixed supports log46/{2,4,8} (cos, thesis), which are the 5003 own spans.
import json, math, numpy as np
from pcore import *
DH = json.load(open("/Users/tomblackburn/Developer/rh-lean/compute/receipts/2026-10-25_dh_control/zeros_DH.json"))
dhz = [(0.5, g, 1) for g in DH['line_zeros']] + [(b, g, 1) for (b, g, m) in DH['offline_right_halfplane']] + [(1 - b, g, 1) for (b, g, m) in DH['offline_right_halfplane']]
strip, Leta = strip_and_eta(5003)
H = max(z[1] for z in strip)
eta40 = [g for g in Leta if g <= H]
W = np.load("../exp_link5/weil_5003.npz")
out = {}
def kap(Q, A0, spn):
    ev = eig_span(Q, A0, spn); tol = 1e-10 * np.max(np.abs(ev)); return int(np.sum(ev < -tol)), float(ev[0])
for tag, a in (('L/2', math.log(46) / 2), ('L/4', math.log(46) / 4), ('L/8', math.log(46) / 8)):
    sp = Span(a); A0 = sp.A0; Qe = W[tag + '_Qeta']
    Zeta = zero_form(sp, [(0.5, g, 1) for g in eta40])
    Zdh = zero_form(sp, dhz); Zdh_line = zero_form(sp, [(0.5, g, 1) for g in DH['line_zeros']])
    for spn in ('cos', 'thesis'):
        r = {}
        r['QDH_kappa'], r['QDH_lmin'] = kap(Zdh, A0, spn)
        r['QDH_offline_part_lmin'] = float(eig_span(Zdh - Zdh_line - zero_form(sp, [(0.5, g, 1) for (b, g, m) in DH['offline_right_halfplane']] * 2), A0, spn)[0])
        r['Qeta_lmin'] = float(eig_span(Qe, A0, spn)[0])
        r['Qlim40_kappa'], r['Qlim40_lmin'] = kap(Qe - Zeta + zero_form(sp, strip), A0, spn)
        def thr(which, sgn):
            ys = [0.005, 0.01, 0.02, 0.05, 0.1, 0.15, 0.2, 0.25, 0.3, 0.4, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0]
            for y in ys:
                zs = [(0.5 + sgn * y if (which is None or i == which) else 0.5, g, 1) for i, g in enumerate(eta40)]
                k, lm = kap(Qe - Zeta + zero_form(sp, zs), A0, spn)
                if k >= 1: return y, lm
            return None, None
        r['ystar_uniform_plus'] = thr(None, 1)[0]; r['ystar_uniform_minus'] = thr(None, -1)[0]
        r['ystar_single'] = {str(k + 1): [thr(k, 1)[0], thr(k, -1)[0]] for k in range(5)}
        out['%s %s' % (tag, spn)] = r
        print("%s %-6s Q_DH kappa %d lmin %.3g | Q_eta lmin %.3g | Q_lim40 kappa %d lmin %.3g | y* uniform +%s/-%s | y* single zero k=1..5: %s"
              % (tag, spn, r['QDH_kappa'], r['QDH_lmin'], r['Qeta_lmin'], r['Qlim40_kappa'], r['Qlim40_lmin'], r['ystar_uniform_plus'], r['ystar_uniform_minus'], r['ystar_single']), flush=True)
lev = {'max |beta - 1/2| of the 5003 strip zeros': max(abs(z[0] - 0.5) for z in strip), 'H': H, 'n_eta_zeros_below_H': len(eta40), 'lowest eta zeros': eta40[:5]}
print(lev)
for p in (20021, 50021):
    st, _ = strip_and_eta(p); lev['max |beta-1/2| at %d' % p] = max(abs(z[0] - 0.5) for z in st)
print(lev)
json.dump(dict(res=out, level=lev), open("pE_controls.json", "w"), indent=1)
