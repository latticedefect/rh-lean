# pD3.py -- POST-HOC (after pC/pD): at the large supports where Q^(3.5) failed, is the negative square carried by zeros with
# -1.5 < Re s < -0.5 (then Q^(2.5) is PD) or by zeros right of Re s = -0.5 (strip side)? Extended rows (5003: 410000, 20021: 150000).
import sys, json, math, numpy as np
sys.stdout.reconfigure(line_buffering=True)
from pcore import *
from pG_sweep_lib import rows
out = {}
for p, frs in ((5003, (1.3, 1.5, 2.0)), (20021, (1.5, 1.7, 2.0)), (50021, (2.0,))):
    S, D = rows(p); strip, Leta = strip_and_eta(p); H = max(z[1] for z in strip)
    for fr in frs:
        a = math.log(46) / 2 * fr; lf = LevelForms(p, a, S, D)
        Qlim = lf.Qeta + zero_form(lf.sp, strip) - zero_form(lf.sp, [(0.5, g, 1) for g in Leta if g <= H])
        for X in (2.5, 3.0, 3.5):
            QX, info = lf.QX(X)
            for spn in ('cos', 'thesis'):
                ev = eig_span(QX, lf.A0, spn); tol = max(10 * info['floor'], 1e-13 * np.max(np.abs(ev)))
                el = eig_span(Qlim, lf.A0, spn)
                r = dict(kappa=int(np.sum(ev < -tol)), neg=[float(x) for x in ev if x < -tol][:4], lmin=float(ev[0]), Qlim40_lmin=float(el[0]), Qeta_lmin=float(eig_span(lf.Qeta, lf.A0, spn)[0]), floor=info['floor'])
                out['%d|%g|%g|%s' % (p, fr, X, spn)] = r
                print("p=%d a=%.3f (frac %g) X=%.1f %-6s | Q^(X) kappa %d neg %s | Q_lim40 lmin %.4g | Q_eta lmin %.3g | floor %.1e" % (p, a, fr, X, spn, r['kappa'], ['%.4g' % x for x in r['neg']], r['Qlim40_lmin'], r['Qeta_lmin'], info['floor']))
json.dump(out, open("pD3.json", "w"), indent=1)
