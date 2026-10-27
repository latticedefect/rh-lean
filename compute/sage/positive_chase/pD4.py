# pD4.py -- POST-HOC: (D) at 50021 redone with rows to 600000 (pC's 50021 large-support runs used the cached 214419 row; pD3 showed
# that at 20021 the cached-row failure at a = 2.87 was a row-end tail artefact). Fixed supports log46/2 * frac; X = 2.5, 3.5.
import sys, json, math, numpy as np
sys.stdout.reconfigure(line_buffering=True)
from pcore import *
from pG_sweep_lib import rows
out = {}
p = 50021; S, D = rows(p); strip, Leta = strip_and_eta(p); H = max(z[1] for z in strip)
Dh = D.copy(); Dh[len(D) // 2:] = 0; _, lrh, rh = series_from_row(Dh)
for fr in (1.5, 1.7, 2.0):
    a = math.log(46) / 2 * fr; lf = LevelForms(p, a, S, D)
    Qlim = lf.Qeta + zero_form(lf.sp, strip) - zero_form(lf.sp, [(0.5, g, 1) for g in Leta if g <= H])
    for X in (2.5, 3.5):
        QX, info = lf.QX(X); QXh, _ = lf.QX(X, lrh, rh)
        for spn in ('cos', 'thesis'):
            ev = eig_span(QX, lf.A0, spn); evh = eig_span(QXh, lf.A0, spn); err = np.abs(ev - evh)
            tol = np.maximum(10 * err, max(10 * info['floor'], 1e-13 * np.max(np.abs(ev))))
            r = dict(kappa=int(np.sum(ev < -tol)), unres=int(np.sum(np.abs(ev) <= tol)), lmin=float(ev[0]), lmin_half=float(evh[0]), Qlim40_lmin=float(eig_span(Qlim, lf.A0, spn)[0]), Qeta_lmin=float(eig_span(lf.Qeta, lf.A0, spn)[0]))
            out['%g|%g|%s' % (fr, X, spn)] = r
            print("p=%d a=%.3f (frac %g) X=%.1f %-6s | Q^(X) kappa %d (unres %d) lmin %.4g (half row %.4g) | Q_lim40 lmin %.4g | Q_eta lmin %.3g" % (p, a, fr, X, spn, r['kappa'], r['unres'], r['lmin'], r['lmin_half'], r['Qlim40_lmin'], r['Qeta_lmin']))
json.dump(out, open("pD4.json", "w"), indent=1)
