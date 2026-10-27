# pD5.py -- POST-HOC: half-row tail check of the 20021 a = log46 (frac 2) negatives found by pD3 (rows to 150000 vs 75000).
import sys, json, math, numpy as np
sys.stdout.reconfigure(line_buffering=True)
from pcore import *
from pG_sweep_lib import rows
S, D = rows(20021); Dh = D.copy(); Dh[len(D) // 2:] = 0; _, lrh, rh = series_from_row(Dh)
a = math.log(46); lf = LevelForms(20021, a, S, D); out = {}
for X in (2.5, 3.5):
    QX, info = lf.QX(X); QXh, _ = lf.QX(X, lrh, rh)
    for spn in ('cos', 'thesis'):
        ev = eig_span(QX, lf.A0, spn); evh = eig_span(QXh, lf.A0, spn)
        out['%g|%s' % (X, spn)] = dict(ev=[float(x) for x in ev[:3]], ev_half=[float(x) for x in evh[:3]])
        print("20021 a=%.3f X=%.1f %-6s | lowest eigenvalues %s | half row %s" % (a, X, spn, np.array2string(ev[:3], precision=5), np.array2string(evh[:3], precision=5)))
json.dump(out, open("pD5.json", "w"), indent=1)
