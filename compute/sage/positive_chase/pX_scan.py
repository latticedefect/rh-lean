# pX_scan.py -- POST-HOC (after pC): scan X for Q^(X) at one level and support, to locate the abscissa X* where Q^(X) first acquires
# a negative square, and the jump of Q^(X) there (the zeros of Lambda_S crossed: Re s = 2 - X). Usage: p frac X0 X1 dX
import sys, json, math, numpy as np
sys.stdout.reconfigure(line_buffering=True)
from pcore import *
p = int(sys.argv[1]); fr = float(sys.argv[2]); X0, X1, dX = map(float, sys.argv[3:6])
S, D = load_rows(p); a = math.log(46) / 2 * fr if p in (5003, 20021, 50021) else math.log(p // 108) / 2 * fr
lf = LevelForms(p, a, S, D); out = []
for X in np.arange(X0, X1 + 1e-9, dX):
    QX, info = lf.QX(float(X)); row = dict(X=float(X))
    for spn in ('cos', 'thesis'):
        ev = eig_span(QX, lf.A0, spn); tol = max(10 * info['floor'], 1e-13 * np.max(np.abs(ev)))
        row[spn] = dict(kappa=int(np.sum(ev < -tol)), lmin=float(ev[0]), l2=float(ev[1]))
    out.append(row)
    print("p=%d a=%.4f X=%.3f (Re s > %.3f) | cos kappa %d lmin %.5g l2 %.4g | thesis kappa %d lmin %.5g" % (p, a, X, 2 - X, row['cos']['kappa'], row['cos']['lmin'], row['cos']['l2'], row['thesis']['kappa'], row['thesis']['lmin']))
json.dump(dict(p=p, a=a, rows=out), open("pX_scan_%d_%g.json" % (p, fr), "w"), indent=1)
