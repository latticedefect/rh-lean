# pX_zeros.py -- POST-HOC: locate the zeros of P_D (full row) in the band where Q^(X) jumps (pX_scan), with fl_core (far_left_zeros'
# argument-principle finder, copied unchanged), and give each zero's single-zero form and its inertia on the spans.
# Usage: p frac x0 x1 ymax
import sys, json, math, numpy as np
sys.stdout.reconfigure(line_buffering=True)
from pcore import *
from fl_core import DSeries, find_zeros
p = int(sys.argv[1]); fr = float(sys.argv[2]); x0, x1, ymax = map(float, sys.argv[3:6])
S, D = load_rows(p); N1, lr, r = series_from_row(D)
ds = DSeries(np.concatenate([[0.0], lr]), np.concatenate([[1.0], r]), "D%d" % p)
zs, st = find_zeros(ds, np.linspace(x0, x1, 3), np.linspace(0.0, ymax, int(ymax // 50) + 1), log=lambda *a: None)
print("p=%d box [%g,%g]x[0,%g]: winding %d, located %d" % (p, x0, x1, ymax, st['total_winding'], len(zs)))
a = math.log(46) / 2 * fr if p in (5003, 20021, 50021) else math.log(p // 108) / 2 * fr
sp = Span(a); out = []
for z in zs:
    rho = (2 - z['w_re'], z['w_im'], 1); Z = zero_form(sp, [rho])
    row = dict(w_re=z['w_re'], w_im=z['w_im'], s_re=2 - z['w_re'], resid=z['resid'])
    for spn in ('cos', 'thesis'):
        ev = eig_span(Z, sp.A0, spn); row[spn] = [float(ev[0]), float(ev[-1])]
    out.append(row)
    print("  zero s = %.5f + %.4fi (resid %.1e): single-zero form on a=%.4f: cos [%.4g, %.4g], thesis [%.4g, %.4g]" % (row['s_re'], z['w_im'], z['resid'], a, row['cos'][0], row['cos'][1], row['thesis'][0], row['thesis'][1]))
json.dump(dict(p=p, box=[x0, x1, ymax], stats={k: v for k, v in st.items() if isinstance(v, (int, float))}, zeros=out), open("pX_zeros_%d_%g_%g_%g.json" % (p, fr, x0, x1), "w"), indent=1)
