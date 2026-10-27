# fl_run.py -- zeros of one series on one box.  Usage:
#   sage -python fl_run.py KIND P X0 X1 Y1 CW CH TAG [HCAP]
#   KIND = eta | i5 | photon | qinf (P = m0 for qinf);  box [X0,X1] x (Y0, Y1], Y0 = 1e-4*CH; cells CW x CH.
import sys, json, time, math, numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from fl_rows import eta_row, i5_series, photon_row, qinf_series, rK_table
import fl_core
T0 = time.time()
def log(*a): print("[%7.1fs]" % (time.time() - T0), *a, flush=True)
kind, p = sys.argv[1], int(sys.argv[2]); X0, X1, Y1, CW, CH = map(float, sys.argv[3:8]); tag = sys.argv[8]
HCAP = float(sys.argv[9]) if len(sys.argv) > 9 else 0.5
YSTART = float(sys.argv[10]) if len(sys.argv) > 10 else None   # optional: box (YSTART, Y1] for chunked runs
meta = dict(kind=kind, p=p, box=[X0, X1, Y1], cell=[CW, CH], hcap=HCAP)
if kind == 'eta':
    D, N0, ds = eta_row(p); NMAX = len(D) - 1; lead = N0
    # rigorous relative tail beyond NMAX at x = X0 (Deligne |D(n)| <= 6 d(n) sqrt n), integral bound for sum_{n>NMAX} d(n) n^{1/2-x}
    def tailb(x):
        # d(n) <= n^{0.25} * 9 is crude; use sum_{n>NMAX} d(n) n^{-s} <= int_{NMAX}^inf (log t + 2 gamma + 1) t^{-s} dt  (s = x - 1/2 > 1, Dirichlet hyperbola, upper bound with margin 2)
        s = x - 0.5; a = math.log(NMAX)
        I = NMAX ** (1 - s) * ((a + 2.2) / (s - 1) + 1 / (s - 1) ** 2)
        return 2 * 6 * I * N0 ** x / abs(D[N0])
    meta.update(N0=N0, NMAX=NMAX, D_N0=float(D[N0]), tail_bound_at_X0=tailb(X0), tail_bound_at_X0p1=tailb(X0 + 1))
elif kind == 'i5':
    info, ds = i5_series(p); lead = int(info['n'][0])
    meta.update(N0=info['N0'], n_range=[int(info['n'][0]), int(info['n'][-1])], nterms=len(info['n']), lead=lead)
elif kind == 'photon':
    S0, lead, ds = photon_row(p); meta.update(lead=int(lead), S0_lead=float(S0[lead]), NMAX=len(S0) - 1)
elif kind == 'qinf':
    ds, k0 = qinf_series(p); meta.update(m0=p, k0=int(k0), K=1000)
log("series %s: %d terms; terms used at x = X0: %d (dropped weight <= 1e-15)" % (ds.name, len(ds.lam), ds.nterms(X0, 1e-15)))
log("meta", meta)
X = np.arange(X0, X1 + 1e-9, CW); X[-1] = X1
Y = np.arange(1e-4 * CH if YSTART is None else YSTART, Y1 + 1e-9, CH); meta['ystart'] = float(Y[0])
if Y[-1] < Y1 - 1e-9: Y = np.append(Y, Y1)
log("grid %d x %d cells" % (len(X) - 1, len(Y) - 1))
zs, st = fl_core.find_zeros(ds, X, Y, hcap=HCAP, scale=CW, log=log)
log("windings: total %d, located %d; samples %d, refinements %d / %d, max |winding - integer| %.2e" % (
    st['total_winding'], len(zs), st['samples'], st['refine'], st['locate_refine'], st['max_frac']))
for z in zs:
    z['s_re'] = 2 - z['w_re'] if kind in ('eta', 'i5') else None
    log("  w = %.10f %+.8fi   |F| %.1e  sum|terms| %.2e  |F'| %.2e" % (z['w_re'], z['w_im'], z['resid'], z.get('absF', float('nan')), z.get('dF', float('nan'))))
meta.update(stats=st, zeros=zs, seconds=time.time() - T0)
json.dump(meta, open("zeros_%s.json" % tag, "w"), indent=1, default=float)
log("wrote zeros_%s.json" % tag)
