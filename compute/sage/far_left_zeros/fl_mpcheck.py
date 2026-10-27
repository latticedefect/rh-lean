# fl_mpcheck.py -- mpmath (dps 30) check of float zeros: exact integer D_Sage, all n <= NMAX, Newton in mpmath.
# Usage: sage -python fl_mpcheck.py zeros_X.json [eta|i5]
import sys, json; sys.path.insert(0, '.')
import mpmath as mp, numpy as np
from fl_rows import eta_row, i5_series
mp.mp.dps = 30
Z = json.load(open(sys.argv[1])); kind = Z['kind']; p = Z['p']
if kind == 'eta':
    D, N0, _ = eta_row(p); ns = [int(n) for n in np.nonzero(D)[0]]; cs = [int(D[n]) for n in ns]
else:
    info, _ = i5_series(p); ns = [int(n) for n in info['n']]; cs = [int(c) for c in info['c']]
L = [mp.log(n) for n in ns]
def F(w):
    f = mp.mpc(0); fd = mp.mpc(0)
    for c, l in zip(cs, L):
        e = c * mp.exp(-w * l); f += e; fd -= l * e
    return f, fd
out = []; mx = 0
for z in Z['zeros']:
    w0 = mp.mpc(z['w_re'], z['w_im']); w = w0
    for it in range(6):
        f, fd = F(w); w = w - f / fd
    f, fd = F(w); nrm = abs(cs[0] * mp.exp(-w * L[0]))
    d = float(abs(w - w0)); mx = max(mx, d)
    out.append(dict(w_float=[z['w_re'], z['w_im']], w_mp=[mp.nstr(w.real, 25), mp.nstr(w.imag, 25)], diff=d, resid_rel=float(abs(f) / nrm)))
    print("w_mp = %s %s   |w_float - w_mp| = %.2e   |F(w_mp)|/|D(N0) N0^-w| = %.1e" % (mp.nstr(w.real, 20), mp.nstr(w.imag, 20), d, float(abs(f) / nrm)), flush=True)
print("max |w_float - w_mp| = %.2e over %d zeros" % (mx, len(out)))
json.dump(dict(src=sys.argv[1], dps=30, max_diff=mx, zeros=out), open("mpcheck_" + sys.argv[1].replace("zeros_", ""), "w"), indent=1)
