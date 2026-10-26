"""hf_bracket.py -- dh_control's own HF instrument (beta taper, delta = min(L/4, 1/4), 7 cosines centred at oc, float64,
fl_windows.py/jw_copy.py copies, hi resolution only) at arbitrary window length L: lowest eigenvalue of Q_DH and Q_chi4,
then bisection of the DH sign change.  Usage: sage -python hf_bracket.py OC L1 L2 NSCAN"""
import sys, math, json, time
import numpy as np
import jw_copy as jw, fl_windows as fw, funcs
OC = float(sys.argv[1]); L1, L2 = float(sys.argv[2]), float(sys.argv[3]); NS = int(sys.argv[4])
R = funcs.build(60)
fw.HF['omega_c'] = OC
lam = {k: [float(x) for x in R[k]['lam']] for k in ('DH', 'chi-4')}
def low(L):
    win = fw.make_window(L, 'hf', 'hi')
    Nc = int(math.floor(math.exp(L))) + 1          # comb n < e^L (fl_windows.comb also checks log n < L)
    out = {}
    for k in ('DH', 'chi-4'):
        Q = fw.arch(win, R[k]['arch']) - fw.comb(win, lam[k], min(Nc, len(lam[k])))
        out[k] = float(jw.geig(Q, win.Nm)[0][0])
    return out
T0 = time.time()
res = []
for L in np.linspace(L1, L2, NS):
    r = low(L); res.append((L, r)); print('L=%.4f  DH %+.6f  chi4 %+.6f  [%.0fs]' % (L, r['DH'], r['chi-4'], time.time() - T0), flush=True)
# bisection on the first sign change
for (La, ra), (Lb, rb) in zip(res[:-1], res[1:]):
    if ra['DH'] > 0 and rb['DH'] < 0:
        a, b = La, Lb
        for _ in range(18):
            m = 0.5 * (a + b)
            if low(m)['DH'] > 0: a = m
            else: b = m
        print('DH lowest eigenvalue crosses 0 at L = %.6f (N = e^L = %.2f)  [%.0fs]' % (0.5 * (a + b), math.exp(0.5 * (a + b)), time.time() - T0), flush=True)
        break
