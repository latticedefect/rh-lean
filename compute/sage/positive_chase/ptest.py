# ptest.py -- validation of pcore against exp_link5 at 5003 (cs Q_level with the 34 far zeros: Q^(5) + Z_far(Re w>5) = Q_level).
import json, math, time, sys, numpy as np
sys.stdout.reconfigure(line_buffering=True)
from pcore import *
t0 = time.time()
S, D = load_rows(5003)
W = np.load("../exp_link5/weil_5003.npz")
FZ = json.load(open(RC + "2026-10-25_dual_remainder/farzeros_5003_all.json"))
farz = [(2 - z['w_re'], z['w_im'], 1) for z in FZ['zeros']]
for tag, a in (('L/4', math.log(46) / 4), ('L/2', math.log(46) / 2)):
    lf = LevelForms(5003, a, S, D)
    print("a=%s: comb_S vs comb_eta1 max diff %.2e; Qeta vs link5 %.2e" % (tag, np.max(np.abs(lf.cS - lf.P['comb_eta1'])), np.max(np.abs(lf.Qeta - W[tag + '_Qeta']))))
    for DT in (0.02, 0.01):
        Q5, info = lf.QX(5.0, DT=DT)
        Qlev = Q5 + zero_form(lf.sp, farz)
        d = Qlev - W[tag + '_Qlevel']
        for spn in ('cos', 'thesis'):
            ev = eig_span(Qlev, lf.A0, spn); ev0 = eig_span(W[tag + '_Qlevel'], lf.A0, spn)
            print("  DT=%.3f %s: Q_level eigs (mine) %s | link5 %s | max|dQ| %.2e | info %s" % (DT, spn, np.array2string(ev[:3], precision=6), np.array2string(ev0[:3], precision=6), np.max(np.abs(sub(d, SPANS[spn]))), {k: info[k] for k in ('NF', 'DT', 'tau_max', 'nterms', 'dropped', 'min_den')}), flush=True)
print("%.1fs" % (time.time() - t0))
