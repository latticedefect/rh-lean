# pE2b.py -- (E2) extended after the first E2 run (labelled): single-zero thresholds y*_j for every L(eta) zero below 40 on the
# a = log46/2 spans, against the displacement |beta - 1/2| of the nearest level strip zero at 5003, 20021, 50021.
# Also: the level's own displacements put on Q_eta one zero at a time (Q_eta - Z_eta,j + Z_level,j): kappa per zero.
import json, math, numpy as np
from pcore import *
strip5, Leta = strip_and_eta(5003)
W = np.load("../exp_link5/weil_5003.npz")
lev = {p: strip_and_eta(p)[0] for p in (5003, 20021, 50021)}
a = math.log(46) / 2; sp = Span(a); A0 = sp.A0; Qe = W['L/2_Qeta']
eta40 = [g for g in Leta if g <= 40.3]
ys = np.concatenate([np.arange(0.005, 0.1, 0.005), np.arange(0.1, 1.0, 0.025), np.arange(1.0, 3.01, 0.1)])
res = []
for j, g in enumerate(eta40):
    Zj = zero_form(sp, [(0.5, g, 1)])
    row = dict(j=j + 1, gamma=g)
    for spn in ('cos', 'thesis'):
        thr = None
        for y in ys:
            ev = eig_span(Qe - Zj + zero_form(sp, [(0.5 + y, g, 1)]), A0, spn)
            if ev[0] < -1e-10 * np.max(np.abs(ev)): thr = float(y); break
        row['ystar_' + spn] = thr
    for p, st in lev.items():
        z = min(st, key=lambda z: abs(z[1] - g)); row['lev%d' % p] = (z[0] - 0.5, z[1])
        for spn in ('cos', 'thesis'):
            ev = eig_span(Qe - Zj + zero_form(sp, [z]), A0, spn)
            row['kappa_one_%d_%s' % (p, spn)] = int(np.sum(ev < -1e-10 * np.max(np.abs(ev))))
    res.append(row)
    print("j=%2d gamma=%7.3f y*cos %s y*thesis %s | level beta-1/2: 5003 %+.4f (t %.3f), 20021 %+.4f, 50021 %+.4f | kappa(one level zero) cos %d/%d/%d thesis %d/%d/%d"
          % (j + 1, g, row['ystar_cos'], row['ystar_thesis'], row['lev5003'][0], row['lev5003'][1], row['lev20021'][0], row['lev50021'][0],
             row['kappa_one_5003_cos'], row['kappa_one_20021_cos'], row['kappa_one_50021_cos'], row['kappa_one_5003_thesis'], row['kappa_one_20021_thesis'], row['kappa_one_50021_thesis']), flush=True)
json.dump(res, open("pE2b.json", "w"), indent=1)
