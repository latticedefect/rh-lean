"""pent_diag.py -- quadrature stability (NW 4001/GL 400 vs 8001/800) of the joint split-B near minimum on the cosine span, and the
near-band fraction (1/pi) int_0^tau0 ghat_v^2 of its lowest direction v (||v|| = 1).  Usage: python3 pent_diag.py > pent_diag.log"""
import sys, math, numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pentagonal_weil as pw
jw = pw.jw
def run(nw, ngl, p, kind, groups):
    jw.NW = nw; jw.NTAU_GL = ngl
    # rebuild near blocks via analyse internals: reuse analyse and extract eigenvector by recomputation
    N, ns, lam0, _ = jw.load_lambda(p); L = math.log(N)
    win = jw.Window(L, kind, nw=nw)
    x, wt = np.polynomial.legendre.leggauss(ngl); tau = 0.5*pw.TAU0*(x+1); wt = 0.5*pw.TAU0*wt
    gh = win.ghat(tau); cosm = np.cos(np.outer(np.log(ns), tau))
    rows = pw.rows_of(groups)
    spec = {'0': (108.,[0.,1.],True,lam0['0']), 'eta': (108.,[0.,1.],False,lam0['1']), 'etabar': (108.,[0.,1.],False,lam0['2'])}
    for nm,o in pw.OBJ.items():
        spec[nm] = (o['cond'], o['mus'], o['pole'], sum(pw.lam_factor(f,N) for f in o['factors'])[2:N])
    J = 0
    for nm in rows:
        c, mus, pole, lam = spec[nm]
        kv = pw.kern(c, mus)(tau); Dv = (lam/np.sqrt(ns)) @ cosm
        J = J + (win.pole if pole else 0) + (gh*(wt*(kv-2*Dv))) @ gh.T/np.pi
    ev, V = pw.geig(J, win.Nm); v = V[:,0]
    # near fraction of the lowest direction: int_0^tau0 ghat_v^2 / (pi/1 * ||g||^2 /... ) ; ||g||^2 = (1/pi) int_0^inf ghat^2
    gv = v @ gh
    near = (wt*gv**2).sum()/np.pi
    return ev[0], near, pw.compress_min(J, win.Nm, win.M0)
for groups,lab in [([], 'base'), (['a'], '+a'), (['c'], '+c'), (['a','b','c'], 'union')]:
    for p in (20021, 50021):
        r1 = run(4001, 400, p, 'cosine', groups); r2 = run(8001, 800, p, 'cosine', groups)
        print('%-6s p=%d cosine: joint NearB min %.4e (NW 4001, GL 400) vs %.4e (8001, 800); near fraction of lowest dir %.3e; M0-perp min %.4e' % (lab, p, r1[0], r2[0], r1[1], r1[2]))
