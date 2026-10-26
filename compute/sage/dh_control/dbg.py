import math, numpy as np, jw_copy as jw, fl_windows as fw, funcs
R=funcs.build(60)
L=math.log(46)
win=fw.make_window(L,'cosine','hi')
K1=win.archzeta(); K2=fw.arch(win,('R',0,1))
print(np.abs(K1-K2).max(), np.abs(K1).max())
ns=list(range(2,46)); vm=[]
import sympy
lam=[float(x) for x in R['zeta']['lam']]
C1=win.comb(ns,[lam[n] for n in ns]); C2=fw.comb(win,lam,46)
print(np.abs(C1-C2).max())
ev=jw.geig(K1-C1,win.Nm)[0]; print(ev[:3])
