import sys, math; sys.dont_write_bytecode=True
import numpy as np, fl_common as F
for p in (5003, 10007, 20021, 50021):
    d=F.load(p); X=d["lam"]*d["Nr"]
    tt=np.arange(0.02,40.0,0.01); E=F.E_line(d,tt)
    im=E.imag; re=E.real
    sc=tt[:-1][np.sign(im[:-1])*np.sign(im[1:])<0]
    print(p,"X=%.2f"%X,"sign changes of Im E(1+it):",np.round(sc,2)[:14].tolist())
    print("    pi k/log2:",[round(math.pi*k/math.log(2),2) for k in range(1,9)])
    print("    |Im E/Re E| at t=0.5: %.2e ; e^{-2X}=%.2e"%(abs(im[48]/re[48]), math.exp(-2*X)))
