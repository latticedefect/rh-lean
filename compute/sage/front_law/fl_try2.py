import sys, math, numpy as np
sys.dont_write_bytecode=True
import fl_common as F
p=5003; d=F.load(p); lam=d["lam"]; Nr=d["Nr"]
n=np.arange(len(d["S"])).astype(float)
for t in (0.5,0.8,1.0):
    thS=np.sum(d["S"]*np.exp(-lam*n*t)); tha=np.sum(d["aeta"][:len(n)]*np.exp(-lam*n*t))
    thSd=t**-2*np.sum(d["D"]*np.exp(-lam*n/t))
    m=np.arange(1,200); thad=Nr*t**-2*np.sum(d["aeta"][1:200]*np.exp(-lam*m*Nr/t))
    print(t,"thS direct %.10e  via D %.10e | tha direct %.10e via FE %.10e | g direct %.4e"%(thS,thSd,tha,thad,thS-6*tha))
