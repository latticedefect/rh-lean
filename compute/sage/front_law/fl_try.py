import sys, math, numpy as np, time
sys.dont_write_bytecode=True
import fl_common as F, fz_common as fz
p=int(sys.argv[1]); d=F.load(p)
print("p",p,"N",d["N"],"n0",d["n0"],"2X=2 lam Nr",2*d["lam"]*d["Nr"])
for t in (0.25,0.5,1,2,4):
    g=F.g_edge(d,np.array([t+0j]))[0]
    print(" g(%g)=%.4e   g*e^{lam Nr(t+1/t)}=%.4e"%(t,g.real, g.real*math.exp(d["lam"]*d["Nr"]*(t+1/t))))
# E two ways
tt=np.array([0.5,3.0,7.0,12.0])
t0=time.time(); E=F.E_line(d,tt); print("E_line %.1fs"%(time.time()-t0))
_,Ph=F.phi_line(p,tt)
for k,t in enumerate(tt):
    qr=fz.QR(d, F.band_alpha(t+3)); lam=qr.lam(1+1j*t)[0]
    print(" t=%5.2f E(edge)=%.6e%+.6ej  Lam-Phi=%.6e%+.6ej  |Phi|=%.3e"%(t,E[k].real,E[k].imag,(lam-Ph[k]).real,(lam-Ph[k]).imag,abs(Ph[k])))
