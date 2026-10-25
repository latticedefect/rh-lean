import numpy as np
def Rb(d,y):
    den=(37+34*y)/18; pw=(7+18*y+8*y*y)/9; J=(5/6-d)*den+d*pw
    return 1-5/6+(5/6-d)*(1+d*pw/(2*J))
# OpenAI's sourceExponent (CentralExponent.lean) with 17/48→lx, 5747/12000→ly, slot 1/6→ell, contour 17/50 kept
def sE(a,d,R,q,lx,ly,ell): return lx*(0.5-17/50)+a+17/50-1-a*ly-d*17/50+d*R+d*(a-0.5)+ell*(17/50-0.5+q)
def cOff(lx,ell): return -5/6+lx/3+ell/6          # c = −(1−z0)+(1/2−z0)l_x+z0·ℓ at z0=1/6
def bins(h,lx,ly,ell):
    c=cOff(lx,ell); out={}
    D,X=np.meshgrid(np.linspace(0,5/6,401),np.linspace(0,0.5,201))
    out['balanced']=(sE((1+D)/2,h,Rb(D,0.5-X),D*X,lx,ly,ell)-c).max()
    d=np.linspace(5/6,1,201); out['high']=(sE((1+d)/2,h,1-d,d/2,lx,ly,ell)-c).max()
    out['floor']=(sE(51/100,h,1,1/100,lx,ly,ell)-c)
    d=np.linspace(0,5/6,401); out['intermediate']=max((sE((1+d)/2,dd,76/75-2*d/3,d/2,lx,ly,ell)-c).max() for dd in np.linspace(0,0.5,51))
    return {k:round(v*48000,1) for k,v in out.items()}
print("OpenAI geometry lx=17/48 ly=5747/12000 ell=1/6:",bins(13/16,17/48,5747/12000,1/6))
# keep h=13/16 (θ_low = 1−h/6 = 41500/48000 with the photon), l_x = 1+ℓ−h, l_y = h−2ℓ (row length max)
h=13/16
for ell in [1/6,0.15,0.12,0.10,0.08,0.06,0.04]:
    lx=1+ell-h; ly=h-2*ell
    print("ell=%.4f lx=%.4f ly=%.4f"%(ell,lx,ly),bins(h,lx,ly,ell))
