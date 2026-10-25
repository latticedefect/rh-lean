# Formulas copied from Lean: Endpoint.balancedRowCount, EndpointTheta.highExponent (θ coefficient −1).
import numpy as np

def R(d,y):
    den=(37+34*y)/18; pw=(7+18*y+8*y*y)/9
    J=(5/6-d)*den+d*pw
    return 1-5/6+(5/6-d)*(1+d*pw/(2*J))
D,Y=np.meshgrid(np.linspace(0,5/6,601),np.linspace(0,0.5,301))
RR=R(D,Y)
def theta_high(h,ell,ly):
    # highExponent θ ly ell h δ q R = 0  solved for θ, q=(1/2−y)δ, maximised over bins
    q=(0.5-Y)*D
    v=(1+D)/2-(1+D)/2*ly-(1-(1+D)/2)*ell-(D/2-q)*ell+h*(RR+D/2-1/6)
    return v.max()
def check():
    th=theta_high(13/16,1/6,23/48); print("OpenAI geometry (7/8, l_y=23/48): θ_high*48000 =",th*48000)
    th=theta_high(13/16,1/6,5747/12000); print("OpenAI new geometry l_y=5747/12000: θ_high*48000 =",th*48000)
check()
# photon low side: θ_low = 1 − h/6 (b/12 removed). OpenAI low: 1 − h/6 + (l_y − l_x)/12.
# constraints: l_x = 1 + ℓ − h > 0, l_y ≤ 1 − ℓ − l_x = h − 2ℓ, ℓ>0
best=None
for h in np.linspace(0.70,0.95,251):
  for ell in np.linspace(0.05,0.30,126):
    lx=1+ell-h; ly=h-2*ell
    if lx<=0 or ly<=0: continue
    th=max(1-h/6, theta_high(h,ell,ly))
    if best is None or th<best[0]: best=(th,h,ell,lx,ly)
print("photon low + sextic high, best θ*48000 = %.1f at h=%.4f ell=%.4f l_x=%.4f l_y=%.4f"%(best[0]*48000,*best[1:]))
best=None
for h in np.linspace(0.70,0.95,251):
  for ell in np.linspace(0.05,0.30,126):
    lx=1+ell-h; ly=h-2*ell
    if lx<=0 or ly<=0: continue
    th=max(1-h/6+(ly-lx)/12, theta_high(h,ell,ly))
    if best is None or th<best[0]: best=(th,h,ell,lx,ly)
print("OpenAI low + sextic high (sanity), best θ*48000 = %.1f at h=%.4f ell=%.4f l_x=%.4f l_y=%.4f"%(best[0]*48000,*best[1:]))
