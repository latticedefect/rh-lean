exec(open('high_opt.py').read().split('def check')[0])
import numpy as np
# photon low side θ_low = 1 − h/6; conductor h ≤ θ; l_x = 1+ℓ−h > 0; l_y ≤ h − 2ℓ (row length l_x+l_y+ℓ ≤ 1)
best=None
for h in np.linspace(0.78,0.88,201):
  for ell in np.linspace(0.02,0.30,281):
    lx=1+ell-h
    for ly in [h-2*ell]:
      if lx<=0 or ly<=0: continue
      th=max(1-h/6, theta_high(h,ell,ly), h)
      if best is None or th<best[0]: best=(th,h,ell,lx,ly,1-h/6,theta_high(h,ell,ly))
print("photon low + sextic high + h≤θ: best θ*48000 = %.1f  h=%.4f ell=%.4f l_x=%.4f l_y=%.4f  (θ_low %.1f, θ_high %.1f)"%(best[0]*48000,*best[1:5],best[5]*48000,best[6]*48000))
# at θ=41500 exactly: is there (h,ℓ) with θ_high ≤ 41500, h ≤ 41500, 1−h/6 ≤ 41500?
ok=[]
for h in np.linspace(0.8125,41500/48000,60):
  for ell in np.linspace(0.02,0.30,281):
    lx=1+ell-h; ly=h-2*ell
    if lx<=0 or ly<=0: continue
    t=theta_high(h,ell,ly)
    if t<=41500/48000: ok.append((t*48000,h,ell))
print("geometries reaching 41500 on the high side:",len(ok), min(ok) if ok else None)
