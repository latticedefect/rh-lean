import mpmath as mp
from fractions import Fraction
mp.mp.dps = 30
phi = (1+mp.sqrt(5))/2
def bstar(q):
    s = 2*mp.sqrt(q)/(q+1)
    return mp.findroot(lambda b: mp.besseli(2,2*b)/mp.besseli(1,2*b)-s, 3)
print("== (c) Wilson beta*(q) read as a 4D SU(2) coupling: beta = beta_W/2 = 2/g^2, alpha_g = 1/(2 pi beta*)")
for q in (2,3,5,7,phi**2):
    b = bstar(q); print(f"q={mp.nstr(q,6):>8}  beta*={mp.nstr(b,8):>10}  beta_W=2beta*={mp.nstr(2*b,8):>10}  1/alpha_g=2pi beta*={mp.nstr(2*mp.pi*b,8)}")
print("targets (memory): 1/alpha=137.036, 1/alpha_2(MZ)~29.6, 1/alpha_s(MZ)=8.47, GUT 1/alpha_1(MZ)~59")
print("== gap survival: normalized floor 1 - sech eta_q vs thesis minima (Ch15 15.2.1: 0.060, 0.147, 0.262, 0.353)")
for q,m in ((2,.060),(3,.147),(5,.262),(7,.353)):
    f = 1-2*mp.sqrt(q)/(q+1); print(q, mp.nstr(f,6), "thesis min", m, "ok" if m>=f else "VIOLATES")
print("== condensation depth bits = log2 cosh eta_q (THE_PICTURE table: 0.084963 0.207519 0.423998 0.596323)")
for q in (2,3,5,7): print(q, mp.nstr(mp.log(mp.cosh(mp.log(q)/2),2),7), " Ihara period 2pi/log q =", mp.nstr(2*mp.pi/mp.log(q),7), "= pi/eta")
print("== 9/8 = cosh^2 eta_2 :", mp.cosh(mp.log(2)/2)**2)
print("== alpha_s = 1/sqrt72 = sinh eta_2 tanh eta_2 :", mp.sinh(mp.log(2)/2)*mp.tanh(mp.log(2)/2), 1/mp.sqrt(72))
print("== alpha_G structure: phi^-214 = exp(-214 eta(phi^2)) = exp(-107 eta(phi^4))")
aG_meas = mp.mpf('6.67430e-11')*mp.mpf('9.1093837139e-31')**2/(mp.mpf('1.054571817e-34')*mp.mpf('299792458'))
print("  measured alpha_G(e) (CODATA22, memory) =", mp.nstr(aG_meas,8), " -ln/ln phi =", mp.nstr(-mp.log(aG_meas)/mp.log(phi),8))
print("  phi^-214 =", mp.nstr(phi**-214,8), " ratio meas/phi^-214 =", mp.nstr(aG_meas/phi**-214,8), " 25/27 =", mp.nstr(mp.mpf(25)/27,8))
print("== C5 window: Volkov C5 = 5.891(61); -3 C4 =", mp.nstr(-3*mp.mpf('-1.9122457649'),10), "residual needed 0.1543 +- 0.061")
res = 5.891 - 3*1.9122457649
cnt1 = sorted(set(Fraction(p,r) for r in range(1,21) for p in range(0,21) if abs(p/r-res) <= 0.061))
cnt2 = sorted(set(Fraction(p,r) for r in range(1,21) for p in range(0,21) if abs(p/r-res) <= 0.122))
print("  rationals p/r (r<=20) within 1 sigma:", len(cnt1), [str(f) for f in cnt1][:20]); print("  within 2 sigma:", len(cnt2))
print("== lepton rapidities x = 2 sqrt2 cosh(eta_x); in units of eta_2 = (1/2)log 2")
for nm,x in (("photon",3),("alpha^-1",mp.mpf('137.035999177')),("muon",mp.mpf('206.7682827')),("tau",mp.mpf('3477.365'))):
    e = mp.acosh(x/(2*mp.sqrt(2))); print(f"  {nm:<9} eta_x={mp.nstr(e,10)}  eta_x/eta_2={mp.nstr(e/(mp.log(2)/2),10)}")
print("== cos thW on-shell vs sech eta_q: solve 2sqrt q/(q+1) = 0.881361 ->")
c = mp.mpf('0.881361'); xr = (1+mp.sqrt(1-c**2))/c; print("  q =", mp.nstr(xr**2,8), " d = 2q/(q-1) =", mp.nstr(2*xr**2/(xr**2-1),6))
print("== alpha CODATA comparisons (memory): framework 137.035999084")
for nm,v,s in (("CODATA2018",'137.035999084','0.000000021'),("CODATA2022",'137.035999177','0.000000021'),("Fan2023 g-2",'137.035999166','0.000000015'),("Rb2020",'137.035999206','0.000000011'),("Cs2018",'137.035999046','0.000000027')):
    print(f"  {nm:<12} pull = {mp.nstr((mp.mpf('137.035999084')-mp.mpf(v))/mp.mpf(s),4)} sigma")
