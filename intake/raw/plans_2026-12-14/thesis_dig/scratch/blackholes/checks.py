"""Black-hole / fabric checks. Run: sage -python checks.py"""
from sage.all import *
import mpmath as mp
mp.mp.dps = 40

print("== 1. Kerr/CFT Cardy entropy on the fabric hole (M = lam/4, a = sqrt(q)/2, G = 1)")
q, lam = var('q lam', domain='positive')
M = lam/4; a = sqrt(q)/2
D = sqrt(M**2 - a**2)
rp, rm = M + D, M - D
J = M*a
c = 12*J
TL = (rp + rm)/(4*pi*a); TR = (rp - rm)/(4*pi*a)
S_cardy = (pi**2/3)*(c*TL + c*TR)
S_BH = pi*(rp**2 + a**2)          # A/4, A = 4 pi (r+^2 + a^2)
print("  Cardy - BH:", (S_cardy - S_BH).simplify_full())
alpha = (lam + sqrt(lam**2 - 4*q))/2; beta = (lam - sqrt(lam**2 - 4*q))/2
print("  S - (pi/4) lam alpha:", (S_BH - pi/4*lam*alpha).simplify_full())
print("  S_inner - (pi/4) lam beta:", (pi*(rm**2 + a**2) - pi/4*lam*beta).simplify_full())
print("  S+ S- - (2 pi J)^2:", (pi*(rp**2+a**2)*pi*(rm**2+a**2) - (2*pi*J)**2).simplify_full())
print("  S/(2 pi J) - alpha/sqrt(q):", (S_BH/(2*pi*J) - alpha/sqrt(q)).simplify_full())
SL = (pi**2/3)*c*TL; SR = (pi**2/3)*c*TR
print("  S_L =", SL.simplify_full(), "  S_R =", SR.simplify_full())
ph = {lam: q + 1}
print("  photon: S =", S_BH.subs(ph).simplify_full().factor(), " S/(2piJ) =", (S_BH/(2*pi*J)).subs(ph).simplify_full(),
      " S+/S- =", (pi*(rp**2+a**2)/(pi*(rm**2+a**2))).subs(ph).simplify_full())
print("  photon S_R/S_L =", (SR/SL).subs(ph).simplify_full())
ed = {lam: 2*sqrt(q)}
print("  edge: S =", S_BH.subs(ed).simplify_full(), " 2 pi J =", (2*pi*J).subs(ed).simplify_full())
# Plancherel average of S_L over matter vs photon: <lam^2>_KM = q + 1
th = var('th')
for qq in [2, 3, 7]:
    r = 1/qq
    law = 2/pi*sin(th)**2*(1 + r)/(1 - 2*r*cos(2*th) + r**2)
    m2 = numerical_integral((2*sqrt(qq)*cos(th))**2*law, 0, pi)[0]
    print(f"  q={qq}: <lam^2>_Plancherel = {m2:.12f}  (q+1 = {qq+1});  <S_L>/S_L(photon) = {m2/(qq+1)**2:.12f} vs 1/(q+1) = {1/(qq+1):.12f}")

print("\n== 2. Landau free energy of AdS_{d+1} Schwarzschild vs the Hecke factor (Witten index)")
d, rho = var('d rho', domain='positive')
qd = d/(d - 2)
lamv = var('lamv')
F = (rho**(d-2) + rho**d)/(d - 2) - lamv*rho**(d-1)/(d - 1)
W = 1 - lamv*rho + qd*rho**2
print("  dF/drho - rho^(d-3) W:", (diff(F, rho) - rho**(d-3)*W).simplify_full())
onshell = qd*rho + 1/rho
print("  F on shell - rho^(d-2)(1-rho^2)/((d-1)(d-2)):",
      (F.subs(lamv=onshell) - rho**(d-2)*(1 - rho**2)/((d-1)*(d-2))).simplify_full())
print("  F at photon lam = q+1 minus rho^(d-2)(1-rho)^2/(d-2):",
      (F.subs(lamv=qd + 1) - rho**(d-2)*(1 - rho)**2/(d-2)).simplify_full())
print("  dF at Ramanujan edge lam = 2 sqrt q minus rho^(d-3)(1 - sqrt(q) rho)^2:",
      (diff(F, rho).subs(lamv=2*sqrt(qd)) - rho**(d-3)*(1 - sqrt(qd)*rho)**2).simplify_full())
# physical check: F proportional to M - T S with M ~ (d-1)(rho^d + rho^(d-2)), S ~ 4 pi rho^(d-1), 4 pi R T = (d-2) lam
Mphys = (d-1)*(rho**d + rho**(d-2)); Sphys = 4*pi*rho**(d-1); T4pi = (d-2)*lamv  # 4 pi R T
Fphys = Mphys - T4pi/(4*pi)*Sphys
print("  (M - T S) / ((d-1)(d-2) F):", (Fphys/((d-1)*(d-2)*F)).simplify_full())

print("\n== 3a. piecewise average and its smoothness at the Ramanujan radius")
qs, rh = var('qs rh', domain='positive')
fin = -(qs - 1)/2*log(1 - rh**2)
fout = log(qs*rh**2) - (qs - 1)/2*log(1 - 1/(qs**2*rh**2))
for k in range(0, 5):
    jump = (diff(fout, rh, k) - diff(fin, rh, k)).subs(rh=1/sqrt(qs)).simplify_full()
    print(f"  jump of derivative {k} at rho = 1/sqrt(q):", jump.factor())
print("\n== 3. Hartnoll-Yang eq. (91) as the tree's Ihara formula, at the horizon variable rho")
for qq in [2, 3, 7, 11]:
    for rr in [0.2, 0.5, 0.9]:
        if rr >= 1: continue
        r = mp.mpf(1)/qq
        f = lambda t: mp.log(1 - 2*mp.sqrt(qq)*mp.cos(t)*rr + qq*rr**2) * 2/mp.pi*mp.sin(t)**2*(1 + r)/(1 - 2*r*mp.cos(2*t) + r**2)
        lhs = mp.quad(f, [0, mp.pi])
        rhs = -(qq - 1)/mp.mpf(2)*mp.log(1 - mp.mpf(rr)**2)
        tag = "inside 1/sqrt(q)" if rr < 1/mp.sqrt(qq) else "between 1/sqrt(q) and 1"
        print(f"  q={qq:2d} rho={rr}: <log W> = {mp.nstr(lhs, 15)}  -(q-1)/2 log(1-rho^2) = {mp.nstr(rhs, 15)}  diff {mp.nstr(lhs - rhs, 3)}  [{tag}]")

print("\n== 4. AdS horizons are the reciprocals of the Kerr/CFT Frobenius pair")
for qq, ll in [(2, 3.0), (2, 3.5), (3, 4.0), (3, 5.2), (2, 2*float(sqrt(2.0)))]:
    al = (ll + float(sqrt(max(ll**2 - 4*qq, 0))))/2; be = (ll - float(sqrt(max(ll**2 - 4*qq, 0))))/2
    for rr in [1/al, 1/be]:
        print(f"  q={qq} lam={ll:.4f}: rho = {rr:.6f}, q rho + 1/rho = {qq*rr + 1/rr:.6f}")
print("  d - 1 = coth(eta)?  d=3:", ((3 + 1)/(3 - 1)), " d=4:", (2 + 1)/(2 - 1))
for dd in [8, 16, 24, 32]:
    print(f"  d={dd}: q = d/(d-2) = {QQ(dd)/(dd-2)},  1/(q-1) = {1/(QQ(dd)/(dd-2) - 1)}")

print("\n== 5. BTZ threshold vs tanh(eta/2) and the window")
rs = 2/mp.pi*mp.asinh(1)
for qq in [2, 3, 5]:
    eta = mp.log(qq)/2
    print(f"  q={qq}: tanh(eta/2) = {mp.nstr(mp.tanh(eta/2), 15)}, (sqrt q - 1)^2 = {mp.nstr((mp.sqrt(qq)-1)**2, 15)}, e^(-pi rho*) = {mp.nstr(mp.e**(-mp.pi*rs), 15)}")
print("  cosh(pi rho*/2) =", mp.nstr(mp.cosh(mp.pi*rs/2), 15), " cosh(pi rho*) =", mp.nstr(mp.cosh(mp.pi*rs), 15))

print("\n== 6. CM/BPS attractor point vs the fabric hole's complex horizon")
x, y, A, qq_ = var('x y A qq_')
V = (x**2 + y**2 - A*x + qq_)/y
sol = solve([diff(V, x) == 0, diff(V, y) == 0], [x, y], solution_dict=True)
print("  critical points:", sol)
print("  2 r+ for lam = A, a = sqrt(q)/2:  (A + i sqrt(4q - A^2))/2  (= Frobenius alpha)")

print("\n== 7. Is the photon entropy (pi/4) q (q+1) the log of an integer?  e^S for small q:")
for qq in [2, 3, 5, 7, 11, 167]:
    S = mp.pi/4*qq*(qq+1)
    print(f"  q={qq}: S = {mp.nstr(S, 12)}, e^S = {mp.nstr(mp.e**S, 12)}, S/(2 pi J) = sqrt q = {mp.nstr(mp.sqrt(qq), 12)}")
