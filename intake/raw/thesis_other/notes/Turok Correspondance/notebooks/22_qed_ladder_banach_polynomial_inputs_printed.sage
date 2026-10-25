# 22_qed_ladder_banach_polynomial_inputs_printed.sage  (2026-09-03)
# Re-runs the thesis receipt fresh_derivation/220_continuum_derivative/151_discrete_qed_via_banach.sage
# (Ch9 §9.5.1) with every INPUT printed: alpha^{-1} (the receipt's value), mu = 288 pi/alpha, the base-240
# digit string c_{e,g2} and delta = sum c_k/240^{k+1}, P_197(q) = det(I - q B_2(197)); solves the Banach
# equation q P' + mu q P - (144 + delta) P = 0 for the root near a_e; compares with CODATA 2018; extracts
# C_2 (after Schwinger) and the residual after Petermann + Laporta-Remiddi + Laporta; repeats with delta = 0
# and with the digit string truncated, to show what the digits carry.  Numbers only.
from sage.all import *
import mpmath as mp
mp.mp.dps = 50
x = polygen(QQ, 'x')
T = BrandtModule(197).hecke_matrix(2); n = T.nrows()
P = (identity_matrix(QQ, n) - x*T).det()          # det(I - q B), degree 17
Pd = P.derivative()
print("P_197(q) = det(I - q B_2(197)): degree", P.degree(), "; leading coeff", P.leading_coefficient(), "; P(0) =", P(0))
alpha_inv = mp.mpf("137.035999084"); alpha = 1/alpha_inv
mu = 288*mp.pi/alpha
digits = [-53, 97, 60, 87, 52, 14, -45, 94]
def delta_of(ds): return sum(mp.mpf(c)/mp.mpf(240)**(k+1) for k, c in enumerate(ds))
a_codata = mp.mpf("0.001159652181208")
C2_pet = mp.mpf(197)/144 + mp.pi**2/12 - mp.pi**2*mp.log(2)/2 + 3*mp.zeta(3)/4
C3_pub = mp.mpf("1.181241456587200"); C4_pub = mp.mpf("-1.91224576492644")
aop = alpha/mp.pi
Pc = [mp.mpf(int(c.numerator()))/int(c.denominator()) for c in P.list()]
Pdc = [mp.mpf(int(c.numerator()))/int(c.denominator()) for c in Pd.list()]
def ev(cs, a):
    s = mp.mpf(0); pw = mp.mpf(1)
    for c in cs: s += c*pw; pw *= a
    return s
print("INPUTS: alpha^-1 =", alpha_inv, "; mu = 288 pi alpha^-1 =", mp.nstr(mu, 12), "; digits c =", digits)
print("Petermann C_2 (analytic) =", mp.nstr(C2_pet, 15), "; C_3 (Laporta-Remiddi) =", C3_pub, "; C_4 (Laporta 2017) =", C4_pub)
print()
print("digit string used | delta | root a_e | (a_e - CODATA)/CODATA | C_2 extracted (after Schwinger) | residual/(alpha/pi)^4 after C_2, C_3")
for label, ds in [("all 8 digits", digits), ("first 4 digits", digits[:4]), ("first 2 digits", digits[:2]), ("delta = 0", [])]:
    d = delta_of(ds); C = 144 + d
    f = lambda a: a*ev(Pdc, a) + mu*a*ev(Pc, a) - C*ev(Pc, a)
    root = mp.findroot(f, a_codata)
    c2 = (root - alpha/(2*mp.pi))/aop**2
    res4 = (root - alpha/(2*mp.pi) - C2_pet*aop**2 - C3_pub*aop**3)/aop**4
    print("%-15s | %s | %s | %s | %s | %s" % (label, mp.nstr(d, 10), mp.nstr(root, 16), mp.nstr((root - a_codata)/a_codata, 3), mp.nstr(c2, 10), mp.nstr(res4, 8)))
print()
print("published a_e (1+2+3+4 loops, alpha as above) =", mp.nstr(alpha/(2*mp.pi) + C2_pet*aop**2 + C3_pub*aop**3 + C4_pub*aop**4, 16), "; CODATA 2018 a_e =", a_codata)
print("C_4/C_3 published =", mp.nstr(C4_pub/C3_pub, 8), "; -phi =", mp.nstr(-(1+mp.sqrt(5))/2, 8), "; -3 C_4 =", mp.nstr(-3*C4_pub, 6))
