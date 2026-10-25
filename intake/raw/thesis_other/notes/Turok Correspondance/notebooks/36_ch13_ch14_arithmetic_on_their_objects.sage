# 36_ch13_ch14_arithmetic_on_their_objects.sage  (2026-09-04)
# Four arithmetic facts from our Ch13/Ch14 that sit on Turok/Boyle objects, recomputed: (a) the golden pair's power
# sums are the signed Lucas numbers (Ch13 §13.1.30); (b) the E8 Coxeter exponents split by the H4 fold exactly as
# they split in Q(sqrt5) (Ch13 §13.1.5 + §13.1.10; Boyle-Mygdalas fold exponents {1,11,19,29} | {7,13,17,23});
# (c) Blacker-Hartnoll's BTZ banner momentum at Delta = 2 reduces to 4 w^2 by the Gamma reflection formula and sums
# over the Brandt spectrum to 4 sigma_2 (Ch13 §13.1.25 pt 6, §13.1.28; receipt 165); (d) two cosmological numbers
# against theirs: Sum m_nu with one massless neutrino from PDG splittings vs our 0.06 eV (Ch12 §12.5.1), and
# r = 25/729 (Ch13 §13.5) against the BICEP/Keck 2021 and BK18+Planck+BAO bounds.  Numbers only.
from sage.all import *
from mpmath import mp, mpf, gamma, sinh, pi as mpi
K5 = QuadraticField(5, 'r5'); r5 = K5.gen(); phi = (1 + r5)/2
print("=== (a) golden pair power sums (1/phi)^k + (-phi)^k ===")
print("k  sum  (-1)^k L_k  Lucas L_k")
L = [2, 1]
for k in range(2, 9): L.append(L[-1] + L[-2])
for k in range(1, 9):
    s = (1/phi)**k + (-phi)**k
    print("%d  %3s  %3d  %3d" % (k, s, (-1)**k * L[k], L[k]))
print()
print("=== (b) E8 exponents: H4-fold parallel set vs splitting in Q(sqrt5) ===")
exps = [1, 7, 11, 13, 17, 19, 23, 29]; par = [1, 11, 19, 29]; perp = [7, 13, 17, 23]
print("m   m mod 5   kronecker(5,m)   fold")
for m in exps:
    print("%2d  %7d  %14s   %s" % (m, m % 5, (kronecker(5, m) if m > 1 else "(m=1)"), "parallel" if m in par else "perp"))
print("parallel = {m : m = ±1 mod 5} :", sorted(m for m in exps if m % 5 in (1, 4)) == par, "; perp = {m : m = ±2 mod 5} :", sorted(m for m in exps if m % 5 in (2, 3)) == perp)
print("sums: parallel", sum(par), "= 2h(E8) =", 60, "; perp", sum(perp), "; primes among parallel split (kronecker +1), among perp inert (-1):",
      all(kronecker(5, m) == 1 for m in par if m > 1) and all(kronecker(5, m) == -1 for m in perp))
print("inert prime exponents sum", sum(perp), "= |A5| = S*Z_A =", 5*12, "; split prime exponents sum", sum(m for m in par if m > 1))
print()
print("=== (c) Blacker-Hartnoll BTZ momentum at Delta = 2: |p_anti(w)|^2 = (4/pi^2)|Gamma(1+iw/2)|^4 * 4 sinh^2(pi w/2) vs 4 w^2 ===")
mp.dps = 30
B = BrandtModule(167).hecke_matrix(2); ev = [float(e) for e in matrix(RDF, B).eigenvalues()]
def p2(w):
    w = mpf(w); return (4/mpi**2) * abs(gamma(1 + 1j*w/2))**4 * 4*sinh(mpi*w/2)**2
mx = max(abs(p2(l) - 4*mpf(l)**2) for l in ev if abs(l) > 1e-12)
print("max |formula - 4w^2| over the 15 eigenvalues: %.3e" % float(mx))
print("sum_j 4 lambda_j^2 =", round(sum(4*l*l for l in ev), 9), "; 4*sigma_2 = 4*tr(B^2) =", 4*(B*B).trace(), "; sigma_1*sigma_2 =", B.trace()*(B*B).trace())
print("at w = sqrt2 (Ramanujan): 4w^2 =", 8, "= rank E8 ; Delta = 4 form w^2(4+w^2)^2/16 at sqrt2 =", QQ(2)*36/16, "= n_c^2/2")
print()
print("=== (d) two cosmological numbers against theirs ===")
dm21 = 7.53e-5; dm32 = 2.455e-3   # PDG 2024, eV^2 (NH: Delta m^2_32)
m2 = sqrt(dm21); m3 = sqrt(dm32 + dm21)
print("normal hierarchy, m1 = 0 exactly: m2 = %.5f, m3 = %.5f, Sum = %.4f eV" % (m2, m3, m2 + m3))
m1i = sqrt(dm32 - 0*0); m2i = sqrt(dm32 + dm21)   # IH with m3 = 0: m1^2 = |dm32|, m2^2 = |dm32| + dm21 (approx)
print("inverted hierarchy, m3 = 0 exactly: Sum = %.4f eV" % (m1i + m2i))
print("ours: Sum m_nu ~ 0.06 eV normal hierarchy (Ch12 §12.5.1); DESI 2024 bound < 0.072 eV (95%)")
print("theirs: one exactly massless, m_tot ~ 0.05 / 0.10 eV (PRL 2018 / Annals 2022)")
print("r = S^2/n_c^6 = 25/729 = %.4f (ours, Ch13 §13.5); theirs: no primordial long-wavelength gravitational waves" % (25/729))
print("current bounds: BICEP/Keck 2021 r_0.05 < 0.036 (95%); BK18+Planck+BAO r < 0.032 (95%); LiteBIRD target sigma_r ~ 0.001")
print("END 36")
