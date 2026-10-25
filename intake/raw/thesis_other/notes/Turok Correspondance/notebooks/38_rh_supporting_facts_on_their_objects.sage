# 38_rh_supporting_facts_on_their_objects.sage  (2026-09-04)
# Results from our RH-supporting work (Ch14 draft_photon_conservation_argument.md §5; Ch13 §13.1.14b, §13.1.16;
# Ch14 §14.11.3) that stand on their own and sit on Turok/Boyle objects, recomputed:
# (a) the Ihara log-derivative at the critical radius u = 1/sqrt q is eigenvalue-independent, = sqrt q, for every
#     cuspidal mode (LD identity; scripts 86-88) and the critical radius is the unique such radius;
# (b) the cuspidal spectrum's sign balance per level (Krein balance): (#cusp > 0, #cusp < 0) with the photon as the index;
# (c) the wild sector splits 4 + 8 at |lambda| = q = 2 (the spin-factor light cone; scripts 41, 82);
# (d) Gamma_0(p) has no elliptic points at every framework level with p = 11 mod 12 (nu_2 = nu_3 = 0), so the elliptic
#     term of the Selberg trace formula vanishes there (Ch13 §13.1.16) -- the same congruence that makes both CM cells
#     supersingular; genus of X_0(p) at the seven levels (TWY applies for genus >= 2).  Numbers only.
from sage.all import *
q = 2; sq = sqrt(2.0)
print("=== (a) LD identity: d/du log(1 - lambda u + q u^2) at u = 1/sqrt q, per cuspidal eigenvalue ===")
B = BrandtModule(167).hecke_matrix(2); ev = sorted([float(e.real()) for e in matrix(CDF, B).eigenvalues()], reverse=True)
LD = lambda lam, u: (-lam + 2*q*u)/(1 - lam*u + q*u*u)
vals = [LD(l, 1/sq) for l in ev[1:]]
print("cuspidal LD at u = 1/sqrt2: min %.12f max %.12f ; sqrt2 = %.12f" % (min(vals), max(vals), sq))
print("photon (lambda = 3) LD at 1/sqrt2: %.6f (not sqrt2: the photon is off the circle)" % LD(3.0, 1/sq))
import numpy as np
for r in [0.5, 1/sq, 0.9]:
    v = [LD(l, r) for l in ev[1:]]; print("  radius %.4f : spread of LD over cuspidal modes = %.3e" % (r, max(v) - min(v)))
print("d LD / d lambda = (q r^2 - 1)/(1 - lambda r + q r^2)^2 vanishes iff r = 1/sqrt q: numerator at r = 1/sqrt2 =", 2*(1/sq)**2 - 1)
print()
print("=== (b) sign balance of the cuspidal spectrum at four levels (photon excluded) ===")
for p in [167, 197, 263, 349]:
    B = BrandtModule(p).hecke_matrix(2); ev = sorted([float(e.real()) for e in matrix(CDF, B).eigenvalues()], reverse=True)
    cusp = ev[1:]; npos = sum(1 for e in cusp if e > 1e-9); nneg = sum(1 for e in cusp if e < -1e-9)
    print("p = %3d : cuspidal (+, -) = (%d, %d) ; with photon (%d, %d) ; index %+d ; balanced: %s" % (p, npos, nneg, npos+1, nneg, npos+1-nneg, npos == nneg))
print()
print("=== (c) wild sector at 167 split at |lambda| = q = 2 ===")
B = BrandtModule(167).hecke_matrix(2); ev = sorted([float(e.real()) for e in matrix(CDF, B).eigenvalues()], reverse=True)
phi = (1+sqrt(5.0))/2; ob = [e for e in ev if abs(e-3) > 1e-9 and abs(e-(phi-1)) > 1e-6 and abs(e+phi) > 1e-6]
above = [round(e,4) for e in ob if abs(e) > 2]; below = [round(e,4) for e in ob if abs(e) < 2]
print("|lambda| > 2:", above, "count", len(above), "= sigma_1 ; |lambda| < 2: count", len(below), "= rank E8 ; none on the threshold:", all(abs(abs(e)-2) > 1e-9 for e in ob))
print("Ihara discriminant lambda^2 - 4q < 0 for all 14 cuspidal (on the circle):", all(e*e - 8 < 0 for e in ev[1:]), "; photon 9 - 8 = +1 (off)")
print()
print("=== (d) elliptic points of Gamma_0(p) and genus of X_0(p) at the seven levels ===")
print("%5s %8s %4s %4s %6s %14s" % ("p", "p mod 12", "nu2", "nu3", "genus", "both CM cells"))
for p in [23, 67, 107, 167, 197, 263, 349]:
    G = Gamma0(p); print("%5d %8d %4d %4d %6d %14s" % (p, p % 12, G.nu2(), G.nu3(), G.genus(), (kronecker(-1, p) == -1 and kronecker(-3, p) == -1)))
print("nu2 = 0 iff (-1/p) = -1 iff p = 3 mod 4 ; nu3 = 0 iff (-3/p) = -1 iff p = 2 mod 3 ; both iff p = 11 mod 12")
print("END 38")
