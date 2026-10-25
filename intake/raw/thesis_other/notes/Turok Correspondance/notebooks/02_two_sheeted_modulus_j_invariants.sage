"""Boyle-Turok two-sheeted scale factor a(eta) = alpha sn(beta eta, m) (2109.06204 eqs. 5-7): the Jacobi
parameter m solves (1+m)^2/m = x, x = (3 kappa)^2/(lambda r). The curve y^2 = (1-x^2)(1-m x^2) has
j = 256(1-m+m^2)^3/(m^2(1-m)^2). Tabulate j(x) exactly, reduce mod 167, and compare with the 15
supersingular j-invariants at 167 (thesis receipt 05_brandt_hamiltonian/sage/02_supersingular_j_invariants.sage;
BrandtModule(167)). Also the constants C, D of 2201.07279 eq. (5) as Gamma(1/4)^2 periods. 2026-09-03."""
def j_of_m(m): return 256*(1 - m + m^2)^3/(m^2*(1 - m)^2)
p = 167
F = GF(p)
F2 = GF(p^2, 'a')
ss_full = [j for j in F2 if EllipticCurve_from_j(j).is_supersingular()]   # receipt method: E.is_supersingular()
ss_list = [j for j in ss_full if j in F]                                 # the F_p-rational ones (Deuring count)
print("supersingular j over F_{p^2}: count =", len(ss_full), "; F_p-rational:", sorted(F(j) for j in ss_list), " count =", len(ss_list), "(= tr W_167 = h(-167) = 11)")
print('BrandtModule(167) dimension =', BrandtModule(p).dimension())
print("1728 mod 167 =", F(1728), "supersingular:", F2(F(1728)) in ss_full, " | 0 supersingular:", F2(0) in ss_full)
print()
print("x = (3k)^2/(lambda r) | m (exact) | j(m) exact | j mod 167 | supersingular at 167?")
K.<s5> = QuadraticField(5); phi = (1 + s5)/2
for x in [0, 1, 2, 3, 4, 5, 9, 16]:
    R.<t> = PolynomialRing(QQbar)
    for m in (t^2 + (2 - x)*t + 1).roots(multiplicities=False):
        if m == 1:
            print(f"  {x:3d} | m = 1 (double root) | degenerate: their ESU boundary r = r_s = 9k^2/(4 lambda)"); break
        j = j_of_m(m)
        try:
            jq = QQ(j); jm = F(jq); flag = F2(jm) in ss_full
            print(f"  {x:3d} | m = {m} | j = {jq} | {jm} | {flag}")
        except (TypeError, ValueError):
            print(f"  {x:3d} | m = {m} | j = {j} (not rational)")
print()
print("x = 5 roots in Q(sqrt5): m = phi^2 =", phi^2, "and 1/phi^2 =", 1/phi^2, "; j(phi^2) =", j_of_m(phi^2))
print()
print("periods: K(m=-1) =", elliptic_kc(-1).n(30), "  Gamma(1/4)^2/(4 sqrt(2 pi)) =", (gamma(1/4)^2/(4*sqrt(2*pi))).n(30))
print("K(1/2) =", elliptic_kc(1/2).n(30), " Gamma(1/4)^2/(4 sqrt pi) =", (gamma(1/4)^2/(4*sqrt(pi))).n(30), " ratio =", (elliptic_kc(1/2)/elliptic_kc(-1)).n(30))
print("their C = 8K(1/2)/sqrt3 =", (8*elliptic_kc(1/2)/sqrt(3)).n(30), " D = 2^(1/4) Gamma(1/4)^2/(3^(3/4) pi) =", (2^(1/4)*gamma(1/4)^2/(3^(3/4)*pi)).n(30))
