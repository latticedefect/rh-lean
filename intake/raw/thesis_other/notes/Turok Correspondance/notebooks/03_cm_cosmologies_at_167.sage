"""For each class-number-one CM j-invariant j_D: reduce mod 167, test supersingularity (receipt method), and solve
j(m) = j_D for the Jacobi parameter m of the Boyle-Turok two-sheeted scale factor a = alpha sn(beta eta, m)
(2109.06204 eq. 5-6), giving the cosmological parameter x = (1+m)^2/m = (3 kappa)^2/(lambda r) at which their
universe's curve is that CM curve. Also the Brandt weights w_i = |Aut(E_i)|/2 by vertex index from
BrandtModule(167).hecke_matrix(2) via B_ij w_j = B_ji w_i (thesis §5.1.6). 2026-09-03."""
p = 167
F = GF(p); F2 = GF(p^2, 'a')
ss_full = [j for j in F2 if EllipticCurve_from_j(j).is_supersingular()]
print("supersingular at 167:", len(ss_full), "curves; F_p-rational:", sorted(F(j) for j in ss_full if j in F))
B = BrandtModule(p).hecke_matrix(2)
n = B.nrows(); w = [None]*n; w[1] = 1
# propagate weights along edges: w_j = w_i * B[j,i]/B[i,j]
changed = True
while changed:
    changed = False
    for i in range(n):
        for j in range(n):
            if B[i,j] != 0 and w[i] is not None and w[j] is None:
                w[j] = w[i]*B[j,i]/B[i,j]; changed = True
print("Brandt weights w_i by vertex index:", w, " (sum =", sum(w), ")")
print("vertices with w = 2 (j = 1728):", [i for i in range(n) if w[i] == 2], "; w = 3 (j = 0):", [i for i in range(n) if w[i] == 3])
print()
cm = {-3: 0, -4: 1728, -7: -3375, -8: 8000, -11: -32768, -12: 54000, -16: 287496, -19: -884736,
      -27: -12288000, -28: 16581375, -43: -884736000, -67: -147197952000, -163: -262537412640768000}
R.<m> = PolynomialRing(QQbar)
print("D | j_D | j_D mod 167 | supersingular at 167 | Kronecker (D/167) | real x = (3k)^2/(lambda r) with j(m(x)) = j_D")
for D, jD in cm.items():
    jm = F(jD); ssq = F2(jm) in ss_full
    poly = 256*(1 - m + m^2)^3 - jD*m^2*(1 - m)^2
    xs = set()
    for r in poly.roots(multiplicities=False):
        x = (1 + r)^2/r
        if x.imag() == 0:
            xs.add(x.real())
    xs = sorted(xs)
    xs_str = ", ".join(f"{float(x):.6f}" for x in xs) if xs else "none real"
    print(f"{D:5d} | {jD:>22d} | {int(jm):3d} | {str(ssq):5s} | {kronecker(D, p):2d} | {xs_str}")
print()
print("x = 4 is their Einstein-static boundary r = r_s; x < 4 'close to flat', x > 4 'far from flat' (2109.06204 table).")

# --- closed form: with x = (1+m)^2/m one has 1 - m + m^2 = (x-3) m and (1-m)^2 = (x-4) m, hence
#     j = 256 (x-3)^3 / (x-4).  Verify symbolically and list the exact x for each CM j_D.
S.<mm, xx> = PolynomialRing(QQ)
lhs = 256*(1 - mm + mm^2)^3 * (xx - 4)*mm                    # j(m) * m^2 (1-m)^2 * ((x-4) m) / (m^2 (1-m)^2) ...
print()
print("closed form check: 256(1-m+m^2)^3/(m^2(1-m)^2) - 256(x-3)^3/(x-4) on the relation (1+m)^2 = x m:")
I = S.ideal([(1 + mm)^2 - xx*mm])
num = 256*(1 - mm + mm^2)^3*(xx - 4) - 256*(xx - 3)^3*mm^2*(1 - mm)^2
print("  numerator reduces mod ((1+m)^2 - x m) to:", num.reduce(I.groebner_basis()))
T.<x> = PolynomialRing(QQ)
print()
print("exact cosmological parameters x with j(x) = j_D  (roots of 256(x-3)^3 - j_D (x-4); sum of roots = 9 always):")
for D, jD in cm.items():
    cub = 256*(x - 3)^3 - jD*(x - 4)
    fac = cub.factor()
    rts = cub.roots(QQbar, multiplicities=False)
    real_rts = sorted([r for r in rts if r.imag() == 0], key=lambda r: r.real())
    print(f"  D = {D:4d}: {fac}   real roots: {[str(r) for r in real_rts]}")
print("  j = 0 at x = 3;  j = 1728 at x = 0 and x = 9/2 (double);  pole at x = 4 (their ESU r = r_s).")
