# Quick test: the Frobenius angles of y^2 = x^5 + 2x + 1 over F_3 (rational multiples of pi?). Run: sage ff_angles.sage
q = 3
P.<x> = GF(q)[]
C = HyperellipticCurve(x^5 + 2*x + 1)
Lp = C.frobenius_polynomial()
print("Frobenius polynomial:", Lp)
for a in Lp.change_ring(QQbar).roots(multiplicities=False):
    th = float(arg(CC(a)) / pi)
    k = next((k for k in range(1, 61) if abs(a^k - q^(k/2)) < 1e-9 * q^(k/2)), None)
    print(f"  alpha = {CC(a)}: angle/pi = {th:.6f}, least k <= 60 with alpha^k = q^(k/2) (rational angle): {k}")
t = polygen(QQ, "t")
print("real Frobenius T = Fr + Ver satisfies", t^2 + Lp[3]*t + (Lp[2] - 2*q), "discriminant", Lp[3]^2 - 4*(Lp[2] - 2*q), "; roots", [r.n(digits=12) for r in (t^2 + Lp[3]*t + (Lp[2] - 2*q)).roots(RR, multiplicities=False)], "; -phi^2, -phi^-2 =", (-golden_ratio^2).n(digits=12), (-golden_ratio^-2).n(digits=12))
print("supersingular (p-rank 0)?", C.frobenius_polynomial().coefficients(sparse=False)[3] % q == 0 and C.frobenius_polynomial().coefficients(sparse=False)[2] % q == 0)
