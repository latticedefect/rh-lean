import sys
K.<r5> = QuadraticField(5); phi = (1 + r5)/2
P3.<d, x, s> = PolynomialRing(K); F = P3.fraction_field()
emb = [e for e in K.embeddings(RealField(100)) if e(r5) > 0][0]
def E(al, cM, c):
    b = QQ(1)/8; ell = 4*(QQ(11)/12 - s); lx = (1 - ell - b)/2; h = 1 + ell - lx
    C0 = -1 + lx/2 - b/12 + h; cd = (3 - 4*lx - 2*b)/2
    a1 = 1 - 2*cM*x; s1 = 2 - 4*c*x; D = a1 + s1; P = a1*s1; J = (al - d)*D + d*P
    return F(C0 + cd*d + ell*x*d) - F(h)*(d - F((al - d)*d*P)/F(2*J))
which = sys.argv[1]; target = QQ(0) if sys.argv[2] == "0" else -QQ(49)/440640
al, cM, c = {"openai": (QQ(5)/6, QQ(1)/2, QQ(2)/9), "golden": (phi/2, 1/phi, QQ(2)/9)}[which]
Ex = E(al, cM, c)
N1 = (Ex - target).numerator(); N2 = Ex.derivative(d).numerator(); N3 = Ex.derivative(x).numerator()
# eliminate x first, then d
A = N1.resultant(N3, x); B = N2.resultant(N3, x)
G = gcd(A, B); A //= G; B //= G
res = A.resultant(B, d).univariate_polynomial()
print(which, "margin", sys.argv[2], ": eliminant degree", res.degree())
for f, _ in res.factor():
    for rt in f.change_ring(emb).roots(multiplicities=False):
        if 0.86 < rt < 0.88:
            # recover (d, x) at this s and keep only interior points of the region
            print(f"  candidate sigma0* = {rt:.15f}   factor degree {f.degree()} over Q(sqrt5): {f if f.degree() <= 2 else '(degree ' + str(f.degree()) + ')'}")
for f, _ in res.factor():
    rts = [rt for rt in f.change_ring(emb).roots(multiplicities=False) if abs(rt - 0.873993452207) < 1e-9]
    if rts:
        print("BINDING FACTOR:", f)
        L.<t> = K.extension(f.change_variable_name('t'))
        print("  absolute degree over Q:", L.absolute_degree(), "| Galois-closure check skipped")
        print("  minimal polynomial over Q:", L.absolute_polynomial())
