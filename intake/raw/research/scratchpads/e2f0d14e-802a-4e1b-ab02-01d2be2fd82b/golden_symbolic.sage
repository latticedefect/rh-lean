# Exact (Q(sqrt5)) endpoint certificate with OpenAI's row count in closed form.
# Row count (Prop. detector-counts):  R = 1 - d + (al - d) d P / (2 J),  J = (al - d) D + d P,  for d < al
#   D_x = a1 + s1,  P_x = a1 s1,  a1 = 1 - 2 cM x  (inverse),  s1 = 2 - 4 c x  (plain)
# Exponent (Endpoint.balancedExponent, general geometry, b = 1/8):
#   E = C0 + cd d + ell x d - h (1 - R)
K.<r5> = QuadraticField(5); phi = (1 + r5)/2
P2.<d, x, s> = PolynomialRing(K)
F = P2.fraction_field()
def geometry(s):
    b = QQ(1)/8; ell = 4*(QQ(11)/12 - s); lx = (1 - ell - b)/2; h = 1 + ell - lx
    return ell, h, -1 + lx/2 - b/12 + h, (3 - 4*lx - 2*b)/2
def E(al, cM, c):
    ell, h, C0, cd = geometry(s)
    a1 = 1 - 2*cM*x; s1 = 2 - 4*c*x; D = a1 + s1; P = a1*s1
    J = (al - d)*D + d*P
    R = 1 - d + F((al - d)*d*P) / F(2*J)
    return F(C0 + cd*d + ell*x*d) - F(h)*(1 - R)
target = -QQ(49)/440640
inputs = {"OpenAI (5/6, 1/2, 2/9)": (QQ(5)/6, QQ(1)/2, QQ(2)/9),
          "golden (phi/2, 1/phi, 2/9)": (phi/2, 1/phi, QQ(2)/9)}
emb = K.embeddings(RealField(60))[1] if K.embeddings(RealField(60))[1](r5) > 0 else K.embeddings(RealField(60))[0]
for name, (al, cM, c) in inputs.items():
    Ex = E(al, cM, c)
    print("==", name)
    for xv, lab in [(0, "x = 0 front"), (QQ(1)/2, "x = 1/2 front")]:
        Ef = Ex.subs(x=xv)
        num = (Ef - target).numerator(); dnum = Ef.derivative(d).numerator()
        res = num.resultant(dnum, d)          # polynomial in s only: boundary where max_d E = target
        Rs = PolynomialRing(K, 's')(res.polynomial(s).change_ring(K)) if False else res
        uni = res.univariate_polynomial()
        facs = uni.factor()
        cands = []
        for f, _ in facs:
            fr = f.change_ring(emb)
            for rt in fr.roots(multiplicities=False):
                if 0.84 < rt < 0.88: cands.append((rt, f))
        for rt, f in cands:
            # the critical delta at this s, must lie in (1/50, al)
            g = dnum.subs(x=xv, s=0).parent()
            dd = [z for z in dnum.subs(s=rt.exact_rational() if hasattr(rt,'exact_rational') else QQ(rt)).univariate_polynomial().change_ring(emb).roots(multiplicities=False)]
            print(f"  {lab}: sigma0* = {rt:.12f}   min poly degree {f.degree()} over Q(sqrt5);  critical deltas ~ {[round(float(z),4) for z in dd if 0.02 < z < float(emb(al))]}")
