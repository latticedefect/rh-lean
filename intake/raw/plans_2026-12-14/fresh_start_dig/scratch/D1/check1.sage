from sage.all import *
R = PolynomialRing(ZZ,'T'); T = R.gen()
B = BrandtModule(167)
T2 = B.hecke_matrix(2)
cp = T2.charpoly('T')
print("charpoly factors:", cp.factor())
Qb = [f for f,e in cp.factor() if f.degree()==12][0]
Qb = R(Qb)
print("Qb:", Qb)
print("Qb(1),Qb(2),Qb(3),Qb(-1):", Qb(1), Qb(2), Qb(3), Qb(-1))
print("det(3-T2|cusp) = 11*Qb(3) =", 11*Qb(3), factor(11*Qb(3)))
# newforms and AL signs
S = CuspForms(Gamma0(167),2)
for f in Newforms(167, names='a'):
    K = f.hecke_eigenvalue_field()
    print("newform deg", K.degree(), "a_2 minpoly", f[2].minpoly() if K.degree()>1 else f[2], "a_167 =", f[167])
# Eichler weights: automorphism orders of supersingular curves
Fp = GF(167**2,'z')
js = [j for j in supersingular_j_polynomial(167).roots(multiplicities=False)] if False else None
print("Eichler mass check: (p-1)/24 =", QQ(166)/24)
# Hecke harmonics on orbit a, vs Lucas
x = polygen(QQ,'x'); K.<s> = NumberField(x**2+x-1)
def heckepow(lam,q,k):
    a,b = 1, lam
    if k==0: return 1
    for _ in range(k-1):
        a,b = b, lam*b - q*a
    return b
print("k, Tr p_k(T2|a), Tr T2^k|a, (-1)^k L_k")
L = lambda k: lucas_number2(k,1,-1)
for k in range(0,13):
    tr_p = (heckepow(s,2,k)).trace()
    tr_pow = (s**k).trace()
    print(k, tr_p, tr_pow, (-1)**k*L(k))
