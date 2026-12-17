from sage.all import *
# 1. Heegner-discriminant "167-only" set vs Legendre symbols
for p in [167,163]:
    print(p, "QR m<=15:", [m for m in range(1,16) if kronecker(m,p)==1], " NQR:", [m for m in range(1,16) if kronecker(m,p)==-1])
print("h(-167) =", QuadraticField(-167,'a').class_number())
# 2. Tree radial function f(r)=q^{r(sigma-1/2)}: eigenvalue of adjacency on (q+1)-regular tree for r>=1
q=2
var('sig')
s = QQ(1)/2 - sig   # f = q^{-r s}
lam = q**s + q**(1-s)
for sv in [0, QQ(1)/4, QQ(1)/2, QQ(3)/4, 1]:
    print("sigma=",sv," eigenvalue lambda =", lam.subs(sig=sv), "=", n(lam.subs(sig=sv)), "(vacuum q+1=3, Ramanujan edge 2sqrt2=%.4f)"%n(2*sqrt(2)))
# 3. PF operator L = th^4(th-1) - 256 z (4th+1)(4th+2)(4th+3): leading symbol in th
R = PolynomialRing(QQ,'z'); z=R.gen()
S = PolynomialRing(R,'th'); th=S.gen()
L = th**4*(th-1) - 256*z*(4*th+1)*(4*th+2)*(4*th+3)
print("C4 PF operator, coefficient of th^5:", L.coefficients(sparse=False)[-1], " (so no finite singular point besides z=0)")
print("16384 =", factor(16384), "= 256*64 =", 256*4**3, " = d^d * d^(d-1) with d=4")
print("c2(C4) = 256*5*6*7/2^4 =", 256*5*6*7/2**4, factor(3360))
print("c2(C5) = 6^6*7*8*9*10*11/2^8 =", 6**6*7*8*9*10*11/2**8, factor(10103940))
# 4. Tr T_{2^k} on M_2(Gamma0(167)) vs claims NB3=18, NB4=38, NB6=144
M = ModularForms(Gamma0(167),2)
for k in [1,2,3,4,5,6]:
    T = M.hecke_matrix(2**k)
    print("k=%d Tr T_%d = %d (vacuum sigma=%d, cusp=%d)"%(k,2**k,T.trace(),sigma(2**k),T.trace()-sigma(2**k)))
# Non-backtracking closed walks via Satake: N_k = sum_lambda (a^k+b^k) - (q-1)*(mass)*(1+(-1)^k)?  report both unweighted (n=15) and the trace parts
B = BrandtModule(167).hecke_matrix(2)
x = polygen(QQ)
ev = B.charpoly().roots(QQbar)
def powsum(k):
    tot=0
    for lam,mult in ev:
        a,b = (lam+sqrt(QQbar(lam**2-8)))/2, (lam-sqrt(QQbar(lam**2-8)))/2
        tot += mult*(a**k+b**k)
    return tot
for k in [3,4,6]:
    ps = powsum(k)
    print("k=%d Satake power sum = %s ; minus n*(1+(-1)^k)/2*(q-1) with n=15: %s"%(k, n(ps.real(),30), n(ps.real()-15*(1+(-1)**k)/2,30)))
# 5. C4/C3 vs phi
C3 = RealField(60)('1.181241456587200')
C4 = RealField(60)('-1.912245764926445')
phi=(1+sqrt(RealField(60)(5)))/2
print("C4/C3 =", C4/C3, " /(-phi) - 1 =", (C4/C3)/(-phi)-1)
