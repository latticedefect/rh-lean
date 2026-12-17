from sage.all import *
x = polygen(QQ,'x'); K = NumberField(x**2+x-1,'s'); s = K.gen()
def heckepow(lam,q,k):
    if k==0: return lam.parent()(1)
    a,b = lam.parent()(1), lam
    for _ in range(k-1):
        a,b = b, lam*b - q*a
    return b
print("k | Tr p_k(T2|orbit a) | Tr T2^k|a | (-1)^k L_k")
for k in range(0,13):
    tr_p = heckepow(s,2,k).trace()
    tr_pow = (s**k).trace()
    Lk = lucas_number2(k,1,-1)
    print(k, tr_p, tr_pow, (-1)**k*Lk)
# Frobenius on supersingular j at 167
p=167
F2 = GF(p**2,'z')
P = supersingular_j_polynomial(p) if False else None
from sage.schemes.elliptic_curves.ell_finite_field import supersingular_j_polynomial
ssp = supersingular_j_polynomial(p)
rts = ssp.change_ring(F2).roots(multiplicities=False)
# also j=0,1728 may be supersingular: count
js = set(rts)
for j0 in [F2(0),F2(1728)]:
    if EllipticCurve(j=j0).is_supersingular(): js.add(j0)
js = list(js)
print("number of ss j:", len(js))
fixed = [j for j in js if j**p == j]
print("F_p-rational ss j:", len(fixed), " h(-167)=", QuadraticField(-167).class_number())
print("j=0 ss:", EllipticCurve(j=F2(0)).is_supersingular(), " j=1728 ss:", EllipticCurve(j=F2(1728)).is_supersingular())
# Banach fixed point delta=0
B = BrandtModule(167); T2 = B.hecke_matrix(2)
ev = [e for e in T2.change_ring(QQ).charpoly().roots(RealField(100), multiplicities=True)]
evs = sum([[r]*m for r,m in ev],[])
print("num eigenvalues:", len(evs))
RF = RealField(100)
f = lambda b: 137 + sum(l/(b-l) for l in evs)
b = RF(137)
for i in range(6):
    b = f(b); print("iter",i+1, b)
fp = -sum(l/(b-l)**2 for l in evs)
print("f'(beta*) =", fp, " 1/phi =", (1/golden_ratio).n())
eta_b = arccosh(b/(2*sqrt(RF(2))))
eta_2 = log(RF(2))/2
lphi = log(golden_ratio.n(100))
print("eta_beta =", eta_b, " eta_2 =", eta_2, " eta_beta/log(phi) =", eta_b/lphi, " (eta_beta-eta_2)/log phi=", (eta_b-eta_2)/lphi)
print("CODATA alpha^-1 = 137.035999177; gap to delta=0 fixed point:", RF(137.035999177)-b)
# C4/C3
C3 = RF('1.181241456587200272500358234360988716')
C4 = RF('-1.91224576492644317104840794522')
print("C4/C3 =", C4/C3, " -phi =", -golden_ratio.n(100), " rel dev =", (C4/C3+golden_ratio.n(100))/golden_ratio.n(100))
print("-3*C4 =", -3*C4, " +2/13 =", -3*C4+RF(2)/13)
print("17101 =", factor(17101))
