from sage.all import *
# 163: Ramanujan circle
B = BrandtModule(163).hecke_matrix(2)
ev = sorted([abs(x) for x in B.change_ring(RDF).eigenvalues()])
print("163 dim", B.nrows(), "charpoly factor degs", [f.degree() for f,_ in B.charpoly().factor()], "max cusp |ev|", ev[-2], "<= 2sqrt2", ev[-2] <= 2*sqrt(2.0))
u = polygen(QQ,'u')
f = (identity_matrix(QQ,B.nrows()) - B*u + 2*u**2*identity_matrix(QQ,B.nrows())).det()
rts = f.roots(CDF, multiplicities=False)
from collections import Counter
print("163 Ihara-factor root moduli:", Counter([round(abs(r),6) for r in rts]))
B7 = BrandtModule(167).hecke_matrix(2)
f7 = (identity_matrix(QQ,15) - B7*u + 2*u**2*identity_matrix(QQ,15)).det()
print("167 Ihara-factor root moduli:", Counter([round(abs(r),6) for r in f7.roots(CDF, multiplicities=False)]))
# E8 roots design values
roots=[]
import itertools
for i in range(8):
    for j in range(i+1,8):
        for s1 in (1,-1):
            for s2 in (1,-1):
                v=[0]*8; v[i]=s1; v[j]=s2; roots.append(vector(QQ,v))
for signs in itertools.product((1,-1),repeat=8):
    if signs.count(-1)%2==0: roots.append(vector(QQ,[QQ(s)/2 for s in signs]))
a=roots[0]
for k in (2,3,4):
    M=sum((a*b)**(2*k) for b in roots)
    # design value: 240 * |a|^{2k}|b|^{2k} * E[(u.x)^{2k}] on S^7, E = (2k-1)!!/(8*10*...*(8+2k-2))
    E = prod(range(1,2*k,2))/prod(range(8,8+2*k,2))
    print("E8 root moment deg",2*k,": actual",M," 2k-design value",240*2**(2*k)*E)
