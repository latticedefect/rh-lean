from sage.all import *
B = BrandtModule(167,1)
T2 = B.hecke_matrix(2)
P = T2.charpoly(); print("charpoly factors:", P.factor())
# Hecke harmonic traces T_{2^k}
for k in [1,2,3,4,5,6]:
    print("Tr T_2^%d"%k, B.hecke_matrix(2**k).trace())
p = [identity_matrix(QQ,15), T2]
for k in range(2,7): p.append(T2*p[-1]-2*p[-2])
print("Tr p_k:", [p[k].trace() for k in range(7)])
print("NB walk Tr(p6-p4) =", (p[6]-p[4]).trace())
print("Tr B^k:", [(T2**k).trace() for k in range(1,9)])
print("det B =", T2.det())
# fixed point
ev = [e for e in T2.change_ring(RDF).eigenvalues()]
f = lambda x: 137 + sum(l/(x-l) for l in ev)
x = RDF(137)
for i in range(60): x = f(x)
print("fixed point (no digits):", x, " f(137)-137:", f(RDF(137))-137)
print("CODATA 2018 137.035999084, gap:", 137.035999084 - x)
