from sage.all import *
import math
B = BrandtModule(167).hecke_matrix(2)
eigs = [float(e) for e in B.change_ring(RDF).eigenvalues()]
q = 2
def smode(lam, m):
    s0, s1 = 2.0, lam
    if m == 0: return s0
    for _ in range(2, m+1):
        s0, s1 = s1, lam*s1 - q*s0
    return s1
print("target table N_m = [4, -10, 10, -2, 24, 68, 144, 158]")
print("m |  s_m=sum flip-power  |  Tr(B^m)")
for m in range(1, 9):
    sm = sum(smode(l, m) for l in eigs)
    trBm = sum(l**m for l in eigs)
    print(f"{m} | {sm:+12.2f} | {trBm:+12.2f}")
