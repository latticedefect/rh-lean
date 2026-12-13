# weinberg_walk: is sin^2(theta_W) a walk count on a class graph, running with dimension (Tom, 2026-12-13)?
# Rules fixed before the run, for a class graph A with h classes, degree N, closed 3-hop walks Tr(A^3):
#   R1 (the thesis, Ch7 s7.6.2):  Tr(A^3) / (3 * 7^2)
#   R2 (return chance):           Tr(A^3) / (h * N^3)
#   R3 (matter share):            (Tr(A^3) - N^3) / Tr(A^3)
# Families: the genus of even unimodular lattices at p = 2 (rank 8: [[135]]; rank 16: the record's nbr16Two
# [[14670, 18225], [12870, 20025]]); the quaternion class graphs B_2(N), q = 2, primes 3 <= N < 400.
from collections import Counter
def rules(A, N):
    t3 = (A**3).trace(); h = A.nrows()
    return t3, QQ(t3)/147, QQ(t3)/(h*N**3), (QQ(t3 - N**3)/t3 if t3 != 0 else 0)
print("== genus family at p = 2")
A16 = matrix(ZZ, [[14670, 18225], [12870, 20025]])
assert sorted(r for r, _ in A16.charpoly().roots()) == [1800, 32895]
for name, A, N in [("rank 8", matrix(ZZ, [[135]]), 135), ("rank 16", A16, 32895)]:
    t3, r1, r2, r3 = rules(A, N)
    print(f"{name}: Tr(A^3) = {t3}  R1 = {float(r1):.6g}  R2 = {float(r2):.6f}  R3 = {float(r3):.6g}")
print("== class graphs B_2(N), primes 3 <= N < 400")
c = Counter(); lv = {}
for N in prime_range(3, 400):
    t3 = int((BrandtModule(N).hecke_matrix(2)**3).trace())
    c[t3] += 1; lv.setdefault(t3, []).append(N)
print(f"levels: {sum(c.values())}  distinct Tr(B^3): {len(c)}")
for v in sorted(c):
    print(f"  Tr(B^3) = {v:3d}: {c[v]:2d} levels, R1 = {float(v/147):.4f}, e.g. {lv[v][:6]}")
print("levels with R1 within 0.0001 of 0.23122:", [N for v in c for N in lv[v] if abs(float(v/147) - 0.23122) <= 0.0001])
