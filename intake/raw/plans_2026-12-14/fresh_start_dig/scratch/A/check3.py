from sage.all import *
# functionals on c = (c1..c8), g(x) = sum c_k x^k (as read from notes 17 l.61-69, 20 l.74-79)
rows = []
rows.append([1]*8)                                   # g(1)
rows.append([(-1)**k for k in range(1,9)])           # g(-1)
rows.append([k for k in range(1,9)])                 # g'(1)
rows.append([k*(-1)**(k-1) for k in range(1,9)])     # g'(-1)
I = QQbar(I) if False else None
rows.append([ (ZZ(1) if k%4==0 else (-1 if k%4==2 else 0)) for k in range(1,9)])  # Re g(i)
rows.append([ (1 if k%4==1 else (-1 if k%4==3 else 0)) for k in range(1,9)])      # Im g(i)
rows.append([1 if k%3==1 else 0 for k in range(1,9)])  # sum over k = 1 mod 3
rows.append([1 if k%3==2 else 0 for k in range(1,9)])  # sum over k = 2 mod 3
A = matrix(ZZ, rows)
rhs = vector(ZZ, [32,122,243,-625,-145,-147,28,-125])
print("det A =", A.det())
c = A.solve_right(rhs); print("solution c =", c, " integral:", all(x in ZZ for x in c))
delta = sum(QQ(c[k])/240**(k+1) for k in range(8)); print("delta =", RealField(80)(delta))
B = BrandtModule(167).hecke_matrix(2).change_ring(RealField(120))
evs = [e for e in B.charpoly().roots(RealField(120), multiplicities=False)]
print("n roots", len(evs))
R = RealField(120)
b = R(137)
for _ in range(60):
    b = 137 + R(delta) + sum(l/(b-l) for l in evs)
print("fixed point with delta:", b)
print("Tr B, Tr B^3:", B.trace(), (B**3).trace())
