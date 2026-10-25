# 08_hecke_frequencies_q2_to_q13.sage  (2026-09-03)
# The other Hecke operators on the level-167 Brandt module: T_q for
# q in {2, 3, 5, 7, 11, 13}.  Re-verifies, on the operator, the numbers the
# thesis quotes for the four-force Hecke table (Ch9 §9.1.2c-d, Ch4 §4.5.2c
# Weyl-Ricci, Ch11 §11.6.8b profile): commutation [T_q, T_2] = [T_q, U] = 0;
# charpoly factorisation over Z and the orbit-a factor at each q; the golden
# eigenform's coefficient a_q(f_6) in Q(sqrt5) and its field norm; Hashimoto
# discriminant Tr(a_q)^2 - 4q on the orbit-a block; the gap (sqrt q - 1)^2 and
# the actual gap (q+1) - max|cuspidal|; Weyl (q^2 - 3q + 1), Ricci Norm(a_q),
# R(q); Krein signature (n+, n-) of T_q; trace of T_q.  Numbers only.
from sage.all import *

p = 167
B = BrandtModule(p)
T2 = B.hecke_matrix(2); U = B.hecke_matrix(p); n = T2.nrows()
I = identity_matrix(QQ, n)
x = polygen(QQ, 'x')
K = QuadraticField(5, 'r5'); r5 = K.gen(); phi = (1 + r5)/2
# the golden eigenvector: kernel of T2^2 + T2 - I restricted to the T2-eigenvalue 1/phi
V = (T2*T2 + T2 - I).right_kernel()                    # 2-dim orbit-a space
T2K = T2.change_ring(K)
v6 = (T2K - (phi - 1)*identity_matrix(K, n)).right_kernel().basis()[0]   # eigenvalue 1/phi = phi - 1
print("orbit-a space dim:", V.dimension(), " golden eigenvector for T2 = 1/phi found:", T2K*v6 == (phi-1)*v6)
print()
print("q | [Tq,T2]=0 | [Tq,U]=0 | tr Tq | charpoly factors (degrees) | orbit-a factor | a_q(f6) | Norm(a_q) | Hashimoto |Tr^2-4q| | gap (sqrt q-1)^2 | actual (q+1)-max|cusp| | Weyl q^2-3q+1 | R(q)=Weyl+Norm | Krein (n+,n-)")
for q in [2, 3, 5, 7, 11, 13]:
    Tq = B.hecke_matrix(q)
    cp = Tq.charpoly(x)
    fac = cp.factor()
    degs = sorted([f.degree() for f, e in fac for _ in range(e)])
    TqK = Tq.change_ring(K)
    w = TqK*v6
    aq = (w[0]/v6[0]) if v6[0] != 0 else None
    for i in range(n):
        if v6[i] != 0: aq = w[i]/v6[i]; break
    assert TqK*v6 == aq*v6
    normq = aq * aq.galois_conjugate() if hasattr(aq, 'galois_conjugate') else K(aq).norm()
    # orbit-a factor: minimal polynomial of a_q over Q
    mp = K(aq).minpoly(var='x')
    if mp.degree() == 1: mp = mp**2
    tr_a = K(aq).trace() if K(aq).minpoly().degree() == 2 else 2*QQ(aq)
    hash_disc = tr_a**2 - 4*q
    eig = Tq.change_ring(RDF).eigenvalues()
    cusp = [e for e in eig if abs(e - (q+1)) > 1e-8]
    actual_gap = (q + 1) - max(abs(e) for e in cusp)
    weyl = q*q - 3*q + 1
    S = Tq.change_ring(RDF)
    npos = sum(1 for e in eig if e > 1e-9); nneg = sum(1 for e in eig if e < -1e-9)
    print("%2d | %s | %s | %3d | %s | %s | %s | %s | %s | %.4f | %.4f | %d | %s | (%d,%d)" % (
        q, Tq*T2 == T2*Tq, Tq*U == U*Tq, Tq.trace(), degs, mp, aq, K(aq).norm(), abs(hash_disc),
        float((sqrt(q) - 1)**2), actual_gap, weyl, weyl + K(aq).norm(), npos, nneg))

def a_of(q):
    w = B.hecke_matrix(q).change_ring(K)*v6
    for i in range(n):
        if v6[i] != 0: return w[i]/v6[i]
print()
print("sum over q in {2,3,5,7} of Norm(a_q(f6)):", sum(K(a_of(q)).norm() for q in [2,3,5,7]))
a2, a3, a4, a6 = a_of(2), a_of(3), a_of(4), a_of(6)
print("Hecke multiplicativity on f6: a_6 == a_2 a_3:", a6 == a2*a3, "; a_4 == a_2^2 - 2:", a4 == a2*a2 - 2)
print("profile g00(q) = 1 - gap(q)/gap(13), gap(q) = (sqrt q - 1)^2:",
      [(q, round(float(1 - (sqrt(q)-1)**2/(sqrt(13)-1)**2), 3)) for q in [2,3,5,7,11,13]])
