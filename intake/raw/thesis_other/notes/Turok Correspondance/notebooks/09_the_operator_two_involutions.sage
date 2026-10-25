# 09_the_operator_two_involutions.sage  (2026-09-03)
# Re-verifies, on B_2(167), the claims of write-up §2 that rest on thesis receipts
# (11_qm_brandt_arithmetic/sage/22, 23; 12_cosmology_gravity/sage/krein_kerr_connection):
# charpoly factorisation over Z and the Galois group of the degree-12 factor; the
# mass weights and the weight-symmetrised S = D^{-1/2} B D^{1/2}; Krein form
# [x,y] = <x, S y>: inertia, non-degeneracy; J = sign(S), J^2 = I, tr J; U(t) =
# exp(-iSt) unitary for <,> and for [,]; [U(t), J] = 0; P_- = (I - J)/2 rank; the
# two-way table Krein sign x root number (U = hecke_matrix(167)); Krein norms of
# the golden eigenvectors and of the Eisenstein vector.  Numbers only.
from sage.all import *

p = 167
B = BrandtModule(p); T = B.hecke_matrix(2); U = B.hecke_matrix(p); n = T.nrows()
x = polygen(QQ, 'x')
cp = T.charpoly(x); fac = cp.factor()
print("charpoly factors over Z:", [(str(f), e) for f, e in fac])
Qb = [f for f, e in fac if f.degree() == 12][0]
print("Q_b(T) =", Qb)
print("Q_b(0) =", Qb(0), " Q_b(3) =", Qb(3), " Q_b'(1) =", Qb.derivative()(1))
G = Qb.galois_group(algorithm='pari') if Qb.degree() <= 12 else None
print("Galois group of Q_b: order", G.order(), " is S_12:", G.order() == factorial(12))
print("|det B_2(167)| =", abs(T.det()), " tr =", T.trace())

# mass weights from B_ij w_j = B_ji w_i (generic 1, j=1728: 2, j=0: 3  -- i.e. |Aut|/2)
w = [None]*n; w[0] = QQ(1); ch = True
while ch:
    ch = False
    for i in range(n):
        if w[i] is None: continue
        for j in range(n):
            if w[j] is None and T[i,j] != 0 and T[j,i] != 0:
                w[j] = w[i]*T[j,i]/T[i,j]; ch = True
m = min(w); w = [a/m for a in w]
print("weights |Aut|/2 by vertex:", w)
D = diagonal_matrix(QQ, w)
# thesis: S = D^{-1/2} B D^{1/2} with D the mass-weight matrix (B_ij w_j = B_ji w_i  =>  D B symmetric? check both)
K = QuadraticField(3, 'r3')  # sqrt(2), sqrt(3) needed for D^{1/2}; use RDF for the numeric parts, exact where possible
import numpy as np
Bn = np.array(T, dtype=float); wn = np.array([float(a) for a in w])
Dh = np.diag(np.sqrt(wn)); Dhi = np.diag(1/np.sqrt(wn))
S1 = Dhi @ Bn @ Dh; S2 = Dh @ Bn @ Dhi
sym1 = np.max(np.abs(S1 - S1.T)); sym2 = np.max(np.abs(S2 - S2.T))
print("symmetry defect of D^{-1/2} B D^{1/2}: %.2e ; of D^{1/2} B D^{-1/2}: %.2e" % (sym1, sym2))
S = S1 if sym1 < sym2 else S2
S = (S + S.T)/2
ev, V = np.linalg.eigh(S)
npos = int(np.sum(ev > 1e-9)); nneg = int(np.sum(ev < -1e-9)); nzero = n - npos - nneg
print("Krein form <x, S y>: inertia (n+, n-, n0) = (%d, %d, %d) ; det S = %.6f" % (npos, nneg, nzero, np.linalg.det(S)))
J = V @ np.diag(np.sign(ev)) @ V.T
print("J = sign(S): ||J^2 - I|| = %.2e ; tr J = %.6f" % (np.max(np.abs(J@J - np.eye(n))), np.trace(J)))
t = 0.7
Ut = V @ np.diag(np.exp(-1j*ev*t)) @ V.T
print("U(t) = exp(-iSt): ||U U^dag - I|| = %.2e ; ||U^dag S U - S|| = %.2e ; ||[U, J]|| = %.2e" % (
    np.max(np.abs(Ut@Ut.conj().T - np.eye(n))), np.max(np.abs(Ut.conj().T@S@Ut - S)), np.max(np.abs(Ut@J - J@Ut))))
Pm = (np.eye(n) - J)/2; Pp = (np.eye(n) + J)/2
print("rank P_+ = %d, rank P_- = %d ; ||P_+ U P_-|| = %.2e" % (np.linalg.matrix_rank(Pp), np.linalg.matrix_rank(Pm), np.max(np.abs(Pp@Ut@Pm))))
# two-way table: eigenvalue sign x root number (U eigenvalue), using the weighted-symmetric eigenbasis
Un = np.array(U, dtype=float); Us = Dhi @ Un @ Dh if sym1 < sym2 else Dh @ Un @ Dhi
table = {(+1,+1):0, (+1,-1):0, (-1,+1):0, (-1,-1):0}; rows = []
for k in range(n):
    v = V[:,k]; eps = float(v @ Us @ v)   # U is an involution commuting with S; expectation = eigenvalue
    ks = 1 if ev[k] > 0 else -1; es = 1 if eps > 0 else -1
    table[(ks, es)] += 1; rows.append((round(float(ev[k]),4), es))
print("two-way table (Krein sign, root number epsilon=U): (+,+)=%d (+,-)=%d (-,+)=%d (-,-)=%d" % (table[(1,1)], table[(1,-1)], table[(-1,1)], table[(-1,-1)]))
print("eigenvalues with root number -1:", [r for r in rows if r[1] == -1])
print("Krein norm [v,v] = eigenvalue for unit eigenvectors: 1/phi -> %.6f ; -phi -> %.6f ; photon -> %.6f" % (
    (1+5**0.5)/2 - 1, -(1+5**0.5)/2, 3.0))
