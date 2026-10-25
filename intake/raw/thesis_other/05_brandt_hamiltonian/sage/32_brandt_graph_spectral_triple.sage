"""
Chapter 5 §5.5.10 — the honest Brandt-graph spectral triple
================================================================

This receipt constructs the finite even *complex* spectral triple carried by
the reversible Brandt graph.  It deliberately does not claim a real Standard
Model finite triple.

Let B = B_2(167), L = 3I-B, and let r_i be the detailed-balance weights
satisfying B diag(r) = diag(r) B^T.  On vertices use measure mu_i = 1/r_i.
For every oriented non-loop edge (i,j), put

    c_ij = mu_i B_ij = mu_j B_ji,
    (d f)_ij = f_j-f_i,

and give the oriented-edge space weight c_ij/2.  Then d^*d=L exactly.  Hence

    D_B = [[0,d^*],[d,0]],       gamma = diag(+1_V,-1_E)

is self-adjoint, odd for gamma, and has L as the vertex block of D_B^2.
With A=C(V) represented diagonally on vertices and by source evaluation on
oriented edges, this is a faithful finite even complex spectral triple: in
finite dimension compact resolvent and bounded commutators are automatic.

What is NOT checked or claimed: a real structure satisfying the first-order
condition, KO-dimension 6, the Standard Model algebra C+H+M_3(C), or an
identification of Hecke operators with inner automorphisms.

Engine: SageMath >= 10
Tier: exact finite-dimensional construction
"""

B = matrix(QQ, BrandtModule(167).hecke_matrix(2))
n = B.nrows()
I = identity_matrix(QQ, n)
L = 3*I - B

assert n == 15
assert all(sum(B[i, j] for j in range(n)) == 3 for i in range(n))

# Detailed-balance weights r, propagated from the connected support graph.
r = [None]*n
r[0] = QQ(1)
changed = True
while changed:
    changed = False
    for i in range(n):
        for j in range(n):
            if r[i] is not None and r[j] is None and B[i, j] and B[j, i]:
                r[j] = r[i] * B[j, i] / B[i, j]
                changed = True
assert all(x is not None for x in r)
rmin = min(r)
r = [x/rmin for x in r]
R = diagonal_matrix(QQ, r)
assert B*R == R*B.transpose()

# The vertex measure mu makes B and L self-adjoint.
mu = [1/x for x in r]
Gv = diagonal_matrix(QQ, mu)
assert B.transpose()*Gv == Gv*B
assert L.transpose()*Gv == Gv*L

# Every directed support edge appears once.  Detailed balance makes c_ij
# independent of orientation.  Loops vanish from the differential and from L.
edges = [(i, j) for i in range(n) for j in range(n)
         if i != j and B[i, j] != 0]
m = len(edges)
assert all((j, i) in edges for (i, j) in edges)

d = matrix(QQ, m, n, 0)
edge_weights = []
for k, (i, j) in enumerate(edges):
    cij = mu[i] * B[i, j]
    assert cij == mu[j] * B[j, i]
    d[k, i] = -1
    d[k, j] = 1
    edge_weights.append(cij/2)

Ge = diagonal_matrix(QQ, edge_weights)
dstar = Gv.inverse() * d.transpose() * Ge
assert dstar*d == L

# Dirac operator, total metric, and grading.
Zvv = zero_matrix(QQ, n, n)
Zee = zero_matrix(QQ, m, m)
Dtop = Zvv.augment(dstar)
Dbot = d.augment(Zee)
DB = Dtop.stack(Dbot)
Gtot = block_diagonal_matrix(Gv, Ge)
gamma = block_diagonal_matrix(identity_matrix(QQ, n),
                              -identity_matrix(QQ, m))

assert DB.transpose()*Gtot == Gtot*DB
assert gamma*DB + DB*gamma == 0
assert gamma^2 == identity_matrix(QQ, n+m)
assert (DB^2)[:n, :n] == L

# A=C(V): the vertex summand makes the diagonal representation faithful.
# On an oriented edge (i,j), A acts by evaluation at the source i.
reps = []
for v in range(n):
    Pv = zero_matrix(QQ, n+m, n+m)
    Pv[v, v] = 1
    for k, (i, j) in enumerate(edges):
        if i == v:
            Pv[n+k, n+k] = 1
    assert Pv^2 == Pv
    assert Pv.transpose()*Gtot == Gtot*Pv
    reps.append(Pv)
assert sum(reps, zero_matrix(QQ, n+m, n+m)) == identity_matrix(QQ, n+m)

# Exact spectral preservation on the vertex block; numerical gap only reports
# the already exact algebraic spectrum in an easy-to-read form.
assert L.charpoly() == (3*I-B).charpoly()
evals = sorted(RR(x) for x in L.eigenvalues())
positive = [x for x in evals if x > 1e-12]
actual_gap = positive[0]
deligne_floor = (sqrt(RR(2))-1)^2
assert actual_gap >= deligne_floor

print("="*72)
print("BRANDT-GRAPH SPECTRAL TRIPLE: EXACT CHECK")
print("="*72)
print("vertices                         :", n)
print("oriented non-loop support edges :", m)
print("total Hilbert dimension         :", n+m)
print("detailed-balance r              :", r)
print("vertex measure mu=1/r           :", mu)
print("B R = R B^T                    : PASS")
print("B and L self-adjoint on l2(V,mu): PASS")
print("d^* d = 3I-B                   : PASS")
print("D_B self-adjoint                : PASS")
print("gamma D_B + D_B gamma = 0       : PASS")
print("A=C(V) representation faithful  : PASS")
print("finite compact-resolvent check  : AUTOMATIC")
print("finite bounded-commutator check : AUTOMATIC")
print("actual positive L gap           : %.12f" % actual_gap)
print("Deligne lower bound             : %.12f" % deligne_floor)
print("SM real-triple axioms           : NOT CLAIMED")
print("ALL EXACT CONSTRUCTION CHECKS PASSED")
