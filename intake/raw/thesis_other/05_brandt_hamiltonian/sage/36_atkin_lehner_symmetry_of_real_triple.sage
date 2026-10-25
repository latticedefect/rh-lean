"""
Atkin-Lehner symmetry of the minimal oriented Brandt real triple
===============================================================

The real structure J_B of receipt 34 is conjugation plus signed edge reversal;
it is not the Atkin-Lehner operator.  This receipt proves the correct relation:
W_167 is a unitary symmetry of the real triple.  Its permutation of vertices
lifts to oriented edges, commutes with the incidence Dirac operator, grading,
and J_B, and normalizes A_B=C(V).

It also checks that, in Sage's Fricke convention, the two-dimensional W=-1
vertex sector is exactly ker(B_2^2+B_2-I), the golden pair.

Engine: SageMath >= 10
Tier: exact finite-dimensional construction
"""

M = BrandtModule(167)
B = matrix(QQ, M.hecke_matrix(2))
Wv = matrix(QQ, M.hecke_matrix(167))
n = B.nrows()
I = identity_matrix(QQ,n)
H = 3*I-B

assert Wv*Wv == I
assert Wv*B == B*Wv

# Wv is the permutation (4 6)(7 8), fixing the other eleven vertices.
tau = []
for j in range(n):
    rows = [i for i in range(n) if Wv[i,j] != 0]
    assert len(rows) == 1 and Wv[rows[0],j] == 1
    tau.append(rows[0])
assert all(tau[tau[i]] == i for i in range(n))
assert [(i,tau[i]) for i in range(n) if i < tau[i]] == [(4,6),(7,8)]

r = list(M.monodromy_weights())
mu = [QQ(1)/x for x in r]
Gv = diagonal_matrix(QQ,mu)
assert Wv.transpose()*Gv*Wv == Gv

edges = [(i,j) for i in range(n) for j in range(n)
         if i != j and B[i,j] != 0]
m = len(edges)
edge_index = {edge:q for q,edge in enumerate(edges)}

d = matrix(QQ,m,n,0)
ge = []
for e,(i,j) in enumerate(edges):
    cij = mu[i]*B[i,j]
    assert cij == mu[j]*B[j,i]
    d[e,i] = -1
    d[e,j] = 1
    ge.append(cij/2)
Ge = diagonal_matrix(QQ,ge)
dstar = Gv.inverse()*d.transpose()*Ge
assert dstar*d == H

# Lift W to an edge permutation (i,j) -> (tau(i),tau(j)).
We = matrix(QQ,m,m,0)
for e,(i,j) in enumerate(edges):
    image = (tau[i],tau[j])
    assert image in edge_index
    We[edge_index[image],e] = 1
assert We*We == identity_matrix(QQ,m)
assert We.transpose()*Ge*We == Ge

# Equivariance of d and d*, hence of the block Dirac operator.
assert We*d == d*Wv
assert Wv*dstar == dstar*We

D = block_matrix(QQ, [[zero_matrix(QQ,n,n), dstar],
                      [d, zero_matrix(QQ,m,m)]])
Uw = block_diagonal_matrix([Wv,We])
Gamma = block_diagonal_matrix([I,-identity_matrix(QQ,m)])
assert Uw*D == D*Uw
assert Uw*Gamma == Gamma*Uw

# J_B is C on vertices and -C followed by edge reversal on edges.  All
# matrices are real, so commutation with its linear part proves Uw J=J Uw.
R = matrix(QQ,m,m,0)
for e,(i,j) in enumerate(edges):
    R[edge_index[(j,i)],e] = 1
Jlinear = block_diagonal_matrix([I,-R])
assert Uw*Jlinear == Jlinear*Uw

# Normalization of C(V): conjugation by a permutation sends a diagonal
# vertex/source representation to the diagonally represented pullback a o tau.
test_a = diagonal_matrix(QQ,range(1,n+1))
pulled_a = Wv*test_a*Wv
assert pulled_a.is_diagonal()

# The golden Hecke sector is exactly the W=-1 sector.
Vgold = (B*B+B-I).right_kernel()
Vminus = (Wv+I).right_kernel()
assert Vgold.dimension() == Vminus.dimension() == 2
assert Vgold == Vminus
for v in Vgold.basis():
    assert Wv*v == -v

V = Vgold.basis_matrix().transpose()
restrict = lambda T: (V.transpose()*V).inverse()*V.transpose()*T*V
assert restrict(B).charpoly() == polygen(QQ)^2+polygen(QQ)-1
assert restrict(H).charpoly() == polygen(QQ)^2-7*polygen(QQ)+11

print("="*72)
print("ATKIN-LEHNER SYMMETRY OF THE REAL BRANDT TRIPLE: EXACT CHECK")
print("="*72)
print("W_167 vertex permutation          : (4 6)(7 8)")
print("W_167^2 = 1 and [W_167,B_2] = 0 : PASS")
print("weighted vertex/edge unitarity   : PASS")
print("edge lift (i,j)->(Wi,Wj)         : PASS")
print("[U_W,D_B] = 0                    : PASS")
print("[U_W,gamma] = [U_W,J_B] = 0     : PASS")
print("U_W normalizes A_B=C(V)          : PASS")
print("W=-1 sector = ker(B^2+B-I)       : PASS (dimension 2)")
print("B polynomial on golden sector    : x^2+x-1")
print("D^2 polynomial on golden sector  : x^2-7x+11")
print("INTERPRETATION: W_167 IS A SYMMETRY, NOT THE REAL STRUCTURE J_B")
