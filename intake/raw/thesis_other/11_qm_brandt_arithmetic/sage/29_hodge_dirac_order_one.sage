# =============================================================================
# 29_hodge_dirac_order_one.sage
# Build the genuine first-order Dirac for B_2(167): the Hodge-Dirac D = d + d*
# on the de Rham complex  H = C^V (+) C^E  of the supersingular 2-isogeny graph.
#   d : C^V -> C^E   signed incidence (df)(e) = f(head) - f(tail)
#   D = [[0, d^T],[d, 0]]   self-adjoint, off-diagonal in the V/E grading
#   D^2 = [[d^T d, 0],[0, d d^T]] ; d^T d = graph Laplacian L = (q+1)I - A  on V
# TESTS (the spectral-triple conditions B_2 failed because it is 2nd-order):
#   - D^2|_V = Laplacian
#   - even grading gamma = I_V (+) -I_E,  gamma D = -D gamma
#   - ORDER-ONE  [[D, a], b] = 0   (D genuine FIRST-ORDER Dirac?)  several reps of a
#
# DATE: 2026-06-30
# =============================================================================

from sage.all import *

print("=" * 72)
print(" HODGE-DIRAC D=d+d* for B_2(167): the first-order Dirac + order-one test")
print("=" * 72)

B = BrandtModule(167).hecke_matrix(2)
N = B.nrows()
# simple graph edges (off-diagonal B != 0), with head/tail
edges = [(i, j) for i in range(N) for j in range(i+1, N) if B[i, j] != 0]
E = len(edges)
print("\n  vertices V = %d   edges E = %d   dim H = V+E = %d" % (N, E, N+E))

# signed incidence d : C^V -> C^E   row e=(i,j): +1 at j (head), -1 at i (tail)
d = matrix(QQ, E, N, 0)
for e, (i, j) in enumerate(edges):
    d[e, j] = 1; d[e, i] = -1

# Hodge-Dirac on V (+) E  (V block first)
Z_VV = matrix(QQ, N, N, 0); Z_EE = matrix(QQ, E, E, 0)
D = block_matrix([[Z_VV, d.transpose()], [d, Z_EE]], subdivide=False)
print("  D self-adjoint (D = D^T)? %s" % (D == D.transpose()))

# D^2 |_V = d^T d = Laplacian L = deg - A_simple
D2 = D * D
L = d.transpose() * d
A_simple = matrix(QQ, N, N, 0)
for (i, j) in edges:
    A_simple[i, j] = 1; A_simple[j, i] = 1
deg = diagonal_matrix(QQ, [sum(A_simple[i, k] for k in range(N)) for i in range(N)])
print("  D^2|_V == graph Laplacian (deg - A)? %s" %
      (D2.submatrix(0, 0, N, N) == deg - A_simple))

# even grading gamma = I_V (+) -I_E ; gamma D = -D gamma
gamma = block_matrix([[identity_matrix(QQ, N), Z_VV.augment(matrix(QQ,N,E,0)).submatrix(0,N,N,E)*0 + matrix(QQ,N,E,0)],
                      [matrix(QQ,E,N,0), -identity_matrix(QQ, E)]], subdivide=False) \
        if False else block_diagonal_matrix(identity_matrix(QQ, N), -identity_matrix(QQ, E))
print("  even grading gamma^2=I? %s ; gamma D = -D gamma? %s" %
      (gamma*gamma == identity_matrix(QQ, N+E), gamma*D == -D*gamma))

# ---------------------------------------------------------------------------
# ORDER-ONE  [[D, pi(a)], pi(b)] = 0  -- the first-order condition
#   pi(a): on V multiply by a(vertex); on E multiply by a(?) -- test reps
# ---------------------------------------------------------------------------
def piV(a_vals):  # a on vertices only, edges = 0  (pure 0-form rep)
    return block_diagonal_matrix(diagonal_matrix(QQ, a_vals), matrix(QQ, E, E, 0))
def piTail(a_vals):  # a on V; on E by a(tail)
    aE = [a_vals[i] for (i, j) in edges]
    return block_diagonal_matrix(diagonal_matrix(QQ, a_vals), diagonal_matrix(QQ, aE))
def piAvg(a_vals):  # a on V; on E by (a(head)+a(tail))/2
    aE = [(a_vals[i]+a_vals[j])/2 for (i, j) in edges]
    return block_diagonal_matrix(diagonal_matrix(QQ, a_vals), diagonal_matrix(QQ, aE))

print("\n  ORDER-ONE  [[D, a], b] = 0  over 40 random (a,b):")
set_random_seed(1)
for name, pi in [("a on V only (0-form)", piV), ("a on E = tail", piTail), ("a on E = avg", piAvg)]:
    fails = 0
    for _ in range(40):
        av = [ZZ.random_element(-3, 4) for _ in range(N)]
        bv = [ZZ.random_element(-3, 4) for _ in range(N)]
        a, b = pi(av), pi(bv)
        comm = (D*a - a*D)*b - b*(D*a - a*D)
        if comm != 0:
            fails += 1
    print("    rep [%-20s]: order-one held %d/40" % (name, 40 - fails))

print("\n" + "=" * 72)
print(" READ: which representation makes D=d+d* a genuine first-order Dirac")
print(" (order-one 40/40)? That is the spectral triple the EH a_2=20 sits on.")
print("=" * 72)
