# =============================================================================
# 27_spectral_triple_test.sage
# Connes route to GR -- TEST whether (A, H, D=B_2(167), J=W) is a real spectral
# triple, the structure the Einstein-Hilbert a_2 = N_B2 = 20 (script 24) sits on.
#
#   D = B_2(167) (self-adjoint in the Brandt mass metric)
#   J = W = Atkin-Lehner involution (the real structure / charge conjugation, 11.5.2)
#   A = diagonal functions on the 15 supersingular curves (commutative)
# Real-spectral-triple conditions tested (no asserts trusted -- raw numbers):
#   (1) D self-adjoint in the weight metric
#   (2) J^2 = eps : W^2 = I   (KO-dim 6 -> eps=+1)
#   (3) J D = eps' D J : [W, B_2] = 0   (KO-dim 6 -> eps'=+1)
#   (4) order-zero : [a, J b J^-1] = 0  (a,b in A)
#   (5) order-one  : [[D,a], J b J^-1] = 0  (B_2 a genuine FIRST-ORDER Dirac op?)
#
# DATE: 2026-06-30
# =============================================================================

from sage.all import *

print("=" * 72)
print(" REAL SPECTRAL TRIPLE TEST for B_2(167)  (Connes route to GR)")
print("=" * 72)

M = BrandtModule(167)
N = M.dimension()
B = M.hecke_matrix(2)                 # D
W = M.hecke_matrix(167)               # J = Atkin-Lehner involution
wts = list(M.monodromy_weights())
Dg = diagonal_matrix(QQ, wts)         # the mass metric

# ---------------------------------------------------------------------------
# 1  D self-adjoint in the mass metric Dg^-1: B is self-adjoint w.r.t. Dg^-1
#    iff Dg^-1 B = B^T Dg^-1 iff B Dg = Dg B^T (the Brandt orientation, script 45)
# ---------------------------------------------------------------------------
sa = (B * Dg == Dg * B.transpose())
print("\n(1) D=B_2 self-adjoint in mass metric Dg^-1 (B Dg = Dg B^T)?   %s" % sa)

# ---------------------------------------------------------------------------
# 2  J^2 = eps  (W^2 = I)
# ---------------------------------------------------------------------------
W2 = (W * W == identity_matrix(QQ, N))
print("(2) J^2 = I  (W^2 = I, eps=+1, KO-dim 6)?                %s" % W2)

# ---------------------------------------------------------------------------
# 3  J D = eps' D J  ([W, B_2] = 0)
# ---------------------------------------------------------------------------
comm = (W * B - B * W)
jd = (comm == 0)
print("(3) [W, B_2] = 0  (J D = D J, eps'=+1, KO-dim 6)?        %s   (||[W,B]||=%d)"
      % (jd, sum(abs(x) for x in comm.list())))

# ---------------------------------------------------------------------------
# 4 + 5  order-zero and order-one for the diagonal algebra A
#         b^o = J b J^-1 = W b W   (real diagonal b);  test on random a,b in A
# ---------------------------------------------------------------------------
print("\n(4,5) order-zero  [a, b^o]=0   and  order-one  [[D,a], b^o]=0   (A=diagonal):")
set_random_seed(0)
o0_fail = o1_fail = 0
trials = 40
for _ in range(trials):
    a = diagonal_matrix(QQ, [ZZ.random_element(-3, 4) for _ in range(N)])
    b = diagonal_matrix(QQ, [ZZ.random_element(-3, 4) for _ in range(N)])
    bo = W * b * W                      # b^o = J b J^-1  (W^2=I so W^-1=W)
    o0 = (a * bo - bo * a)
    o1 = ((B * a - a * B) * bo - bo * (B * a - a * B))
    if o0 != 0:
        o0_fail += 1
    if o1 != 0:
        o1_fail += 1
print("    order-zero [a,b^o]=0 held in %d/%d trials" % (trials - o0_fail, trials))
print("    order-one  [[D,a],b^o]=0 held in %d/%d trials" % (trials - o1_fail, trials))

# ---------------------------------------------------------------------------
# 6  even grading gamma?  diagonal gamma=+-1 with gamma B gamma = -B (bipartite)?
# ---------------------------------------------------------------------------
print("\n(6) even grading gamma (diagonal +-1, gamma D gamma = -D, i.e. bipartite)?")
Gr = Graph([[i, j] for i in range(N) for j in range(i+1, N) if B[i, j] != 0])
print("    supersingular 2-isogeny graph bipartite? %s" % Gr.is_bipartite())
print("    => %s" % ("even triple (gamma exists)" if Gr.is_bipartite()
                     else "NO diagonal gamma -> ODD triple, or gamma is the internal"
                          " chirality (Clifford Cl(1,3), 10.3.3), not a graph 2-coloring"))

print("\n" + "=" * 72)
print(" READ: (1)-(3) = the real structure (J=W, KO-dim 6); (4),(5) the order")
print(" conditions; (6) the grading. The a_2=20 Einstein-Hilbert sits on this.")
print("=" * 72)
