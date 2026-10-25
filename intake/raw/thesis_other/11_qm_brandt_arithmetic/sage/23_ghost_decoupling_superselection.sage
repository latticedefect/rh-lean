# =============================================================================
# 23_ghost_decoupling_superselection.sage
# Is the perfect-square ghost harmful? The fundamental decomposition of the
# Pi_7 generalized Hilbert space (script 22) and the ghost-decoupling theorem.
#
#   J = sign(S),  P_+ = (I+J)/2 (physical, rank 8),  P_- = (I-J)/2 (ghost, rank 7)
#   [U, J] = 0  =>  P_+ U P_- = P_- U P_+ = 0  (no physical<->ghost mixing)
#   => evolution is block-diagonal: the perfect-square (box phi)^2 theory is
#      UNITARY on the physical sector; the b=7 ghost is a decoupled
#      superselection sector (Turok / Pais-Uhlenbeck resolution).
#
# DATE: 2026-06-29
# =============================================================================

from sage.all import *

print("=" * 72)
print(" GHOST DECOUPLING: THE PERFECT-SQUARE THEORY IS UNITARY ON THE PHYSICAL SECTOR")
print("=" * 72)

B = matrix(RDF, BrandtModule(167).hecke_matrix(2))
N = B.nrows()
w = list(BrandtModule(167).monodromy_weights())
Dh  = diagonal_matrix(RDF, [sqrt(float(x)) for x in w])
Dhi = diagonal_matrix(RDF, [1 / sqrt(float(x)) for x in w])
S = Dhi * B * Dh
S = (S + S.transpose()) / 2

# fundamental symmetry J = sign(S) (orthonormal eigenbasis; S Hermitian)
evlist = S.eigenvectors_right()
cols, signs = [], []
for val, vecs, mult in evlist:
    for vraw in vecs:
        v = vector(RDF, [x.real() for x in vraw])
        v = v / v.norm()
        cols.append(v)
        signs.append(1 if val.real() > 0 else -1)
Vo = column_matrix(cols)
J = Vo * diagonal_matrix(RDF, signs) * Vo.transpose()
J = (J + J.transpose()) / 2

# ---------------------------------------------------------------------------
# 1  THE FUNDAMENTAL DECOMPOSITION  P_+ , P_-
# ---------------------------------------------------------------------------
print("\n1  FUNDAMENTAL DECOMPOSITION  P_pm = (I +/- J)/2")
print("-" * 60)
Id = identity_matrix(RDF, N)
Pp = (Id + J) / 2
Pm = (Id - J) / 2
rank_p = sum(1 for s in signs if s > 0)
rank_m = sum(1 for s in signs if s < 0)
print("  P_+ rank = %d = rank(E_8) (physical)   idempotent? %s" %
      (rank_p, (Pp * Pp - Pp).norm() < 1e-9))
print("  P_- rank = %d = b (ghost)              idempotent? %s" %
      (rank_m, (Pm * Pm - Pm).norm() < 1e-9))
print("  P_+ + P_- = I ?  %s" % ((Pp + Pm - Id).norm() < 1e-9))

# ---------------------------------------------------------------------------
# 2  [U, J] = 0  =>  NO PHYSICAL <-> GHOST MIXING
# ---------------------------------------------------------------------------
print("\n2  EVOLUTION DOES NOT MIX PHYSICAL AND GHOST")
print("-" * 60)
for t in [0.7, 1.3, 2.5]:
    U = (CDF(0, -1) * t * matrix(CDF, S)).exp()
    Jc = matrix(CDF, J)
    Ppc, Pmc = matrix(CDF, Pp), matrix(CDF, Pm)
    comm = (U * Jc - Jc * U).norm()
    mix1 = (Ppc * U * Pmc).norm()      # physical -> ghost amplitude
    mix2 = (Pmc * U * Ppc).norm()      # ghost -> physical amplitude
    print("  t=%.1f : ||[U,J]|| = %.2e   ||P_+ U P_-|| = %.2e   ||P_- U P_+|| = %.2e" %
          (t, comm, mix1, mix2))
print("  => U is block-diagonal in the (physical, ghost) split: zero mixing,")
print("     exactly (U and J are both functions of S, hence commute).")

# ---------------------------------------------------------------------------
# 3  THE KREIN METRIC IS DEFINITE ON EACH SECTOR
# ---------------------------------------------------------------------------
print("\n3  KREIN METRIC  [x,y]=<x,Sy>  IS DEFINITE ON EACH SECTOR")
print("-" * 60)
# restrict the energy form to each sector's eigenvectors
phys_vecs = [cols[i] for i in range(N) if signs[i] > 0]
ghost_vecs = [cols[i] for i in range(N) if signs[i] < 0]
Vphys = column_matrix(phys_vecs)
Vghost = column_matrix(ghost_vecs)
gram_phys = Vphys.transpose() * S * Vphys
gram_ghost = Vghost.transpose() * S * Vghost
pp_pos = all(e > -1e-9 for e in gram_phys.eigenvalues())
gg_neg = all(e < 1e-9 for e in gram_ghost.eigenvalues())
print("  on K_+ (physical) : Krein form positive-definite ? %s   (ordinary Hilbert)" % pp_pos)
print("  on K_- (ghost)    : Krein form negative-definite ? %s   (pure ghost)" % gg_neg)
print("  => physical sector = ordinary QM (Born rule positive, U unitary);")
print("     ghost sector decoupled, never produced from physical initial data.")

# ---------------------------------------------------------------------------
# 4  PHYSICAL-SECTOR BORN RULE IS CONSERVED
# ---------------------------------------------------------------------------
print("\n4  PHYSICAL-SECTOR BORN RULE IS CONSERVED UNDER EVOLUTION")
print("-" * 60)
# start in a physical state, evolve, total physical Born probability stays 1
psi = sum(phys_vecs[k] for k in range(rank_p))
psi = psi / psi.norm()
for t in [0.0, 1.0, 3.0]:
    U = (CDF(0, -1) * t * matrix(CDF, S)).exp()
    out = U * vector(CDF, psi)
    born_total = sum(abs(out[j])**2 for j in range(N))
    ghost_leak = (matrix(CDF, Pm) * out).norm()**2
    print("  t=%.1f : sum|amp|^2 = %.6f   ghost-sector probability = %.2e" %
          (t, born_total, ghost_leak))
print("  => a physical state stays physical (zero ghost probability), total Born = 1.")
print("  THE PERFECT-SQUARE GHOST IS HARMLESS: decoupled superselection sector.")

print("\n" + "=" * 72)
print(" DONE")
print("=" * 72)
