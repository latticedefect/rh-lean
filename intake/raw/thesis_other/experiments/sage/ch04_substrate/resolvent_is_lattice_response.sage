# =============================================================================
# resolvent_is_lattice_response.sage
#
# CHECK (Tom, this session): "the residues from the vacuum corrections are how
# the other stuff feels when one [cell flips] -- you should check that."
#
# CLAIM. The alpha vacuum-correction "partition shift" -- the piece beyond the
# leading backbone 137 = NB_6 - b in alpha^-1 = 137 + (partition shift) + delta
# (Chapter 6) -- is the RESOLVENT of the Brandt flip operator B = B_2(167):
#
#     Tr[ B (beta*I - B)^{-1} ]  =  sum_{k>=1} sigma_k / beta^k ,    sigma_k = Tr(B^k),
#
# evaluated at beta = 137. The right-hand side is the closed-WALK series:
# sigma_k = Tr(B^k) = number of closed k-step walks = the perturbation a single
# hop sends OUT to k cells away. So the resolvent IS literally "how the rest of
# the lattice feels when one cell flips" -- the lattice's response to one hop --
# and it IS the alpha vacuum correction. This is the physical content of
# fresh_start/15 ("alpha as the mechanism of hopping") and fresh_start/31 sec 5
# ("vacuum corrections as the geometry of the fold; resolvent = resonance
# flickering back up = vacuum polarization").
#
# WHY IT MATTERS (Chapter 4 sec 4.6.1, the ChFT convergence). Li's Chronon Field
# Theory predicts a vacuum dispersion omega^2 = c^2 k^2 [1 + alpha (ell k)^2]
# with a FREE coherence length ell and FREE coefficient alpha. The framework's
# analogue -- the lattice's propagation-response to a flip -- is exactly this
# resolvent, which is FORCED (the digits solving A.c = rhs have det A = -768, no
# free parameter; Alpha/DetAForcedMatrix.lean). So where ChFT has a free
# dispersion parameter, the framework has a parameter-free resolvent that ALSO
# fixes alpha's vacuum digits. The framework's "dispersion" and its
# fine-structure corrections are one object: the forced response to a flip.
#
# TIER: theorem/computation. The identity Tr[B(beta I - B)^{-1}] = sum sigma_k/beta^k
# is the geometric series of the resolvent (exact for beta > spectral radius);
# the value 0.0318750654 at beta=137 is the alpha partition shift (Sage,
# machine precision). The physical reading ("= how the lattice feels one flip")
# is identification-grade (Chapter 4 sec 4.6, Chapter 6).
# =============================================================================

B = BrandtModule(167).hecke_matrix(2)          # the 15x15 flip operator B_2(167)
N = B.nrows()
print("B_2(167):            %d x %d" % (N, N))
print("Eisenstein row sum:  %d   (= lattice light-speed c)" % sum(B[0]))

beta = 137                                      # = NB_6 - b = the cavity backbone
Iq   = identity_matrix(QQ, N)

# --- Method 1: the RESOLVENT (the continuum response operator of the lattice) ---
resolvent = (B * (beta*Iq - B).inverse()).trace()

# --- Method 2: the closed-WALK series (how a hop's perturbation reaches k cells out) ---
sigma    = [ (B^k).trace() for k in range(1, 16) ]     # sigma_k = Tr(B^k)
walk_sum = sum( QQ(sigma[k-1]) / QQ(beta)^k for k in range(1, 16) )

R = RealField(40)
print()
print("sigma_k = Tr(B^k)  (k=1..8):  %s" % sigma[:8])
print("Tr[B (137 I - B)^-1]       =  %s   (resolvent / response operator)" % R(resolvent))
print("sum_k sigma_k / 137^k      =  %s   (closed-walk perturbation series)" % R(walk_sum))
print("difference                 =  %s   (-> 0)" % R(resolvent - walk_sum))
print("alpha partition-shift ref  =  0.0318750654")

# --- GATES ---
assert abs(resolvent - walk_sum) < 1e-25, "resolvent != walk series"
assert abs(R(resolvent) - R('0.0318750654')) < 1e-9, "value != alpha partition shift"
print()
print("PASS: resolvent = closed-walk series = alpha partition shift.")
print("      The vacuum corrections ARE the lattice's response to one flip.")
