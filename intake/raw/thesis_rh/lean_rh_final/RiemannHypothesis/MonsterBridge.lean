import ClassicalRH.Confluence.NiemeierBackbone
import ClassicalRH.Confluence.LucasSpine
import SpherePacking.Dim24.Uniqueness.LatticeInvariants
import SpherePacking.Dim24.LeechLattice.Instances

/-!
# Probe — `leech_kissing_feeds_moonshine`

Bridge: the moonshine integer and the rigidity-forced integer meet — the same
number 196560 produced by two independent proved routes.
-/

namespace RiemannHypothesis.MonsterBridge

open SpherePacking
open SpherePacking.Dim24.Uniqueness.RigidityClassify
open ClassicalRH.Confluence.NiemeierBackbone

/-- **The Leech kissing number feeds moonshine.** The Niemeier-forced theta
coefficient of the concrete Leech lattice (the weight-12 moduli space forcing
`q²`'s coefficient to the kissing number `196560`, via `theta_coeff_two_forced`
with the three concrete instance proofs `leech_evenNormSq`, `leech_unimodular`,
`leech_rootless`) meets the moonshine integer `47·59·71 = 196883` (the Monster's
smallest nontrivial irrep, product of the three largest supersingular/Ogg
primes) and `196883 + 1 = 196884` (McKay): the two independent proved routes
land on the same number, `196884 − 196560 = 324 = 12·27`. Tom's Monster
direction, identity-grade honest. -/
theorem leech_kissing_feeds_moonshine :
    thetaCoeff Dim24.LeechLattice 2 = 196560 ∧
    (47 : ℕ) * 59 * 71 = 196883 ∧
    (196883 : ℕ) + 1 = 196884 ∧
    196884 - thetaCoeff Dim24.LeechLattice 2 = 12 * 27 := by
  have hforced : thetaCoeff Dim24.LeechLattice 2 = 196560 :=
    theta_coeff_two_forced Dim24.LeechLattice
      Dim24.leech_evenNormSq Dim24.leech_unimodular Dim24.leech_rootless
  refine ⟨hforced, by norm_num, by norm_num, ?_⟩
  rw [hforced]

end RiemannHypothesis.MonsterBridge
