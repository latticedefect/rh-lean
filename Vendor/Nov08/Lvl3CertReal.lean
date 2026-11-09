-- VENDORED from intake/raw/plans_2026-11-08/level_three/kernel_block/CertReal.lean@ad79f0d8 (whole file; commit ad79f0d8, the block positivity for the minorant, hypotheses discharged): the module laid out at Gate A as Plans.Nov08.Lvl3CertReal, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Vendor.Nov08.Lvl3CertTest
import Vendor.Nov08.Lvl3Moments
import Vendor.Nov08.Lvl3MinorantData

/-!
# CertReal — positivity of the level-3 block for the minorant of `MinorantData`

`CertTest.cert_ok` checks the certificate's tables against the moments `CertData.mu` and the bound `CertData.sup`. For the
minorant `ℓ = evalList minorantGlob minorantPieces` those are `Moments.momentsQ` at `S = 319` and `Moments.supQ` (both checked
here by the kernel), so `Moments` supplies the three facts `Cert.block_psd_of_data` asks of `ℓ`, and `0 ≤ dᵀBd` holds for the
block `B = blockB ℓ a μ_lo lam` that `Glue.hK_of_block` turns into the level-3 `hK`.
-/

namespace RH.LevelThree.KernelBlock.CertReal

open RH.LevelThree.KernelBlock RH.LevelThree.KernelBlock.CertData

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem good : GoodPieces minorantPieces := goodPieces_of_check (by decide +kernel)

theorem mu_eq : momentsQ minorantGlob minorantPieces 319 = mu := by decide +kernel

theorem sup_eq : supQ minorantGlob minorantPieces = sup := by decide +kernel

/-- **The level-3 block for the minorant is positive semidefinite.** -/
theorem block_psd_minorant : ∀ d : Fin 70 → ℝ, 0 ≤ ∑ i, ∑ k, d i * d k *
    blockB (evalList minorantGlob minorantPieces) (RiemannHypothesis.WindowL2.halfWidth (7 / 2))
      (161783327270 / 10 ^ 12) (1 / 10 ^ 12) i k :=
  block_psd_of_data tables minorantGlob minorantPieces mu sup (integrableOn_evalList _ _ good)
    (sup_eq ▸ abs_evalList_le _ _ good) (mu_eq ▸ momentsQ_spec _ _ good 319) CertTest.cert_ok

end RH.LevelThree.KernelBlock.CertReal
