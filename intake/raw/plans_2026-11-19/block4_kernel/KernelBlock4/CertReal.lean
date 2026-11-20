import KernelBlock4.CertTest
import KernelBlock4.CertMinorant

/-!
# CertReal — positivity of the level-4 block for the minorant of `MinorantData`

`CertTest.cert_ok` checks the certificate's tables against `CertData.mu` and `CertData.sup`; `CertMinorant` checks that those are
the moments and the sup bound of `ℓ = evalList minorantGlob minorantPieces`. So `Moments` supplies the three facts
`Cert.block_psd_of_data` asks of `ℓ`, and `0 ≤ dᵀBd` holds for the block `B = blockB ℓ a μ_lo lam` that `Glue.hK_of_block` turns
into `Block4`.
-/

namespace RH.LevelFour.KernelBlock.CertReal

open RH.LevelFour.KernelBlock RH.LevelFour.KernelBlock.CertData

/-- **The level-4 block for the minorant is positive semidefinite.** -/
theorem block_psd_minorant : ∀ d : Fin 150 → ℝ, 0 ≤ ∑ i, ∑ k, d i * d k *
    blockB (evalList minorantGlob minorantPieces) (RiemannHypothesis.WindowL2.halfWidth 4)
      (8768139331384 / 10 ^ 14) (1 / 10 ^ 40) i k :=
  block_psd_of_data tables minorantGlob minorantPieces mu sup (integrableOn_evalList _ _ good)
    (sup_eq ▸ abs_evalList_le _ _ good) (mu_eq ▸ momentsQ_spec _ _ good 639) CertTest.cert_ok

end RH.LevelFour.KernelBlock.CertReal
