-- VENDORED from intake/raw/plans_2026-11-08/level_three/kernel_block/KernelBlock/LevelThree.lean@ad79f0d8 (whole file; commit ad79f0d8, PFLevel 3 from the band reduction and the proved block): the module laid out at Gate A as Plans.Nov08.Lvl3LevelThree, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Vendor.Nov08.Lvl3CertReal
import Vendor.Nov08.Lvl3Glue
import Vendor.Nov08.Lvl3Minorant
import Vendor.Nov08.Lvl3FarFloor
import Vendor.Nov08.Lvl3LevelSmall

/-!
# LevelThree — `PFLevel 3` with the `70 × 70` block checked by the kernel

`PFLevel 3` is `widen_core` at `n = 2` (sealed `widen_core_iff`). The thesis band reduction (`band_port`) gives it from the block
`lam‖p‖² ≤ Q(p)` on the even polynomials of degree `< 140` on `[−a, a]`, `a = log(7/2)/2`, cutoff `70` (`LevelSmall`, at
`lam = 10⁻¹²`). Here the block is proved: `Glue.hK_of_block` reduces it to the minorant `ℓ ≤ m − μ` on `(0, 70]`
(`Minorant.ell_le`), its integrability (`Moments`), the far-floor bound `0.161783327270 ≤ farFloor(7/2, 70)`
(`FarFloor.farFloor_seventy_ge`), and `0 ≤ dᵀBd` in the even Legendre coordinates, which `CertReal.block_psd_minorant` gives from
the data tables checked by `decide +kernel`.
-/

namespace RH.LevelThree.KernelBlock

/-- **The block at `lam = 10⁻¹²`.** -/
theorem hK_kernel :
    ∀ p ∈ RiemannHypothesis.FiniteCertificate.polySpace (RiemannHypothesis.WindowL2.halfWidth (7 / 2)) 70,
      (1 / 10 ^ 12 : ℝ) * ‖p‖ ^ 2
        ≤ RiemannHypothesis.WindowL2.quadForm (7 / 2) 70 (RiemannHypothesis.WindowL2.halfWidth (7 / 2)) p :=
  hK_of_block (ℓ := evalList minorantGlob minorantPieces) ell_le
    (integrableOn_evalList _ _ CertReal.good) farFloor_seventy_ge CertReal.block_psd_minorant

/-- **`PFLevel 3`**: the DAG's photon-free positivity at level 3, with every hypothesis of the band reduction proved. -/
theorem pfLevel_three_kernel_vendored : RH.Thesis.Transfer.PFLevel 3 :=
  RH.LevelThree.Band.pfLevel_three_of_block_small hK_kernel

end RH.LevelThree.KernelBlock
