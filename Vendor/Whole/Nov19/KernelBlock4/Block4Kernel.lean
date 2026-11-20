-- VENDORED from intake/raw/plans_2026-11-19/block4_kernel/KernelBlock4/Block4Kernel.lean@f154a590d (whole file, sealed as it is; source sha256 b75fb907ee3270a41cacc1aefaf4e7f5999c2f64cfcbc241bbf310c0131fa4fe): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Vendor.Whole.Nov19.KernelBlock4.CertReal
import Vendor.Whole.Nov19.KernelBlock4.Glue
import Vendor.Whole.Nov19.KernelBlock4.Minorant
import Vendor.Whole.Nov19.KernelBlock4.FarFloor
import Vendor.Whole.Nov18.BandFour

/-!
# Block4Kernel — the level-4 block `Block4`, checked by the kernel, and `widen_core` at `n = 3`

`Block4` (`RH.LevelFour.Band`) is `10⁻⁴⁰‖p‖² ≤ Q(p)` on the even polynomials of degree `< 300` on `[−log 2, log 2]`, `Q` the band
head form at `x = 4`, `T = 130`. `Glue.hK_of_block` reduces it to the minorant `ℓ ≤ m − μ` on `(0, 130]` (`Minorant.ell_le`), its
integrability (`Moments`), the far-floor bound `0.08768139331384 ≤ farFloor 4 130` (`FarFloor.farFloor_onethirty_ge`) and
`0 ≤ dᵀBd` in the even Legendre coordinates (`CertReal.block_psd_minorant`, from the tables checked by `decide +kernel`). On the
proof path `Block4` is the input of `widen_core_three_of_block`, the case `n = 3` of `widen_core_ge_three`.
-/

namespace RH.LevelFour.KernelBlock

/-- **The level-4 block**, with every input proved. -/
theorem block4_kernel : RH.LevelFour.Band.Block4 :=
  hK_of_block (ℓ := evalList minorantGlob minorantPieces) ell_le (integrableOn_evalList _ _ CertReal.good)
    farFloor_onethirty_ge CertReal.block_psd_minorant

/-- **`widen_core` at `n = 3`**: `weilForm 3 ≥ 0` on pole-free windows of level 4, the first case of the open statement
`RH.Stitch.TransferStep.widen_core_ge_three`. -/
theorem widen_core_three :
    ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((3 : ℕ) + 1 : ℝ) g → RH.Thesis.poleMoment g = 0 →
      0 ≤ RH.Thesis.weilForm ((3 : ℕ) : ℝ) g :=
  RH.LevelFour.Band.widen_core_three_of_block block4_kernel

end RH.LevelFour.KernelBlock
