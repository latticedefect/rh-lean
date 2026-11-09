-- VENDORED from intake/raw/plans_2026-11-08/level_three/kernel_block/KernelBlock/LevelSmall.lean@2bef2126 (whole file; commit 2bef2126, the kernel check of the 70 x 70 block, module LevelSmall): the module laid out at Gate A as Plans.Nov08.Lvl3LevelSmall, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Vendor.Nov08.Lvl3Scalars

/-!
# LevelSmall — `PFLevel 3` from the block at `lam = 10⁻¹²`

The kernel check certifies the block `lam‖p‖² ≤ Q(p)` at `lam = 10⁻¹²` (the block's smallest eigenvalue is `8.6·10⁻¹¹`, so this
leaves its entries room `8.5·10⁻¹¹`). The thesis band reduction needs, besides the block, the Schur condition
`crossConst² ≤ lam·(farFloor − tailLoss)`, which the proved `crossConst ≤ 10⁻⁷`, `farFloor ≥ 0.0338` and `tailLoss ≤ 10⁻¹⁷`
(`band_port/Scalars.lean`) give at this `lam` too (`hS_seventy_small`). With the other four scalar hypotheses of `Scalars`, the
block at `10⁻¹²` gives the DAG's `PFLevel 3` (`pfLevel_three_of_block_small`), which is `widen_core` at `n = 2`.
-/

set_option autoImplicit false

namespace RH.LevelThree.Band

open RiemannHypothesis.FiniteCertificate RiemannHypothesis.WindowL2

theorem hS_seventy_small :
    crossConst (halfWidth (7 / 2)) (7 / 2) 70 70 ^ 2 ≤
      (1 / 10 ^ 12) * (RiemannHypothesis.StabilityBand.farFloor (7 / 2) 70 - tailLoss (halfWidth (7 / 2)) (7 / 2) 70 70) := by
  have hC := crossConst_le
  have hC0 := crossConst_nonneg
  have hf := farFloor_ge
  have ht := tailLoss_le
  have h1 : crossConst (halfWidth (7 / 2)) (7 / 2) 70 70 ^ 2 ≤ (1 / 10 ^ 7) ^ 2 := pow_le_pow_left₀ hC0 hC 2
  have h2 : (1 / 10 ^ 7 : ℝ) ^ 2 ≤ (1 / 10 ^ 12) * (338 / 10000 - 1 / 10 ^ 17) := by norm_num
  have h3 : (1 / 10 ^ 12 : ℝ) * (338 / 10000 - 1 / 10 ^ 17) ≤
      (1 / 10 ^ 12) * (RiemannHypothesis.StabilityBand.farFloor (7 / 2) 70 - tailLoss (halfWidth (7 / 2)) (7 / 2) 70 70) := by
    gcongr
  linarith

/-- **`PFLevel 3` from the `70 × 70` block at `lam = 10⁻¹²`.** -/
theorem pfLevel_three_of_block_small
    (hK : ∀ p ∈ polySpace (halfWidth (7 / 2)) 70,
      (1 / 10 ^ 12 : ℝ) * ‖p‖ ^ 2 ≤ quadForm (7 / 2) 70 (halfWidth (7 / 2)) p) :
    RH.Thesis.Transfer.PFLevel 3 := by
  intro g hg _
  have hg' : RiemannHypothesis.IsWindow 3 g := ⟨hg.smooth, hg.even, hg.support⟩
  exact stability_band_of_finite (x := 7 / 2) (T := 70) (by norm_num) (by norm_num) 70 (by norm_num)
    hJ_seventy hJh_seventy hK hδ_seventy hS_seventy_small 3 (by norm_num) (by norm_num) g hg'

end RH.LevelThree.Band
