-- VENDORED from intake/raw/plans_2026-11-10/band_level/BandLevel.lean@ae353323 (whole file; commit ae353323, the band theorem at x = 7/2 in the DAG's definitions): the module laid out at Gate A as Plans.Nov10.BandLevel, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit59. Do not edit; regenerate.
import Vendor.Nov08.Lvl3LevelThree
import Definitions.Def_RH_Thesis_Transfer

/-!
# The band theorem at `x = 7/2`, in the DAG's definitions

The level-3 proof (`RH.LevelThree.KernelBlock.pfLevel_three_kernel`) applies the thesis band reduction
`stability_band_of_finite` at `x = 7/2`, `T = 70`, `J = 70` with the kernel-checked block `hK_kernel` and then reads the
conclusion at the single level `y = 3`, with the pole condition unused. The reduction concludes more: the whole Weil form
(pole term included) is nonnegative on every window of every level `1 < y ≤ 7/2`. These two theorems state that in the
DAG's `RH.Thesis.IsWindow` and `RH.Thesis.weilForm` (the thesis's are token for token the same).
-/

namespace RH.LevelThree.Band.Wire

/-- For every level `1 < y ≤ 7/2`, `0 ≤ weilForm y g` for every window `g` of level `y` (no pole-moment condition).
Proof path: rh_of_allLevels and riemannHypothesis_of_widen_core (positivity at every level implies RH) — the levels up to
`7/2` hold outright, the whole form included, which is the case `n = 2` of the widening step and more. -/
theorem weilForm_nonneg_of_le_seven_halves_vendored {y : ℝ} (hy : 1 < y) (hy' : y ≤ 7 / 2) (g : ℝ → ℝ)
    (hg : RH.Thesis.IsWindow y g) : 0 ≤ RH.Thesis.weilForm y g :=
  RiemannHypothesis.FiniteCertificate.stability_band_of_finite (x := 7 / 2) (T := 70) (by norm_num) (by norm_num) 70
    (by norm_num) RH.LevelThree.Band.hJ_seventy RH.LevelThree.Band.hJh_seventy RH.LevelThree.KernelBlock.hK_kernel
    RH.LevelThree.Band.hδ_seventy RH.LevelThree.Band.hS_seventy_small y hy hy' g ⟨hg.smooth, hg.even, hg.support⟩

/-- For every level `1 < y ≤ 7/2`, photon-free positivity `PFLevel y` holds. Proof path: riemannHypothesis_of_widen_core
(the widening step at every `n ≥ 2` implies RH) — photon-free positivity on the whole band `(1, 7/2]`, through
weilForm_nonneg_of_le_seven_halves. -/
theorem pfLevel_of_le_seven_halves_vendored {y : ℝ} (hy : 1 < y) (hy' : y ≤ 7 / 2) : RH.Thesis.Transfer.PFLevel y :=
  fun g hg _ => weilForm_nonneg_of_le_seven_halves_vendored hy hy' g hg

end RH.LevelThree.Band.Wire
