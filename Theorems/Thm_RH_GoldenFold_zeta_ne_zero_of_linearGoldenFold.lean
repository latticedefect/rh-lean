-- GENERATED statement from intake/raw/plans_2026-11-06/golden_fold/GoldenFoldVacuous.lean@aec2e5fc (whole file; commit aec2e5fc, the sealed golden-fold door is Weil positivity; the linear-fold door) :: RH.GoldenFold.zeta_ne_zero_of_linearGoldenFold
-- (intake copy intake/raw/plans_2026-11-06/golden_fold/GoldenFoldVacuous.lean; laid out at the pin as module Plans.Nov06.GoldenFoldVacuous = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GoldenFold_zeta_ne_zero_of_linearGoldenFold
import Definitions.Def_RH_Lattice_GoldenFoldVacuous
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.GoldenFold

section
open RH.Thesis

/-- For any `F : LinearGoldenFold Hp Hm` (linear `A x`, linear `K x` with `‖K x v‖ ≤ φ⁻¹ ‖v‖` for `x > 1`, and `weilForm x g = ‖A x g‖^2 - ‖K x (A x g)‖^2` on level-`x` windows), `riemannZeta s ≠ 0` for every `s` with `1/2 < s.re`. -/
@[blueprint "thm:rh-goldenfold-zeta-ne-zero-of-lineargoldenfold"]
theorem zeta_ne_zero_of_linearGoldenFold {Hp Hm : Type*} [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
    [NormedAddCommGroup Hm] [InnerProductSpace ℝ Hm] (F : LinearGoldenFold Hp Hm) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_GoldenFold_zeta_ne_zero_of_linearGoldenFold.solution

end

end RH.GoldenFold
