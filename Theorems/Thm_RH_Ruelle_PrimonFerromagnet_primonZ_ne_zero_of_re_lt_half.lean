-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/PrimonFerromagnet.lean@3fa75e06 (whole file; commit 3fa75e06, the primon ferromagnet) :: RHClose.PrimonFerromagnet.primonZ_ne_zero_of_re_lt_half
-- (intake copy intake/raw/plans_2026-11-01/ruelle/PrimonFerromagnet.lean; laid out at the pin as module Plans.Nov01.Ruelle.PrimonFerromagnet = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_PrimonFerromagnet_primonZ_ne_zero_of_re_lt_half
import Definitions.Def_RH_LeeYangDoors_PrimonFerromagnet
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.PrimonFerromagnet

noncomputable section
open Complex

/-- `Re s < ½` puts every fugacity outside the unit disc: `isingZ_ne_zero_of_norm_gt_one`. -/
@[blueprint "thm:rh-ruelle-primonferromagnet-primonz-ne-zero-of-re-lt-half"]
theorem primonZ_ne_zero_of_re_lt_half (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJnn : ∀ i j, 0 ≤ J i j) (hJsymm : ∀ i j, J i j = J j i)
    (p : Fin n → ℝ) (hp : ∀ i, 1 < p i) (s : ℂ) (hs : s.re < 1 / 2) :
    primonZ n J β p s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_PrimonFerromagnet_primonZ_ne_zero_of_re_lt_half.solution

end

end RH.Ruelle.PrimonFerromagnet
