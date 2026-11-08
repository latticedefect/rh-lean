-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/PrimonFerromagnet.lean@3fa75e06 (whole file; commit 3fa75e06, the primon ferromagnet) :: RHClose.PrimonFerromagnet.norm_primeFugacity
-- (intake copy intake/raw/plans_2026-11-01/ruelle/PrimonFerromagnet.lean; laid out at the pin as module Plans.Nov01.Ruelle.PrimonFerromagnet = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_PrimonFerromagnet_norm_primeFugacity
import Definitions.Def_RH_LeeYangDoors_PrimonFerromagnet
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.PrimonFerromagnet

noncomputable section
open Complex

/-- `‖p^{½-s}‖ = p^{½ - Re s}` for `p > 0` (`Complex.norm_cpow_eq_rpow_re_of_pos`). -/
@[blueprint "thm:rh-ruelle-primonferromagnet-norm-primefugacity"]
theorem norm_primeFugacity {n : ℕ} (p : Fin n → ℝ) (s : ℂ) (i : Fin n) (hp : 0 < p i) :
    ‖primeFugacity p s i‖ = (p i) ^ (1 / 2 - s.re) := by p2m_exact_reverting @P2MW.S_RH_Ruelle_PrimonFerromagnet_norm_primeFugacity.solution

end

end RH.Ruelle.PrimonFerromagnet
