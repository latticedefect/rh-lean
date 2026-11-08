-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/PrimonFerromagnet.lean@3fa75e06 (whole file; commit 3fa75e06, the primon ferromagnet) :: RHClose.PrimonFerromagnet.primonZ_zero_coupling
-- (intake copy intake/raw/plans_2026-11-01/ruelle/PrimonFerromagnet.lean; laid out at the pin as module Plans.Nov01.Ruelle.PrimonFerromagnet = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_PrimonFerromagnet_primonZ_zero_coupling
import Definitions.Def_RH_LeeYangDoors_PrimonFerromagnet
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.PrimonFerromagnet

noncomputable section
open Complex

/-- With `J = 0` the ferromagnet is the free gas `∏ (1 + p_i^{½-s})` (S19 in the normalized
fugacity): `isingZ` with zero coupling is `Σ_S ∏_{i∈S} z_i`, i.e. `Finset.prod_one_add`. -/
@[blueprint "thm:rh-ruelle-primonferromagnet-primonz-zero-coupling"]
theorem primonZ_zero_coupling (n : ℕ) (β : ℝ) (p : Fin n → ℝ) (s : ℂ) :
    primonZ n (fun _ _ => 0) β p s = ∏ i, (1 + (p i : ℂ) ^ ((1 / 2 : ℂ) - s)) := by p2m_exact_reverting @P2MW.S_RH_Ruelle_PrimonFerromagnet_primonZ_zero_coupling.solution

end

end RH.Ruelle.PrimonFerromagnet
