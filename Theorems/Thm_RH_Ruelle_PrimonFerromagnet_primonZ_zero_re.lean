-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/PrimonFerromagnet.lean@3fa75e06 (whole file; commit 3fa75e06, the primon ferromagnet) :: RHClose.PrimonFerromagnet.primonZ_zero_re
-- (intake copy intake/raw/plans_2026-11-01/ruelle/PrimonFerromagnet.lean; laid out at the pin as module Plans.Nov01.Ruelle.PrimonFerromagnet = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_PrimonFerromagnet_primonZ_zero_re
import Definitions.Def_RH_LeeYangDoors_PrimonFerromagnet
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.PrimonFerromagnet

noncomputable section
open Complex

/-- **Every ferromagnet on the primes is Lee–Yang on the critical line:** a zero of `primonZ`
has `Re s = ½`. -/
@[blueprint "thm:rh-ruelle-primonferromagnet-primonz-zero-re"]
theorem primonZ_zero_re (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJnn : ∀ i j, 0 ≤ J i j) (hJsymm : ∀ i j, J i j = J j i)
    (p : Fin n → ℝ) (hp : ∀ i, 1 < p i) (s : ℂ) (h : primonZ n J β p s = 0) :
    s.re = 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_PrimonFerromagnet_primonZ_zero_re.solution

end

end RH.Ruelle.PrimonFerromagnet
