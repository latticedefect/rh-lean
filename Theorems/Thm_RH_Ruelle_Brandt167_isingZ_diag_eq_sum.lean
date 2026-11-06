-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Brandt167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang on the Brandt 167 graph) :: ClassicalRH.LeeYang.Brandt167.isingZ_diag_eq_sum
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Brandt167.lean; laid out at the pin as module Plans.Nov01.Ruelle.Brandt167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_Brandt167_isingZ_diag_eq_sum
import Definitions.Def_RH_Ruelle_Brandt167
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.Brandt167

noncomputable section
open Complex

/-- The one-variable partition function `isingZ_diag n J β z` equals `Σ_S z^|S| * isingWeight n J β S`. -/
@[blueprint "thm:rh-ruelle-brandt167-isingz-diag-eq-sum"]
theorem isingZ_diag_eq_sum (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (z : ℂ) :
    isingZ_diag n J β z =
      (Finset.univ : Finset (Finset (Fin n))).sum
        fun S => z ^ S.card * (isingWeight n J β S : ℂ) := by p2m_exact_reverting @P2MW.S_RH_Ruelle_Brandt167_isingZ_diag_eq_sum.solution

end

end RH.Ruelle.Brandt167
