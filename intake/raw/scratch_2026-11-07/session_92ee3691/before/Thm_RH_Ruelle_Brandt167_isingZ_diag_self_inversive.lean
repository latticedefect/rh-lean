-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Brandt167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang on the Brandt 167 graph) :: ClassicalRH.LeeYang.Brandt167.isingZ_diag_self_inversive
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Brandt167.lean; laid out at the pin as module Plans.Nov01.Ruelle.Brandt167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_Brandt167_isingZ_diag_self_inversive
import Definitions.Def_RH_Ruelle_Brandt167
import Definitions.Def_RH_Ruelle_Proof
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.Brandt167

noncomputable section
open Complex RH.Ruelle.Proof

/-- **Self-inversivity of the diagonal Ising partition function**, for real symmetric `J`.
    Proved directly from the `Finset`-sum definition: pairing each `S` with its complement
    `Sᶜ` uses only `J`'s symmetry (`isingWeight_compl`) and elementary power arithmetic
    (`pow_sub₀`). This is the hypothesis `zeros_on_unit_circle` needs. -/
@[blueprint "thm:rh-ruelle-brandt167-isingz-diag-self-inversive"]
theorem isingZ_diag_self_inversive (n : ℕ) (J : Fin n → Fin n → ℝ)
    (hJ_symm : ∀ i j, J i j = J j i) (β : ℝ) :
    ∀ z : ℂ, z ≠ 0 →
      isingZ_diag n J β z = z ^ n * conj (isingZ_diag n J β (1 / conj z)) := by p2m_exact_reverting @P2MW.S_RH_Ruelle_Brandt167_isingZ_diag_self_inversive.solution

end

end RH.Ruelle.Brandt167
