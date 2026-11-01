-- GENERATED statement from intake/raw/plans_2026-11-01/banach/BanachWiden.lean@161d30e (whole file; namespace RH.Thesis.BanachWiden; imports the vendored unit-22 module Vendor.Nov01.WidenCore) :: RH.Thesis.BanachWiden.riemannHypothesis_of_fixedPoint_approx
-- (intake copy intake/raw/plans_2026-11-01/banach/BanachWiden.lean; laid out at the pin as module Plans.Nov01.BanachWiden = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_BanachWiden_riemannHypothesis_of_fixedPoint_approx
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting

namespace RH.Thesis.BanachWiden

section
open RH.Thesis

/-- **Literal Banach-map route to RH**: the discrepancies are iterates of one contraction fixing `0`. -/
@[blueprint "thm:thesis-banachwiden-riemannhypothesis-of-fixedpoint-approx"]
theorem riemannHypothesis_of_fixedPoint_approx
    (Q : ℕ → ℕ → (ℝ → ℝ) → ℝ)
    (hpos : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → ∀ k, 0 ≤ Q n k g)
    (hfix : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ K : NNReal, ∃ T : ℝ → ℝ, ContractingWith K T ∧ T 0 = 0 ∧
        ∀ k, Q n (k + 1) g - weilForm (n : ℝ) g = T (Q n k g - weilForm (n : ℝ) g)) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Thesis_BanachWiden_riemannHypothesis_of_fixedPoint_approx.solution

end

end RH.Thesis.BanachWiden
