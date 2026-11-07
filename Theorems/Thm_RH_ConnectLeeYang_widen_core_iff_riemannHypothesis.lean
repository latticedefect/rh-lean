-- GENERATED statement from intake/raw/plans_2026-11-01/connect_leeyang/Composites.lean@3fa75e06 (whole file; commit 3fa75e06, the stage door through the hub, and onto widen_core) :: RH.ConnectLeeYang.widen_core_iff_riemannHypothesis
-- (intake copy intake/raw/plans_2026-11-01/connect_leeyang/Composites.lean; laid out at the pin as module Plans.Nov01.ConnectLeeYang.Composites = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectLeeYang_widen_core_iff_riemannHypothesis
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic

namespace RH.ConnectLeeYang

section
open Filter RH.Thesis

/-- The statement that `0 ≤ weilForm n g` for all `n ≥ 2` with photon-free positivity at level `n` and every level-`(n+1)` window `g` with zero pole moment is equivalent to the Riemann Hypothesis. Proof path: riemannHypothesis_of_widen_core (the widening step 0 ≤ weilForm n g for every integer n ≥ 2 with photon-free positivity at level n and every pole-free level-(n+1) window g implies RH) — the converse direction: the widening step for all n is equivalent to RH. -/
@[blueprint "thm:rh-connectleeyang-widen-core-iff-riemannhypothesis"]
theorem widen_core_iff_riemannHypothesis :
    (∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) ↔
      _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_ConnectLeeYang_widen_core_iff_riemannHypothesis.solution

end

end RH.ConnectLeeYang
