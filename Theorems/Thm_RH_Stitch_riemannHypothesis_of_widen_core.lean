-- GENERATED statement from intake/raw/plans_2026-11-01/stitch/WidenCore.lean@17f6482 (whole file; namespaces RH.Stitch.TransferStep and RH.Stitch) :: RH.Stitch.riemannHypothesis_of_widen_core
-- (intake copy intake/raw/plans_2026-11-01/stitch/WidenCore.lean; laid out at the pin as module Plans.Nov01.WidenCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit22 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Stitch_riemannHypothesis_of_widen_core
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Stitch

section
open RH.Thesis

/-- **RH from the integer widening step.** The stitched proof with its one hole as a hypothesis: if, for every integer
`n ≥ 2`, photon-free positivity at level `n` gives `0 ≤ weilForm n g` on every pole-free window `g` of level `n + 1`, then
Mathlib's `RiemannHypothesis` holds. -/
@[blueprint "thm:rh-stitch-riemannhypothesis-of-widen-core"]
theorem riemannHypothesis_of_widen_core
    (hcore : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Stitch_riemannHypothesis_of_widen_core.solution

end

end RH.Stitch
