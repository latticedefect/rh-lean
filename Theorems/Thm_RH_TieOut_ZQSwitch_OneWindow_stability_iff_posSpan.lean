-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.ZQSwitch.OneWindow.stability_iff_posSpan
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_ZQSwitch_OneWindow_stability_iff_posSpan
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.ZQSwitch.OneWindow.stability_iff_posSpan`; its other side comes from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_stability`. On the proof path it ties `RH.ZQSwitch.OneWindow.stability_iff_posSpan` to the root's statement. -/
@[blueprint "thm:rh-tieout-zqswitch-onewindow-stability-iff-posspan"]
theorem RH.TieOut.ZQSwitch.OneWindow.stability_iff_posSpan (h : RiemannHypothesis) :
    ∀ (x : ℝ),
      1 < x →
        ∀ (N : ℕ) (φ : Fin N → ℝ → ℝ), (∀ (i : Fin N), RH.Thesis.IsWindow x (φ i)) → RH.ConnectWeil.PosSpan x φ := by p2m_exact_reverting @P2MW.S_RH_TieOut_ZQSwitch_OneWindow_stability_iff_posSpan.solution

end
