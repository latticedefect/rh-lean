-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.ZQSwitch.OneWindow.mathlibRH_iff_energy
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_ZQSwitch_OneWindow_mathlibRH_iff_energy
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_ZQSwitch_OneWindow
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.ZQSwitch.OneWindow.mathlibRH_iff_energy`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.ZQSwitch.OneWindow.mathlibRH_iff_energy` to the root's statement. -/
@[blueprint "thm:rh-tieout-zqswitch-onewindow-mathlibrh-iff-energy"]
theorem RH.TieOut.ZQSwitch.OneWindow.mathlibRH_iff_energy (h : RiemannHypothesis) :
    ∀ (x : ℝ),
      1 < x →
        ∀ (N : ℕ) (φ : Fin N → ℝ → ℝ),
          (∀ (i : Fin N), RH.Thesis.IsWindow x (φ i)) →
            RH.ConnectWeil.PFMat x φ ∧
              RH.ZQSwitch.OneWindow.EnergyMargin (RH.ConnectWeil.gram x φ) (RH.ConnectWeil.poleVec φ) := by p2m_exact_reverting @P2MW.S_RH_TieOut_ZQSwitch_OneWindow_mathlibRH_iff_energy.solution

end
