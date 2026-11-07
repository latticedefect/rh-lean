-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.pfMat_option_iff
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_pfMat_option_iff
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- **One window at a time, for the Weil form.** For windows `ψ` indexed by `Option ι` (a span `ψ ∘ some` and one new window `ψ none`) and `w` the Galerkin representer of the new window in the old Gram matrix `A₀`, `PFMat x ψ` (photon-free positivity of `weilForm x` on the enlarged span) is exactly the scalar test `0 ≤ uᵀA₀u + t² s` whenever `c·u + t δ = 0`, with `c` the old pole vector, `s` the Schur complement and `δ = M₀(ψ none) - c·w` the pole defect. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the one-window step: widen_core at n becomes one Schur-complement test per added window. -/
@[blueprint "thm:rh-zqswitch-onewindow-pfmat-option-iff"]
theorem pfMat_option_iff {y : ℝ} {ψ : Option ι → ℝ → ℝ} (hψ : ∀ o, RH.Thesis.IsWindow y (ψ o)) (x : ℝ)
    (w : ι → ℝ) (hw : RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ w = fun i => RH.ConnectWeil.gram x ψ (some i) none) :
    RH.ConnectWeil.PFMat x ψ ↔ ∀ (u : ι → ℝ) (t : ℝ),
      RH.ConnectWeil.poleVec (fun i => ψ (some i)) ⬝ᵥ u +
          t * (RH.Thesis.poleMoment (ψ none) - RH.ConnectWeil.poleVec (fun i => ψ (some i)) ⬝ᵥ w) = 0 →
        0 ≤ u ⬝ᵥ (RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ u) +
          t ^ 2 * (RH.ConnectWeil.gram x ψ none none - w ⬝ᵥ (RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ w)) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_pfMat_option_iff.solution

end

end RH.ZQSwitch.OneWindow
