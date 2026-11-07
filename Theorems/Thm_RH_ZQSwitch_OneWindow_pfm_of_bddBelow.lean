-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.pfm_of_bddBelow
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_pfm_of_bddBelow
import Definitions.Def_RH_ZQSwitch_OneWindow
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- **Photon-free positivity from boundedness on the pole hyperplane.** For symmetric `A` and `c ≠ 0`: if the form is bounded below on `{c·u = 1}` (`M₀ = 1`), it is photon-free positive: a negative photon-free direction drives the form to `-∞` along the hyperplane. Proof path: riemannHypothesis_of_widen_core (through widen_core) — the matrix step of the lower-bound criterion for widen_core. -/
@[blueprint "thm:rh-zqswitch-onewindow-pfm-of-bddbelow"]
theorem pfm_of_bddBelow {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c : ι → ℝ) (hc : c ≠ 0)
    (h : ∃ m : ℝ, ∀ u, c ⬝ᵥ u = 1 → m ≤ u ⬝ᵥ (A *ᵥ u)) : PFM A c := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_pfm_of_bddBelow.solution

end

end RH.ZQSwitch.OneWindow
