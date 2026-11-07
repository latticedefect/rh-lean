-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.energy_change
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_energy_change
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

/-- **Exact change of the photon energy.** For two forms `A₀`, `A₁` (`A₁` symmetric) with photons `x₀`, `x₁` of the same pole vector, `R₁ - R₀ = -x₁ᵀ(A₁ - A₀)x₀`. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — the exact change of the photon energy of a span between two Gram matrices, for the energy margin in the base case of the margin chain. -/
@[blueprint "thm:rh-zqswitch-onewindow-energy-change"]
theorem energy_change {A₀ A₁ : Matrix ι ι ℝ} (hA₁ : A₁.IsSymm) (c x₀ x₁ : ι → ℝ)
    (h₀ : A₀ *ᵥ x₀ = c) (h₁ : A₁ *ᵥ x₁ = c) :
    c ⬝ᵥ x₁ - c ⬝ᵥ x₀ = -(x₁ ⬝ᵥ ((A₁ - A₀) *ᵥ x₀)) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_energy_change.solution

end

end RH.ZQSwitch.OneWindow
