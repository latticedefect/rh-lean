-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.inv_energy_attained
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_inv_energy_attained
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- For a photon `x₀` (`A x₀ = c`) of nonzero energy `R`, the value `1/R` on `{c·u = 1}` is attained at `x₀ / R`: `c·(x₀/R) = 1` and `(x₀/R)ᵀA(x₀/R) = 1/R`. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — with photon-free positivity, 1/R is the minimum of the photon-free form over the pole hyperplane, and for R < 0 the energy margin R ≤ -1/2 is that minimum being ≥ -2. -/
@[blueprint "thm:rh-zqswitch-onewindow-inv-energy-attained"]
theorem inv_energy_attained {A : Matrix ι ι ℝ} (c x₀ : ι → ℝ) (hx : A *ᵥ x₀ = c) (hR : c ⬝ᵥ x₀ ≠ 0) :
    c ⬝ᵥ ((1 / (c ⬝ᵥ x₀)) • x₀) = 1 ∧
      ((1 / (c ⬝ᵥ x₀)) • x₀) ⬝ᵥ (A *ᵥ ((1 / (c ⬝ᵥ x₀)) • x₀)) = 1 / (c ⬝ᵥ x₀) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_inv_energy_attained.solution

end

end RH.ZQSwitch.OneWindow
