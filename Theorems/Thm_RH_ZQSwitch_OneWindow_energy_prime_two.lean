-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.energy_prime_two
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_energy_prime_two
import Definitions.Def_RH_ZQSwitch_OneWindow
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- **How far the prime 2 moves the photon energy.** On the same windows, switching on the prime 2 changes the photon energy by `2 (log 2/√2) · x₁ᵀ (prime2Mat φ) x₀`, the cross-autocorrelation at `log 2` of the photons before and after. This is the exact local change at the prime 2. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — the change of the photon energy of a span when the prime 2 is switched on, for the energy margin of level-2 spans in the base case of the margin chain. -/
@[blueprint "thm:rh-zqswitch-onewindow-energy-prime-two"]
theorem energy_prime_two {y : ℝ} {φ : ι → ℝ → ℝ} (hφ : ∀ i, RH.Thesis.IsWindow y (φ i))
    (x₀ x₁ : ι → ℝ) (h₀ : RH.ConnectWeil.gram (3 / 2) φ *ᵥ x₀ = RH.ConnectWeil.poleVec φ)
    (h₁ : RH.ConnectWeil.gram 2 φ *ᵥ x₁ = RH.ConnectWeil.poleVec φ) :
    RH.ConnectWeil.poleVec φ ⬝ᵥ x₁ - RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ =
      2 * (Real.log 2 / Real.sqrt 2) * (x₁ ⬝ᵥ (prime2Mat φ *ᵥ x₀)) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_energy_prime_two.solution

end

end RH.ZQSwitch.OneWindow
