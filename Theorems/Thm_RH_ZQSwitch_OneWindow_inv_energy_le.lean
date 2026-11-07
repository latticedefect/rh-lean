-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.inv_energy_le
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_inv_energy_le
import Definitions.Def_RH_ZQSwitch_OneWindow
import Mathlib.Algebra.Group.Defs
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

/-- **The photon energy is a minimum.** With photon-free positivity and a photon of nonzero energy `R`, the form is `≥ 1/R` on `{c·u = 1}`. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — 1/R bounds the photon-free form below on the pole hyperplane {c·u = 1}, so for R < 0 the energy margin R ≤ -1/2 is that bound being ≥ -2. -/
@[blueprint "thm:rh-zqswitch-onewindow-inv-energy-le"]
theorem inv_energy_le {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c x₀ : ι → ℝ) (hx : A *ᵥ x₀ = c)
    (hR : c ⬝ᵥ x₀ ≠ 0) (hPF : PFM A c) (u : ι → ℝ) (hu : c ⬝ᵥ u = 1) :
    1 / (c ⬝ᵥ x₀) ≤ u ⬝ᵥ (A *ᵥ u) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_inv_energy_le.solution

end

end RH.ZQSwitch.OneWindow
