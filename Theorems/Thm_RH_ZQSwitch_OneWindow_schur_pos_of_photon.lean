-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.schur_pos_of_photon
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_schur_pos_of_photon
import Definitions.Def_RH_ZQSwitch_OneWindow
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- If the old block `A` has a negative direction `u₀` (`u₀ᵀAu₀ < 0`; a photon of negative energy is one) and `δ ≠ 0`, photon-free positivity after adding the window forces a strictly positive Schur complement `s > 0`. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the one-window step: the sign of the Schur complement when the old span has a negative direction. -/
@[blueprint "thm:rh-zqswitch-onewindow-schur-pos-of-photon"]
theorem schur_pos_of_photon (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ)
    (hG : ∀ i, G none (some i) = G (some i) none) (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : (G.submatrix some some) *ᵥ w = fun i => G (some i) none)
    (hδ : c none - (fun i => c (some i)) ⬝ᵥ w ≠ 0) (hPF : PFM G c)
    (u₀ : ι → ℝ) (hu₀ : u₀ ⬝ᵥ ((G.submatrix some some) *ᵥ u₀) < 0) :
    0 < G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_schur_pos_of_photon.solution

end

end RH.ZQSwitch.OneWindow
