-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.nondegOn_iff_energy
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_nondegOn_iff_energy
import Definitions.Def_RH_DoorsMisc_Flips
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

/-- **A flip is a zero of the photon energy or a singular `A`.** For symmetric `A` with a photon `x₀` of a nonzero pole vector `c`, the form is nondegenerate on `c^⊥` exactly when `A` is nonsingular and the photon energy `c·x₀` is nonzero. Proof path: riemannHypothesis_of_widen_core (through widen_core), along the dilation path of RH.Flips from the level-2 base photonFree_le_two — the degeneracies (flips) of the dilation-path argument are the points where the path Gram matrix becomes singular or the photon energy vanishes. -/
@[blueprint "thm:rh-zqswitch-onewindow-nondegon-iff-energy"]
theorem nondegOn_iff_energy {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c x₀ : ι → ℝ) (hx : A *ᵥ x₀ = c)
    (hc : c ≠ 0) :
    RH.Flips.NondegOn A c ↔ (∀ z, A *ᵥ z = 0 → z = 0) ∧ c ⬝ᵥ x₀ ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_nondegOn_iff_energy.solution

end

end RH.ZQSwitch.OneWindow
