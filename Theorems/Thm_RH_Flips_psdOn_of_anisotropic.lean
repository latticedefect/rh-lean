-- GENERATED statement from intake/raw/plans_2026-11-01/flips/Flips.lean@0c52d23a (whole file; commit 0c52d23a, dilation-Galerkin reduction of widen_core) :: RH.Flips.psdOn_of_anisotropic
-- (intake copy intake/raw/plans_2026-11-01/flips/Flips.lean; laid out at the pin as module Plans.Nov01.Flips = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Flips_psdOn_of_anisotropic
import Definitions.Def_RH_DoorsMisc_Flips
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Flips

section
open Matrix
variable {ι : Type*} [Fintype ι]

/-- If no nonzero vector of c^⊥ is isotropic for A and some vector of c^⊥ has positive square, then A is positive semidefinite on c^⊥. Proof path: widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n) — the principle that along a continuous path of symmetric matrices, definiteness on the orthogonal complement of c is lost only through degeneracy. -/
@[blueprint "thm:rh-flips-psdon-of-anisotropic"]
theorem psdOn_of_anisotropic (A : Matrix ι ι ℝ) (c : ι → ℝ)
    (haniso : ∀ w, c ⬝ᵥ w = 0 → w ≠ 0 → w ⬝ᵥ (A *ᵥ w) ≠ 0)
    (w₀ : ι → ℝ) (hw₀ : c ⬝ᵥ w₀ = 0) (hpos : 0 < w₀ ⬝ᵥ (A *ᵥ w₀)) : PSDOn A c := by p2m_exact_reverting @P2MW.S_RH_Flips_psdOn_of_anisotropic.solution

end

end RH.Flips
