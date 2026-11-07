-- GENERATED statement from intake/raw/plans_2026-11-01/flips/Flips.lean@0c52d23a (whole file; commit 0c52d23a, dilation-Galerkin reduction of widen_core) :: RH.Flips.comp_eq_zero
-- (intake copy intake/raw/plans_2026-11-01/flips/Flips.lean; laid out at the pin as module Plans.Nov01.Flips = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Flips_comp_eq_zero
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

/-- If `c ≠ 0`, `PSDOn A c` and `comp A c v = 0`, then `c ⬝ᵥ v = 0` and `v ⬝ᵥ (A *ᵥ v) = 0`. Proof path: widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n) — the principle that along a continuous path of symmetric matrices, definiteness on the orthogonal complement of c is lost only through degeneracy. -/
@[blueprint "thm:rh-flips-comp-eq-zero"]
theorem comp_eq_zero {A : Matrix ι ι ℝ} {c : ι → ℝ} (hc : c ≠ 0) (hpsd : PSDOn A c) {v : ι → ℝ}
    (h : comp A c v = 0) : c ⬝ᵥ v = 0 ∧ v ⬝ᵥ (A *ᵥ v) = 0 := by p2m_exact_reverting @P2MW.S_RH_Flips_comp_eq_zero.solution

end

end RH.Flips
