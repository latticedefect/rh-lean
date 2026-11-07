-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.real_roots_of_ker
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_real_roots_of_ker
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If Q is positive semidefinite with (x_i-x_j)Q_ij = b_i-b_j and one-dimensional kernel spanned by ξ with Σξ=1, then every complex root of Ppoly x ξ is real. -/
@[blueprint "thm:rh-connesvs-real-roots-of-ker"]
theorem real_roots_of_ker (x b : ι → ℝ) (Q : Matrix ι ι ℝ) (hQ : Q.PosSemidef)
    (hcomm : ∀ i j, (x i - x j) * Q i j = b i - b j) (ξ : ι → ℝ) (hξ : Q *ᵥ ξ = 0)
    (hker : ∀ v : ι → ℝ, Q *ᵥ v = 0 → ∃ c : ℝ, v = c • ξ) (hsum : ∑ i, ξ i = 1) :
    ∀ s : ℂ, Ppoly x ξ s = 0 → s.im = 0 := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_real_roots_of_ker.solution

end

end RH.ConnesVS
