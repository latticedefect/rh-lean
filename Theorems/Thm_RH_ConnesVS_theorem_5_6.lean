-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.theorem_5_6
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_theorem_5_6
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Interval.Finset.Defs

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a positive semidefinite trigonometric-form matrix on {-N..N} whose kernel is the line through an even nonzero ξ, all roots of Ppoly are real and the Fourier transform `trigFT` has only real zeros. -/
@[blueprint "thm:rh-connesvs-theorem-5-6"]
theorem theorem_5_6 (N : ℕ) (Q : Matrix (Idx N) (Idx N) ℝ) (a b : Idx N → ℝ)
    (hform : IsTrigForm N Q a b) (hQ : Q.PosSemidef) (ξ : Idx N → ℝ) (hξ : Q *ᵥ ξ = 0)
    (hker : ∀ v : Idx N → ℝ, Q *ᵥ v = 0 → ∃ c : ℝ, v = c • ξ) (hξ0 : ξ ≠ 0)
    (hev : ∀ i, ξ i.neg = ξ i) :
    (∀ s : ℂ, Ppoly (fun i : Idx N => ((i.1 : ℤ) : ℝ)) ξ s = 0 → s.im = 0) ∧
    (∀ z : ℂ, trigFT (fun i : Idx N => i.1) ξ z = 0 → z.im = 0) := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_theorem_5_6.solution

end

end RH.ConnesVS
