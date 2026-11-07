-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.theorem_5_6_eig
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_theorem_5_6_eig
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.RCLike.Basic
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
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Interval.Finset.Defs

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a Hermitian trigonometric-form matrix with a simple minimal eigenvalue lam and even eigenvector ξ, Ppoly has only real roots and trigFT has only real zeros. -/
@[blueprint "thm:rh-connesvs-theorem-5-6-eig"]
theorem theorem_5_6_eig (N : ℕ) (Q : Matrix (Idx N) (Idx N) ℝ) (a b : Idx N → ℝ)
    (hform : IsTrigForm N Q a b) (hH : Q.IsHermitian) (lam : ℝ)
    (hlam : ∀ i, lam ≤ hH.eigenvalues i) (ξ : Idx N → ℝ) (hξ : Q *ᵥ ξ = lam • ξ) (hξ0 : ξ ≠ 0)
    (hsimple : ∀ v : Idx N → ℝ, Q *ᵥ v = lam • v → ∃ c : ℝ, v = c • ξ)
    (hev : ∀ i, ξ i.neg = ξ i) :
    (∀ s : ℂ, Ppoly (fun i : Idx N => ((i.1 : ℤ) : ℝ)) ξ s = 0 → s.im = 0) ∧
    (∀ z : ℂ, trigFT (fun i : Idx N => i.1) ξ z = 0 → z.im = 0) := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_theorem_5_6_eig.solution

end

end RH.ConnesVS
