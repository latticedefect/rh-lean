-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.sum_ne_zero_of_even
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_sum_ne_zero_of_even
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Function.Basic

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- With injective x, kernel of Q equal to the line through a nonzero ξ, and an involution σ making x and b odd and ξ even, the sum of ξ is nonzero. -/
@[blueprint "thm:rh-connesvs-sum-ne-zero-of-even"]
theorem sum_ne_zero_of_even (x b : ι → ℝ) (hx : Function.Injective x) (Q : Matrix ι ι ℝ)
    (hcomm : ∀ i j, (x i - x j) * Q i j = b i - b j) (ξ : ι → ℝ) (hξ : Q *ᵥ ξ = 0)
    (hker : ∀ v : ι → ℝ, Q *ᵥ v = 0 → ∃ c : ℝ, v = c • ξ) (hξ0 : ξ ≠ 0)
    (σ : ι → ι) (hσ : Function.Involutive σ) (hxσ : ∀ i, x (σ i) = - x i)
    (hbσ : ∀ i, b (σ i) = - b i) (hξσ : ∀ i, ξ (σ i) = ξ i) : ∑ i, ξ i ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_sum_ne_zero_of_even.solution

end

end RH.ConnesVS
