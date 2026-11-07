-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.even_of_simple
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_even_of_simple
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

/-- If `A` is invariant under an involution `σ`, `f` is a unit eigenvector of `A` with simple eigenvalue `lam'`, `u` is σ-invariant with `u ⬝ᵥ f = c0` and `δ (1 - c0^2) < ε ≤ δ`, then `f (σ i) = f i` for all `i`. -/
@[blueprint "thm:rh-connesvs-even-of-simple"]
theorem even_of_simple (A : Matrix ι ι ℝ) (σ : ι → ι) (hσ : Function.Involutive σ)
    (hA : ∀ i j, A (σ i) (σ j) = A i j) (lam' : ℝ) (f : ι → ℝ) (hf1 : f ⬝ᵥ f = 1)
    (hfe : A *ᵥ f = lam' • f) (hsimple : ∀ v : ι → ℝ, A *ᵥ v = lam' • v → ∃ c : ℝ, v = c • f)
    (u : ι → ℝ) (hu : ∀ i, u (σ i) = u i) (δ ε c0 : ℝ) (hδ : 0 < δ) (hεδ : ε ≤ δ)
    (hlt : δ * (1 - c0 ^ 2) < ε) (hc0 : u ⬝ᵥ f = c0) : ∀ i, f (σ i) = f i := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_even_of_simple.solution

end

end RH.ConnesVS
