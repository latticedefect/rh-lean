-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.rayleigh_ritz
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_rayleigh_ritz
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

/-- Rayleigh–Ritz step: for a Hermitian A bounded below by lam, with gap lam+δ off a hyperplane, and a unit trial vector of energy below lam+ε, A has a simple lowest eigenvalue in [lam, lam+ε) whose unit eigenvector f satisfies δ(1-(u·f)²) < ε. -/
@[blueprint "thm:rh-connesvs-rayleigh-ritz"]
theorem rayleigh_ritz (A : Matrix ι ι ℝ) (hH : A.IsHermitian) (lam δ ε : ℝ) (hε : 0 < ε)
    (hεδ : ε ≤ δ) (w : ι → ℝ)
    (ha : ∀ v : ι → ℝ, lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v)
    (hb : ∀ v : ι → ℝ, v ⬝ᵥ w = 0 → (lam + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v)
    (u : ι → ℝ) (hu1 : u ⬝ᵥ u = 1) (huA : u ⬝ᵥ A *ᵥ u < lam + ε) :
    ∃ (lam' : ℝ) (f : ι → ℝ), f ⬝ᵥ f = 1 ∧ A *ᵥ f = lam' • f ∧ lam ≤ lam' ∧ lam' < lam + ε ∧
      (∀ v : ι → ℝ, lam' * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v) ∧
      (∀ v : ι → ℝ, A *ᵥ v = lam' • v → ∃ c : ℝ, v = c • f) ∧
      0 ≤ u ⬝ᵥ f ∧ (u ⬝ᵥ f) ^ 2 ≤ 1 ∧ δ * (1 - (u ⬝ᵥ f) ^ 2) < ε := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_rayleigh_ritz.solution

end

end RH.ConnesVS
