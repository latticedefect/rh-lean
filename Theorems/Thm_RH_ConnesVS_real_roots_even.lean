-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.real_roots_even
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_real_roots_even
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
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
import Mathlib.Logic.Function.Basic

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under the same kernel and parity hypotheses plus Q positive semidefinite, every complex root of Ppoly x ξ is real. -/
@[blueprint "thm:rh-connesvs-real-roots-even"]
theorem real_roots_even (x b : ι → ℝ) (hx : Function.Injective x) (Q : Matrix ι ι ℝ)
    (hQ : Q.PosSemidef) (hcomm : ∀ i j, (x i - x j) * Q i j = b i - b j) (ξ : ι → ℝ)
    (hξ : Q *ᵥ ξ = 0) (hker : ∀ v : ι → ℝ, Q *ᵥ v = 0 → ∃ c : ℝ, v = c • ξ) (hξ0 : ξ ≠ 0)
    (σ : ι → ι) (hσ : Function.Involutive σ) (hxσ : ∀ i, x (σ i) = - x i)
    (hbσ : ∀ i, b (σ i) = - b i) (hξσ : ∀ i, ξ (σ i) = ξ i) :
    ∀ s : ℂ, Ppoly x ξ s = 0 → s.im = 0 := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_real_roots_even.solution

end

end RH.ConnesVS
