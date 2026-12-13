-- GENERATED statement from intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean@0c7dfaf9f (whole file; commit 0c7dfaf9f, plans 2026-11-19/flt ramanujan: RamanujanFromWeil) :: RH.FLTRamanujan.ramanujan_of_aeval
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean; laid out at the pin as module Plans.Nov19.RamanujanFromWeil = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTRamanujan_ramanujan_of_aeval
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs

namespace RH.FLTRamanujan

section
open Polynomial Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A count matrix balanced by positive masses, and a polynomial `R` that kills it on the mass-zero vectors and whose
real roots have square at most `4q`: then `Σ mᵢ (Σⱼ countᵢⱼ uⱼ)² ≤ 4q Σ mᵢ uᵢ²` on the mass-zero vectors. -/
@[blueprint "thm:rh-fltramanujan-ramanujan-of-aeval"]
theorem ramanujan_of_aeval (q : ℕ) (count : ι → ι → ℕ) (mass : ι → ℝ) (hmass : ∀ i, 0 < mass i)
    (hbal : ∀ i j, mass i * (count i j : ℝ) = mass j * (count j i : ℝ)) (R : ℝ[X])
    (hR : ∀ μ : ℝ, R.IsRoot μ → μ ^ 2 ≤ 4 * q)
    (hkill : ∀ u : ι → ℝ, ∑ i, mass i * u i = 0 →
      aeval (Matrix.of fun i j => (count i j : ℝ)) R *ᵥ u = 0)
    (u : ι → ℝ) (hu : ∑ i, mass i * u i = 0) :
    ∑ i, mass i * (∑ j, (count i j : ℝ) * u j) ^ 2 ≤ 4 * (q : ℝ) * ∑ i, mass i * u i ^ 2 := by p2m_exact_reverting @P2MW.S_RH_FLTRamanujan_ramanujan_of_aeval.solution

end

end RH.FLTRamanujan
