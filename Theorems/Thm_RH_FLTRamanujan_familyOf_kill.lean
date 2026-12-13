-- GENERATED statement from intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean@0c7dfaf9f (whole file; commit 0c7dfaf9f, plans 2026-11-19/flt ramanujan: RamanujanFromWeil) :: RH.FLTRamanujan.familyOf_kill
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean; laid out at the pin as module Plans.Nov19.RamanujanFromWeil = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTRamanujan_familyOf_kill
import Definitions.Def_U64_LatticeClasses
import Definitions.Def_U64_RamanujanFromWeil
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs

namespace RH.FLTRamanujan

section
open Polynomial Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If a polynomial kills `T` on the sum-zero integer vectors, it kills the family's count on the mass-zero vectors. -/
@[blueprint "thm:rh-fltramanujan-familyof-kill"]
theorem familyOf_kill (ℓ : ℕ) (T : Matrix ι ι ℤ) (hT : ∀ i j, 0 ≤ T i j) (w : ι → ℕ+)
    (hsymm : ∀ i j, (w i : ℤ) * T i j = (w j : ℤ) * T j i) (hcol : ∀ i, ∑ j, T j i = (ℓ : ℤ) + 1)
    (R : ℤ[X]) (hR : ∀ D : ι → ℤ, ∑ i, D i = 0 → aeval T R *ᵥ D = 0)
    (u : ι → ℝ) (hu : ∑ i, (familyOf ℓ T hT w hsymm hcol).mass i * u i = 0) :
    aeval (Matrix.of fun i j => ((familyOf ℓ T hT w hsymm hcol).count i j : ℝ))
      (R.map (Int.castRingHom ℝ)) *ᵥ u = 0 := by p2m_exact_reverting @P2MW.S_RH_FLTRamanujan_familyOf_kill.solution

end

end RH.FLTRamanujan
