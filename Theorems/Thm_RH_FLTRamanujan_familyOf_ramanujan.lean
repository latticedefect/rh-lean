-- GENERATED statement from intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean@0c7dfaf9f (whole file; commit 0c7dfaf9f, plans 2026-11-19/flt ramanujan: RamanujanFromWeil) :: RH.FLTRamanujan.familyOf_ramanujan
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean; laid out at the pin as module Plans.Nov19.RamanujanFromWeil = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTRamanujan_familyOf_ramanujan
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
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FLTRamanujan

section
open Polynomial Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Door: Weil's polynomial killing a weighted-symmetric Hecke matrix on the degree-zero lattice gives Ramanujan for
its family.** On the proof path: with FLT's degeneracy duality (`T₂ ℓ`, `wV`) and Eichler–Shimura and Weil on the toric
part of `J₀(M q')`, this is `HalfStepFamily.Ramanujan` at every level `M q'` and every prime `ℓ ∤ M q'`. -/
@[blueprint "thm:rh-fltramanujan-familyof-ramanujan"]
theorem familyOf_ramanujan (ℓ : ℕ) (T : Matrix ι ι ℤ) (hT : ∀ i j, 0 ≤ T i j) (w : ι → ℕ+)
    (hsymm : ∀ i j, (w i : ℤ) * T i j = (w j : ℤ) * T j i) (hcol : ∀ i, ∑ j, T j i = (ℓ : ℤ) + 1)
    (hℓ : 0 < ℓ) (P : ℤ[X]) (hP : P.Monic)
    (hroots : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt ℓ)
    (hkillT : ∀ D : ι → ℤ, ∑ i, D i = 0 → aeval T (realPoly P ℓ) *ᵥ D = 0) :
    (familyOf ℓ T hT w hsymm hcol).Ramanujan := by p2m_exact_reverting @P2MW.S_RH_FLTRamanujan_familyOf_ramanujan.solution

end

end RH.FLTRamanujan
