-- GENERATED statement from intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean@0c7dfaf9f (whole file; commit 0c7dfaf9f, plans 2026-11-19/flt ramanujan: RamanujanFromWeil) :: RH.FLTRamanujan.ramanujan_of_weil
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean; laid out at the pin as module Plans.Nov19.RamanujanFromWeil = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTRamanujan_ramanujan_of_weil
import Definitions.Def_U64_LatticeClasses
import Definitions.Def_U64_RamanujanFromWeil
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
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
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs

namespace RH.FLTRamanujan

section
open Polynomial Matrix

/-- **Door: Weil's polynomial gives Ramanujan for a half-step family.** If a monic `P ∈ ℤ[X]` has every complex root of
norm `√q` and `realPoly P q` kills the family's count matrix on the mass-zero vectors, the family satisfies
`HalfStepFamily.Ramanujan`. On the proof path: the step from the FLT chain (Eichler–Shimura and Weil, through
`realPoly_aeval_eq_zero`) into ym's family, whose `contracts` and `poincare` then give the walk's positivity. -/
@[blueprint "thm:rh-fltramanujan-ramanujan-of-weil"]
theorem ramanujan_of_weil {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι)
    (P : ℤ[X]) (hP : P.Monic) (hq : 0 < F.q)
    (hroots : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt F.q)
    (hkill : ∀ u : ι → ℝ, ∑ i, F.mass i * u i = 0 →
      aeval (Matrix.of fun i j => (F.count i j : ℝ)) ((realPoly P F.q).map (Int.castRingHom ℝ)) *ᵥ u = 0) :
    F.Ramanujan := by p2m_exact_reverting @P2MW.S_RH_FLTRamanujan_ramanujan_of_weil.solution

end

end RH.FLTRamanujan
