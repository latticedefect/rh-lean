-- GENERATED statement from intake/raw/plans_2026-11-19/flt_ramanujan/FLTRamanujanLevels.lean@ef42afd33 (whole file; commit ef42afd33, plans 2026-11-19/flt ramanujan: FLTRamanujanLevels) :: RH.FLTRamanujan.Levels.ramanujan_of_normPoly
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/FLTRamanujanLevels.lean; laid out at the pin as module Plans.Nov19.FLTRamanujanLevels = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTRamanujan_Levels_ramanujan_of_normPoly
import Definitions.Def_U64_LatticeClasses
import Definitions.Def_U64_RamanujanOfToric
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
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
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

namespace RH.FLTRamanujan.Levels

section
open ModularCurve CerednikDrinfeld Polynomial
open scoped Matrix

/-- If `P ∈ ℤ[X]` has every complex root of norm `√q` and its norm polynomial `normPoly q P` kills a half-step family's
count matrix on the mass-zero vectors, the family satisfies `HalfStepFamily.Ramanujan`. On the proof path: the step
from the toric kill of FLT's Weil and Eichler–Shimura into ym's family. -/
@[blueprint "thm:rh-fltramanujan-levels-ramanujan-of-normpoly"]
theorem ramanujan_of_normPoly {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι)
    (P : ℤ[X]) (hq : 0 < F.q)
    (hroots : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt F.q)
    (hkill : ∀ u : ι → ℝ, ∑ i, F.mass i * u i = 0 →
      aeval (Matrix.of fun i j => (F.count i j : ℝ))
        ((RHIntake.BrandtRamanujan.normPoly F.q P).map (Int.castRingHom ℝ)) *ᵥ u = 0) :
    F.Ramanujan := by p2m_exact_reverting @P2MW.S_RH_FLTRamanujan_Levels_ramanujan_of_normPoly.solution

end

end RH.FLTRamanujan.Levels
