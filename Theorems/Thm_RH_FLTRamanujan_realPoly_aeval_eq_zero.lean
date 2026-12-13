-- GENERATED statement from intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean@0c7dfaf9f (whole file; commit 0c7dfaf9f, plans 2026-11-19/flt ramanujan: RamanujanFromWeil) :: RH.FLTRamanujan.realPoly_aeval_eq_zero
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean; laid out at the pin as module Plans.Nov19.RamanujanFromWeil = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTRamanujan_realPoly_aeval_eq_zero
import Definitions.Def_U64_RamanujanFromWeil
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FLTRamanujan

section
open Polynomial Matrix

/-- On an abelian group, if `σ` is onto, `σ² − Tσ + ℓ = 0` (Eichler–Shimura) and `P(σ) = 0` (Weil), then
`realPoly P ℓ` kills `T`. On the proof path: FLT's `frobeniusQuadratic_tateModule_jZero` and its Weil polynomial for
`X_H` mod `ℓ` go in as `hES` and `hP`. -/
@[blueprint "thm:rh-fltramanujan-realpoly-aeval-eq-zero"]
theorem realPoly_aeval_eq_zero {G : Type*} [AddCommGroup G] (P : ℤ[X]) (ℓ : ℕ)
    (σ T : Module.End ℤ G) (hσ : Function.Surjective σ)
    (hES : ∀ x, σ (σ x) - T (σ x) + ℓ • x = 0)
    (hP : ∀ x, aeval σ P x = 0) :
    ∀ x, aeval T (realPoly P ℓ) x = 0 := by p2m_exact_reverting @P2MW.S_RH_FLTRamanujan_realPoly_aeval_eq_zero.solution

end

end RH.FLTRamanujan
