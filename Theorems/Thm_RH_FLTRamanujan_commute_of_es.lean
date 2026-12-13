-- GENERATED statement from intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean@0c7dfaf9f (whole file; commit 0c7dfaf9f, plans 2026-11-19/flt ramanujan: RamanujanFromWeil) :: RH.FLTRamanujan.commute_of_es
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean; laid out at the pin as module Plans.Nov19.RamanujanFromWeil = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTRamanujan_commute_of_es
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FLTRamanujan

section
open Polynomial Matrix

/-- On an abelian group, `σ² − Tσ + ℓ = 0` with `σ` onto makes `T` commute with `σ`. -/
@[blueprint "thm:rh-fltramanujan-commute-of-es"]
theorem commute_of_es {G : Type*} [AddCommGroup G] (ℓ : ℕ) (σ T : Module.End ℤ G)
    (hσ : Function.Surjective σ) (hES : ∀ x, σ (σ x) - T (σ x) + ℓ • x = 0) : Commute T σ := by p2m_exact_reverting @P2MW.S_RH_FLTRamanujan_commute_of_es.solution

end

end RH.FLTRamanujan
