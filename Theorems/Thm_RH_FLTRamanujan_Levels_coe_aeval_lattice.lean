-- GENERATED statement from intake/raw/plans_2026-11-19/flt_ramanujan/FLTRamanujanLevels.lean@ef42afd33 (whole file; commit ef42afd33, plans 2026-11-19/flt ramanujan: FLTRamanujanLevels) :: RH.FLTRamanujan.Levels.coe_aeval_lattice
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/FLTRamanujanLevels.lean; laid out at the pin as module Plans.Nov19.FLTRamanujanLevels = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTRamanujan_Levels_coe_aeval_lattice
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
import Vendor.FLT.Definitions.Def_ModularCurve_ComponentGroup
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

namespace RH.FLTRamanujan.Levels

section
open ModularCurve CerednikDrinfeld Polynomial
open scoped Matrix

/-- If `Bx` acts on the character lattice as `B` does on its vectors, then so does every integer polynomial in it. On the
proof path: it reads the toric kill `R(Bx) = 0` as `R(B) D = 0` for every degree-zero vector `D`. -/
@[blueprint "thm:rh-fltramanujan-levels-coe-aeval-lattice"]
theorem coe_aeval_lattice {S : Type*} [Fintype S] [DecidableEq S] (B : Matrix S S ℤ)
    (Bx : Module.End ℤ (characterLattice S)) (hBx : ∀ x, (Bx x : S → ℤ) = B *ᵥ (x : S → ℤ))
    (R : ℤ[X]) (x : characterLattice S) :
    ((aeval Bx R x : characterLattice S) : S → ℤ) = aeval B R *ᵥ (x : S → ℤ) := by p2m_exact_reverting @P2MW.S_RH_FLTRamanujan_Levels_coe_aeval_lattice.solution

end

end RH.FLTRamanujan.Levels
