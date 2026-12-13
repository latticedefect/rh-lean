-- GENERATED statement from intake/raw/plans_2026-11-07/weil_positivity/HeckeMatch.lean@221d40752 (lines 1-724, 726-869; commit 221d40752, plans 2026-11-07/weil positivity: HeckeMatch) :: HeckeMatch.star_image_smul_inf
-- (intake copy intake/raw/plans_2026-11-07/weil_positivity/HeckeMatch.lean; laid out at the pin as module Plans.Nov07.HeckeMatch = config preamble + lines 1-724, 726-869 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_HeckeMatch_star_image_smul_inf
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials

namespace HeckeMatch

section
open scoped Quaternion TensorProduct NumberField Pointwise
open QuaternionAlgebra CerednikDrinfeld ModularCurve AlgebraicCurve

@[blueprint "thm:heckematch-star-image-smul-inf"]
theorem star_image_smul_inf {a b : ℚ} (d : (ℍ[ℚ, a, b])ˣ) (A B : Submodule ℤ ℍ[ℚ, a, b]) :
    star '' ((d • (A ⊓ B) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) =
      star '' ((d • A : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) ∩
        star '' ((d • B : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) := by p2m_exact_reverting @P2MW.S_HeckeMatch_star_image_smul_inf.solution

end

end HeckeMatch
