-- GENERATED statement from intake/raw/plans_2026-11-07/weil_positivity/HeckeMatch.lean@221d40752 (lines 1-724, 726-869; commit 221d40752, plans 2026-11-07/weil positivity: HeckeMatch) :: HeckeMatch.exists_comp_eq_of_dualPair
-- (intake copy intake/raw/plans_2026-11-07/weil_positivity/HeckeMatch.lean; laid out at the pin as module Plans.Nov07.HeckeMatch = config preamble + lines 1-724, 726-869 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_HeckeMatch_exists_comp_eq_of_dualPair
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
import Vendor.FLT.Definitions.Def_WeierstrassCurve_RationalEnd

namespace HeckeMatch

section
open scoped Quaternion TensorProduct NumberField Pointwise
open QuaternionAlgebra CerednikDrinfeld ModularCurve AlgebraicCurve

/-- Universal property of a dual-pair isogeny of degree prime to the characteristic: a rational map killing
`ker ψ` factors rationally through `ψ`. -/
@[blueprint "thm:heckematch-exists-comp-eq-of-dualpair"]
theorem exists_comp_eq_of_dualPair {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q']
    {W W' X : WeierstrassCurve κ} [W.IsElliptic] [W'.IsElliptic] [X.IsElliptic]
    (ψ : W.toAffine.Point →+ W'.toAffine.Point) (hψ : ψ ∈ WeierstrassCurve.rationalHomSet κ W W')
    (ψ' : W'.toAffine.Point →+ W.toAffine.Point) (hψ' : ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W)
    (n : ℕ) [NeZero n] (hq'n : ¬ q' ∣ n) (h1' : ψ'.comp ψ = n • AddMonoidHom.id _)
    (h2 : ψ.comp ψ' = n • AddMonoidHom.id _)
    (σ : W.toAffine.Point →+ X.toAffine.Point) (hσ : σ ∈ WeierstrassCurve.rationalHomSet κ W X)
    (hker : ∀ P ∈ ψ.ker, σ P = 0) :
    ∃ ρ ∈ WeierstrassCurve.rationalHomSet κ W' X, σ = ρ.comp ψ := by p2m_exact_reverting @P2MW.S_HeckeMatch_exists_comp_eq_of_dualPair.solution

end

end HeckeMatch
