-- rule RENAME (scripts/pipeline/vendor_p2m.py): yCoord, algebraMap_polynomial_injective, placeOfPoint and CoordinateRing.isDedekindDomain of the riemann-roch-function-fields development carry the suffix RR here
import Mathlib
import Vendor.P2M.Definitions.Def_RiemannRoch_WeierstrassDedekind

/-
Contains code from riemann-roch-function-fields
(https://github.com/vaca22/riemann-roch-function-fields, commit dbca5bee),
Copyright (c) 2026 Guanghao Li, released under the Apache License 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
Modified: ported to Lean v4.33.1 / Mathlib 0df444a (module headers converted, some proofs
adapted to this Mathlib, a few names qualified, `picTorsor` omitted; statements unchanged), then
split into prove2.me definitions and theorems, with comments removed.
-/

set_option linter.style.haveILetI false

section
section
open FunctionField
open FunctionField.Chart
open Polynomial
open scoped Polynomial RatFunc
namespace WeierstrassCurve.Affine.Chart
noncomputable section
variable {k : Type*} [Field k] (W : WeierstrassCurve.Affine k) [W.IsElliptic]
variable (K : Type*) [Field K] [Algebra W.CoordinateRing K]
  [IsFractionRing W.CoordinateRing K]
variable [Algebra k[X] K] [IsScalarTower k[X] W.CoordinateRing K]
  [Algebra k⟮X⟯ K] [IsScalarTower k[X] k⟮X⟯ K]
  [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
local instance instAlgebraConstants : Algebra k K := FunctionField.algebraConstants k K
local instance instConstantsTower : IsScalarTower k k[X] K :=
  FunctionField.algebraConstants_isScalarTower k K
local instance instCoordinateConstantsTower : IsScalarTower k W.CoordinateRing K :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k k[X] K,
      IsScalarTower.algebraMap_apply k k[X] W.CoordinateRing,
      ← IsScalarTower.algebraMap_apply k[X] W.CoordinateRing K]
local notation "A∞" => inftyValuationSubring k
local notation "S∞" => infiniteIntegers k K
local instance instFaithfulInfinity : FaithfulSMul A∞ S∞ :=
  FaithfulSMul.of_field_isFractionRing A∞ S∞ k⟮X⟯ K
local instance instInfinityConstantsTower : IsScalarTower k A∞ K :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k K c = algebraMap k⟮X⟯ K (RatFunc.C c)
    rw [IsScalarTower.algebraMap_apply k k[X] K,
      IsScalarTower.algebraMap_apply k[X] k⟮X⟯ K]
    rfl
omit [WeierstrassCurve.IsElliptic W] [IsFractionRing W.CoordinateRing K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] in
lemma xCoord_eq_XK :
    algebraMap W.CoordinateRing K (CoordinateRing.mk W (Polynomial.C Polynomial.X)) =
      XK k K := by
  have hx : CoordinateRing.mk W (Polynomial.C Polynomial.X) =
      algebraMap k[X] W.CoordinateRing Polynomial.X := rfl
  rw [hx, ← IsScalarTower.algebraMap_apply k[X] W.CoordinateRing K]
  change algebraMap k[X] K Polynomial.X = XK k K
  rw [IsScalarTower.algebraMap_apply k[X] k⟮X⟯ K]
  exact congrArg (algebraMap k⟮X⟯ K) (RatFunc.algebraMap_X (K := k))
omit [WeierstrassCurve.IsElliptic W] [IsFractionRing W.CoordinateRing K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] in
lemma yCoord_equation :
    (W⁄K).Equation (XK k K) (W.yCoordRR K) := by
  have h := (coordinate_equation W).map (algebraMap W.CoordinateRing K)
  convert h using 1
  · ext <;> simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map]
    all_goals exact IsScalarTower.algebraMap_apply k W.CoordinateRing K _
  · exact (xCoord_eq_XK W K).symm
  · rfl
noncomputable def infinityZ : K := W.yCoordRR K * (tK k K) ^ 2
omit [WeierstrassCurve.IsElliptic W] [IsFractionRing W.CoordinateRing K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] in
lemma infinityZ_equation :
    (infinityZ W K) ^ 2 +
        (algebraMap k K W.a₁ * tK k K + algebraMap k K W.a₃ * (tK k K) ^ 2) *
          infinityZ W K -
      (tK k K + algebraMap k K W.a₂ * (tK k K) ^ 2 +
        algebraMap k K W.a₄ * (tK k K) ^ 3 +
        algebraMap k K W.a₆ * (tK k K) ^ 4) = 0 := by
  have heq := (W⁄K).equation_iff (XK k K) (W.yCoordRR K) |>.mp
    (yCoord_equation W K)
  change W.yCoordRR K ^ 2 + algebraMap k K W.a₁ * XK k K * W.yCoordRR K +
      algebraMap k K W.a₃ * W.yCoordRR K =
    XK k K ^ 3 + algebraMap k K W.a₂ * XK k K ^ 2 +
      algebraMap k K W.a₄ * XK k K + algebraMap k K W.a₆ at heq
  have hxt : XK k K * tK k K = 1 := XK_mul_tK k K
  dsimp [infinityZ]
  linear_combination (tK k K) ^ 4 * heq +
    (-(algebraMap k K W.a₁) * W.yCoordRR K * (tK k K) ^ 3 +
      tK k K * ((XK k K * tK k K) ^ 2 + XK k K * tK k K + 1) +
      algebraMap k K W.a₂ * (tK k K) ^ 2 * (XK k K * tK k K + 1) +
      algebraMap k K W.a₄ * (tK k K) ^ 3) * hxt
omit [WeierstrassCurve.IsElliptic W] [IsFractionRing W.CoordinateRing K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] in
lemma infinityZ_isIntegral : _root_.IsIntegral A∞ (infinityZ W K) := by
  let t : A∞ := tA k
  let c : k →+* A∞ := algebraMap k A∞
  let p : A∞[X] :=
    X ^ 2 + C (c W.a₁ * t + c W.a₃ * t ^ 2) * X -
      C (t + c W.a₂ * t ^ 2 + c W.a₄ * t ^ 3 + c W.a₆ * t ^ 4)
  refine ⟨p, ?_, ?_⟩
  · dsimp [p]
    simpa only [sub_eq_add_neg, ← Polynomial.C_neg] using
      (isMonicOfDegree_add_add_two
        (c W.a₁ * t + c W.a₃ * t ^ 2)
        (-(t + c W.a₂ * t ^ 2 + c W.a₄ * t ^ 3 + c W.a₆ * t ^ 4))).monic
  · simp only [p, eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C]
    dsimp [t, c]
    have htmap : algebraMap A∞ K (tA k) = tK k K := rfl
    simp only [map_add, map_mul, map_pow, htmap]
    rw [← IsScalarTower.algebraMap_apply k A∞ K W.a₁,
      ← IsScalarTower.algebraMap_apply k A∞ K W.a₃,
      ← IsScalarTower.algebraMap_apply k A∞ K W.a₂,
      ← IsScalarTower.algebraMap_apply k A∞ K W.a₄,
      ← IsScalarTower.algebraMap_apply k A∞ K W.a₆]
    exact infinityZ_equation W K
noncomputable def infinityZInt : S∞ :=
  ⟨infinityZ W K, (mem_integralClosure_iff (R := A∞) (A := K)).2
    (infinityZ_isIntegral W K)⟩
noncomputable def infinityTInt : S∞ := algebraMap A∞ S∞ (tA k)
noncomputable def infinityHeightOne : IsDedekindDomain.HeightOneSpectrum S∞ := by
  let p := IsLocalRing.maximalIdeal A∞
  have hp0 : p ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField (IsLocalRing.maximalIdeal.isMaximal A∞)
      (IsDiscreteValuationRing.not_isField A∞)
  let hex := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S∞) p
  let P : Ideal S∞ := Classical.choose hex
  have hP : P.IsMaximal ∧ P.LiesOver p := Classical.choose_spec hex
  letI : P.LiesOver p := hP.2
  exact ⟨P, hP.1.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P⟩
noncomputable def infinityPlace : PlaceA k K := Sum.inr (infinityHeightOne (k := k) K)
end
end WeierstrassCurve.Affine.Chart
end
end

section
section
open FunctionField
open FunctionField.Chart
open scoped Polynomial RatFunc
namespace WeierstrassCurve.Affine.Chart
variable {k : Type*} [Field k] (W : WeierstrassCurve.Affine k) [W.IsElliptic]
variable (K : Type*) [Field K] [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K]
variable [Algebra k[X] K] [IsScalarTower k[X] W.CoordinateRing K]
  [Algebra k⟮X⟯ K] [IsScalarTower k[X] k⟮X⟯ K]
  [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
noncomputable def coordinateRingEquivIntegers :
    W.CoordinateRing ≃ₐ[k[X]] ringOfIntegers k K :=
  IsIntegralClosure.equiv k[X] W.CoordinateRing K (ringOfIntegers k K)
omit [W.IsElliptic] in
lemma XYIdeal_isMaximal {x y : k} (h : W.Nonsingular x y) :
    (CoordinateRing.XYIdeal W x (Polynomial.C y)).IsMaximal := by
  let e := CoordinateRing.quotientXYIdealEquiv (W' := W) (x := x)
    (y := Polynomial.C y) h.1
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
    (e.toRingEquiv.isField (Field.toIsField k))
omit [W.IsElliptic] in
lemma XYIdeal_ne_bot {x y : k} (_h : W.Nonsingular x y) :
    CoordinateRing.XYIdeal W x (Polynomial.C y) ≠ ⊥ := by
  intro hbot
  apply CoordinateRing.XClass_ne_zero (W' := W) x
  rw [← Ideal.mem_bot, ← hbot]
  exact Ideal.subset_span (Set.mem_insert _ _)
noncomputable def affineHeightOne {x y : k} (h : W.Nonsingular x y) :
    IsDedekindDomain.HeightOneSpectrum W.CoordinateRing :=
  ⟨CoordinateRing.XYIdeal W x (Polynomial.C y),
    (XYIdeal_isMaximal W h).isPrime, XYIdeal_ne_bot W h⟩
noncomputable def finitePlaceOfAffine {x y : k} (h : W.Nonsingular x y) : PlaceA k K :=
  Sum.inl (IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv
    (coordinateRingEquivIntegers W K).toRingEquiv (affineHeightOne W h))
noncomputable def placeOfPointRR : W.Point → PlaceA k K
  | .zero => infinityPlace K
  | .some _ _ h => finitePlaceOfAffine W K h
end WeierstrassCurve.Affine.Chart
end
end
