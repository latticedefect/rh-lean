-- rule RENAME (scripts/pipeline/vendor_p2m.py): yCoord, algebraMap_polynomial_injective, placeOfPoint and CoordinateRing.isDedekindDomain of the riemann-roch-function-fields development carry the suffix RR here
import Mathlib
import Vendor.P2M.Definitions.Def_RiemannRoch_WeierstrassInfinity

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
open scoped Polynomial RatFunc WithZero
namespace WeierstrassCurve.Affine.Chart
noncomputable section
variable {k : Type*} [Field k] (W : WeierstrassCurve.Affine k) [W.IsElliptic]
variable (K : Type*) [Field K] [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K]
variable [Algebra k[X] K] [IsScalarTower k[X] W.CoordinateRing K]
  [Algebra k⟮X⟯ K] [IsScalarTower k[X] k⟮X⟯ K]
  [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
  [Algebra k K] [IsScalarTower k k[X] K] [IsFullConstantField k K]
omit [WeierstrassCurve.IsElliptic W] [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
  [Algebra k K] [IsScalarTower k k[X] K] [IsFullConstantField k K] in
lemma yCoord_ne_zero : W.yCoordRR K ≠ 0 := by
  intro h
  exact W.yCoord_notMem_range K ⟨0, by simpa using h.symm⟩
noncomputable def infinityDivisor : DivisorA k K :=
  Finsupp.single (infinityPlace K) 1
end
end WeierstrassCurve.Affine.Chart
end
end

section
section
open FunctionField
open FunctionField.Chart
open scoped Polynomial RatFunc nonZeroDivisors
namespace WeierstrassCurve.Affine
noncomputable section
variable {k : Type*} [Field k] (W : WeierstrassCurve.Affine k) [W.IsElliptic]
variable (K : Type*) [Field K] [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K]
variable [Algebra k[X] K] [IsScalarTower k[X] W.CoordinateRing K]
  [Algebra k⟮X⟯ K] [IsScalarTower k[X] k⟮X⟯ K]
  [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
  [Algebra k K] [IsScalarTower k k[X] K] [IsFullConstantField k K]
noncomputable def infinityPlace : Place k K :=
  chartToPlace k K (Chart.infinityPlace K)
noncomputable def placeOfPointRR (P : W.Point) : Place k K :=
  chartToPlace k K (Chart.placeOfPointRR W K P)
noncomputable def degreeOnePlaceEquivChart :
    {v : Place k K // v.degree = 1} ≃ {w : PlaceA k K // placeDegree k K w = 1} where
  toFun v := ⟨(chartToPlace k K).symm v.1, by
    rw [placeDegree_eq]
    simpa using v.2⟩
  invFun w := ⟨chartToPlace k K w.1, by
    rw [← placeDegree_eq]
    exact w.2⟩
  left_inv v := Subtype.ext ((chartToPlace k K).apply_symm_apply v.1)
  right_inv w := Subtype.ext ((chartToPlace k K).symm_apply_apply w.1)
end
end WeierstrassCurve.Affine
end
end
