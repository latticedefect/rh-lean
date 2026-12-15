import Mathlib
import Vendor.P2M.Definitions.Def_RiemannRoch_Places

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
open scoped nonZeroDivisors Polynomial RatFunc
noncomputable section
namespace FunctionField.Chart
variable (k K : Type*) [Field k] [Field K]
  [Algebra k[X] K] [Algebra k⟮X⟯ K]
  [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]
local instance instDecidableEqRatFuncDivisorFile : DecidableEq k⟮X⟯ := Classical.decEq _
noncomputable def placeDegree (v : PlaceA k K) : ℕ :=
  match v with
  | Sum.inl w =>
    letI : Field (ringOfIntegers k K ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    Module.finrank k (ringOfIntegers k K ⧸ w.asIdeal)
  | Sum.inr w =>
    letI : Field (infiniteIntegers k K ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    Module.finrank k (infiniteIntegers k K ⧸ w.asIdeal)
theorem placeDegree_pos (v : PlaceA k K) : 0 < placeDegree k K v := by
  rcases v with v | v
  · change 0 < Module.finrank k (ringOfIntegers k K ⧸ v.asIdeal)
    exact Module.finrank_pos
  · change 0 < Module.finrank k (infiniteIntegers k K ⧸ v.asIdeal)
    exact Module.finrank_pos
omit [IsScalarTower k[X] k⟮X⟯ K] in
theorem placeDegree_infinite_eq_inertiaDeg
    (v : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K)) :
    placeDegree k K (Sum.inr v) =
      (v.asIdeal.under (inftyValuationSubring k)).inertiaDeg' v.asIdeal := by
  let A := inftyValuationSubring k
  let S := infiniteIntegers k K
  let p : Ideal A := v.asIdeal.under A
  letI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  letI : p.IsMaximal := Ideal.IsMaximal.under A v.asIdeal
  letI : v.asIdeal.LiesOver p := ⟨rfl⟩
  letI : Field (A ⧸ p) := Ideal.Quotient.field p
  letI : Field (S ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  letI : Algebra (A ⧸ p) (S ⧸ v.asIdeal) :=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.over_def v.asIdeal p).ge
  have hp : p = IsLocalRing.maximalIdeal A := IsLocalRing.eq_maximalIdeal inferInstance
  letI : FiniteDimensional k (A ⧸ p) := by
    rw [hp]
    exact inftyValuationSubring.finiteDimensionalResidueField k
  letI : FiniteDimensional (A ⧸ p) (S ⧸ v.asIdeal) := by
    have hfin := Ideal.inertiaDeg'_pos p v.asIdeal
    rw [Ideal.inertiaDeg'_algebraMap] at hfin
    exact FiniteDimensional.of_finrank_pos hfin
  letI : IsScalarTower k (A ⧸ p) (S ⧸ v.asIdeal) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  change Module.finrank k (S ⧸ v.asIdeal) = p.inertiaDeg' v.asIdeal
  rw [Ideal.inertiaDeg'_algebraMap]
  have htower := Module.finrank_mul_finrank k (A ⧸ p) (S ⧸ v.asIdeal)
  have hbase : Module.finrank k (A ⧸ p) = 1 := by
    rw [hp]
    exact inftyValuationSubring.finrank_residueField k
  rw [hbase, one_mul] at htower
  exact htower.symm
theorem placeDegree_finite_eq_base_mul_inertiaDeg
    (v : IsDedekindDomain.HeightOneSpectrum (ringOfIntegers k K)) :
    placeDegree k K (Sum.inl v) =
      Module.finrank k (k[X] ⧸ v.asIdeal.under k[X]) *
        (v.asIdeal.under k[X]).inertiaDeg' v.asIdeal := by
  let S := ringOfIntegers k K
  let p : Ideal k[X] := v.asIdeal.under k[X]
  letI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  letI : p.IsMaximal := Ideal.IsMaximal.under k[X] v.asIdeal
  letI : v.asIdeal.LiesOver p := ⟨rfl⟩
  letI : Field (k[X] ⧸ p) := Ideal.Quotient.field p
  letI : Field (S ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  letI : Algebra (k[X] ⧸ p) (S ⧸ v.asIdeal) :=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.over_def v.asIdeal p).ge
  letI : FiniteDimensional k (k[X] ⧸ p) :=
    finite_of_finite_type_of_isJacobsonRing k _
  letI : FiniteDimensional (k[X] ⧸ p) (S ⧸ v.asIdeal) := by
    have hfin := Ideal.inertiaDeg'_pos p v.asIdeal
    rw [Ideal.inertiaDeg'_algebraMap] at hfin
    exact FiniteDimensional.of_finrank_pos hfin
  letI : IsScalarTower k (k[X] ⧸ p) (S ⧸ v.asIdeal) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  change Module.finrank k (S ⧸ v.asIdeal) =
    Module.finrank k (k[X] ⧸ p) * p.inertiaDeg' v.asIdeal
  rw [Ideal.inertiaDeg'_algebraMap]
  exact (Module.finrank_mul_finrank k (k[X] ⧸ p) (S ⧸ v.asIdeal)).symm
end FunctionField.Chart
end
end
end
