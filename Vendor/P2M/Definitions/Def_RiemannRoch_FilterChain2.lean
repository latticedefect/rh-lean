import Mathlib
import Vendor.P2M.Definitions.Def_RiemannRoch_FilterChain1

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
open scoped nonZeroDivisors Polynomial RatFunc WithZero
open IsDedekindDomain Cardinal
set_option maxHeartbeats 4000000
noncomputable section
namespace FunctionField.Chart
variable (k K : Type*) [Field k] [Field K]
variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]
attribute [local instance] FunctionField.Chart.instDecidableEqRatFuncAdeleFilter
attribute [local instance] FunctionField.Chart.instDecidableEqPlaceAAdeleFilter
attribute [local instance] FunctionField.Chart.adeleFiltAddCommGroup
attribute [local instance] FunctionField.Chart.adeleFiltModule
noncomputable def infiniteAdeleLocalResidueMap (D : DivisorA k K)
    (v : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K)) :
    adeleFilt k K (D + Finsupp.single (Sum.inr v) 1) →ₗ[k] v.asIdeal.ResidueField :=
  let A := IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K v
  letI : Algebra k A :=
    ((algebraMap (infiniteIntegers k K) A).comp
      (algebraMap k (infiniteIntegers k K))).toAlgebra
  letI : IsScalarTower k (infiniteIntegers k K) A :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  {
    toFun := fun a =>
      IsDedekindDomain.HeightOneSpectrum.residueHom (K := K) v
        (infiniteAdeleLocalResidueToSubring k K D v a)
    map_add' := fun a b => by
      rw [← map_add]
      congr 1
      simp [infiniteAdeleLocalResidueToSubring, mul_add]
    map_smul' := fun c a => by
      let π : K := Classical.choose (v.valuation_exists_uniformizer K)
      let n : ℤ := D (Sum.inr v) + 1
      have hz :
          infiniteAdeleLocalResidueToSubring k K D v (c • a) =
            algebraMap k A c * infiniteAdeleLocalResidueToSubring k K D v a := by
        apply Subtype.ext
        simp only [infiniteAdeleLocalResidueToSubring, Submodule.coe_smul_of_tower,
          Algebra.smul_def,
          Pi.smul_apply]
        let α : PlaceA k K → K := (a.val : AdeleSpace k K).val
        change π ^ n * (algebraMap k K c * α (Sum.inr v)) =
          (↑(algebraMap k A c) : K) * (π ^ n * α (Sum.inr v))
        have hcA : (↑(algebraMap k A c) : K) = algebraMap k K c := by
          calc
            (↑(algebraMap k A c) : K) =
                ↑(algebraMap (infiniteIntegers k K) A
                  (algebraMap k (infiniteIntegers k K) c)) := by
              rw [IsScalarTower.algebraMap_apply k (infiniteIntegers k K) A]
            _ = algebraMap (infiniteIntegers k K) K
                (algebraMap k (infiniteIntegers k K) c) := rfl
            _ = algebraMap k K c :=
              (IsScalarTower.algebraMap_apply k (infiniteIntegers k K) K c).symm
        rw [hcA]
        ring
      rw [hz, map_mul, Algebra.smul_def]
      congr 1
      rw [IsScalarTower.algebraMap_apply k (infiniteIntegers k K) A]
      rw [IsDedekindDomain.HeightOneSpectrum.residueHom, IsLocalization.lift_eq]
      exact (IsScalarTower.algebraMap_apply k (infiniteIntegers k K)
        v.asIdeal.ResidueField c).symm }
theorem infiniteAdeleLocalResidueMap_ker (D : DivisorA k K)
    (v : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K)) :
    (infiniteAdeleLocalResidueMap k K D v).ker =
      Submodule.comap (adeleFilt k K (D + Finsupp.single (Sum.inr v) 1)).subtype
        (adeleFilt k K D) := by
  ext a
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
    infiniteAdeleLocalResidueMap, infiniteAdeleLocalResidueToSubring]
  change IsDedekindDomain.HeightOneSpectrum.residueHom (K := K) v
      ⟨(Classical.choose (v.valuation_exists_uniformizer K)) ^
          (D (Sum.inr v) + 1) * ((a.val : AdeleSpace k K).val (Sum.inr v)), _⟩ = 0 ↔
    ∀ w, placeValuation k K w ((a.val : AdeleSpace k K).val w) ≤ WithZero.exp (D w)
  rw [IsDedekindDomain.HeightOneSpectrum.residueHom_eq_zero_iff]
  have hπ := Classical.choose_spec (v.valuation_exists_uniformizer K)
  rw [map_mul, map_zpow₀, hπ]
  rw [← WithZero.exp_zsmul]
  have hnsmul : (D (Sum.inr v) + 1) • (-1 : ℤ) = -(D (Sum.inr v) + 1) := by simp
  rw [hnsmul]
  have hlocal : WithZero.exp (-(D (Sum.inr v) + 1)) *
      v.valuation K ((a.val : AdeleSpace k K).val (Sum.inr v)) < 1 ↔
      v.valuation K ((a.val : AdeleSpace k K).val (Sum.inr v)) ≤
        WithZero.exp (D (Sum.inr v)) := by
    simpa using exp_neg_mul_lt_one_iff_le
      (v.valuation K ((a.val : AdeleSpace k K).val (Sum.inr v))) (D (Sum.inr v) + 1)
  rw [hlocal]
  constructor
  · intro hv w
    by_cases hw : w = Sum.inr v
    · subst hw
      exact hv
    · simpa [placeValuation, hw] using a.property w
  · intro hf
    simpa [placeValuation] using hf (Sum.inr v)
theorem infiniteAdeleLocalResidueMap_surjective (D : DivisorA k K)
    (v : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K)) :
    Function.Surjective (infiniteAdeleLocalResidueMap k K D v) := by
  let π : K := Classical.choose (v.valuation_exists_uniformizer K)
  let n : ℤ := D (Sum.inr v) + 1
  intro y
  obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective y
  let z : IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K v :=
    IsDedekindDomain.HeightOneSpectrum.localizationAlgEquiv (K := K) v x
  have hz : IsDedekindDomain.HeightOneSpectrum.residueHom (K := K) v z = y := by
    rwa [IsDedekindDomain.HeightOneSpectrum.residueHom_apply_localizationAlgEquiv]
  let xK : K := π ^ (-n) * (z : K)
  let a₀ : AdeleSpace k K := adeleUpdate k K (zeroAdele k K) (Sum.inr v) xK
  have ha₀ : a₀ ∈ adeleFilt k K (D + Finsupp.single (Sum.inr v) 1) := by
    intro w
    by_cases hw : w = Sum.inr v
    · subst hw
      simp only [placeValuation, Finsupp.add_apply, Finsupp.single_apply]
      have hπpow : v.valuation K (π ^ (-n)) = WithZero.exp (-1) ^ (-n) := by
        rw [map_zpow₀, Classical.choose_spec (v.valuation_exists_uniformizer K)]
      have hzle : v.valuation K (z : K) ≤ 1 := by
        simpa [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
          Valuation.mem_valuationSubring_iff] using z.property
      have hval :
          (v.valuation K) (a₀.val (Sum.inr v)) ≤ WithZero.exp (D (Sum.inr v) + 1) := by
        have hmul' : (v.valuation K) (a₀.val (Sum.inr v)) =
            (v.valuation K) (π ^ (-n)) * (v.valuation K) (z : K) := by
          show (v.valuation K)
              (Function.update (0 : PlaceA k K → K) (Sum.inr v) xK (Sum.inr v)) = _
          simp only [Function.update_self, xK]
          exact Valuation.map_mul (v.valuation K) _ _
        have hbound :
            (v.valuation K) (π ^ (-n)) * (v.valuation K) (z : K) ≤ WithZero.exp n := by
          have hπpow : v.valuation K (π ^ (-n)) = WithZero.exp (-1) ^ (-n) := by
            rw [map_zpow₀, Classical.choose_spec (v.valuation_exists_uniformizer K)]
          rw [hπpow]
          have hzle0 : (v.valuation K) (z : K) ≤ WithZero.exp (0 : ℤ) := by
            simpa [WithZero.exp_zero] using hzle
          calc
            WithZero.exp (-1) ^ (-n) * (v.valuation K) (z : K)
                ≤ WithZero.exp (-1) ^ (-n) * WithZero.exp 0 := mul_le_mul_right hzle0 _
            _ = WithZero.exp n := by
              rw [← WithZero.exp_zsmul, ← WithZero.exp_add]
              simp
        simpa [n] using (le_of_eq hmul').trans hbound
      exact hval
    · simp only [placeValuation, zeroAdele, adeleUpdate, a₀,
        Function.update_of_ne hw, Pi.zero_apply, Valuation.map_zero,
        Finsupp.add_apply, Finsupp.single_apply]
      exact zero_le
  refine ⟨⟨a₀, ha₀⟩, ?_⟩
  have hmul : (infiniteAdeleLocalResidueToSubring k K D v ⟨a₀, ha₀⟩ : K) = (z : K) := by
    dsimp [infiniteAdeleLocalResidueToSubring, a₀, adeleUpdate, xK, zeroAdele, n, π]
    simp only [Function.update_self]
    have hπne : π ≠ 0 := by
      intro h0
      have huniform := Classical.choose_spec (v.valuation_exists_uniformizer K)
      have hπdef : v.valuation K π = WithZero.exp (-1) := by dsimp [π]; exact huniform
      rw [h0, Valuation.map_zero] at hπdef
      exact absurd hπdef.symm WithZero.exp_ne_zero
    have h1 : π ^ (D (Sum.inr v) + 1) * π ^ (-(D (Sum.inr v) + 1)) = (1 : K) := by
      rw [← zpow_add₀ hπne, add_neg_cancel, zpow_zero]
    calc
      π ^ (D (Sum.inr v) + 1) * (π ^ (-(D (Sum.inr v) + 1)) * (z : K))
          = (π ^ (D (Sum.inr v) + 1) * π ^ (-(D (Sum.inr v) + 1))) * (z : K) := by ring
      _ = (z : K) := by rw [h1, one_mul]
  simp only [infiniteAdeleLocalResidueMap, infiniteAdeleLocalResidueToSubring]
  exact congr_arg (IsDedekindDomain.HeightOneSpectrum.residueHom (K := K) v)
    (Subtype.ext_iff.mpr hmul) ▸ hz
theorem finrankAdeleFiltDiff_single_infinite (D : DivisorA k K)
    (v : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K)) :
    finrankAdeleFiltDiff k K D (D + Finsupp.single (Sum.inr v) 1) =
      placeDegree k K (Sum.inr v) := by
  let f := infiniteAdeleLocalResidueMap k K D v
  let e : (infiniteIntegers k K ⧸ v.asIdeal) ≃ₗ[k] v.asIdeal.ResidueField :=
    LinearEquiv.ofBijective
      ((Algebra.linearMap (infiniteIntegers k K ⧸ v.asIdeal)
        v.asIdeal.ResidueField).restrictScalars k)
      (Ideal.bijective_algebraMap_quotient_residueField v.asIdeal)
  letI : FiniteDimensional k v.asIdeal.ResidueField := e.finiteDimensional
  have hker := infiniteAdeleLocalResidueMap_ker k K D v
  have hsurj := infiniteAdeleLocalResidueMap_surjective k K D v
  rw [finrankAdeleFiltDiff, ← hker, f.quotKerEquivRange.finrank_eq]
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
  calc
    Module.finrank k v.asIdeal.ResidueField =
        Module.finrank k (infiniteIntegers k K ⧸ v.asIdeal) :=
      e.finrank_eq.symm
    _ = placeDegree k K (Sum.inr v) := rfl
theorem finrankAdeleFiltDiff_single_one (D : DivisorA k K) (v : PlaceA k K) :
    finrankAdeleFiltDiff k K D (D + Finsupp.single v 1) = placeDegree k K v := by
  rcases v with v | v
  · exact finrankAdeleFiltDiff_single_finite k K D v
  · exact finrankAdeleFiltDiff_single_infinite k K D v
theorem finiteAdeleFiltDiff_quotient_single (D : DivisorA k K) (v : PlaceA k K) :
    Module.Finite k ((adeleFilt k K (D + Finsupp.single v 1)) ⧸
      Submodule.comap (adeleFilt k K (D + Finsupp.single v 1)).subtype (adeleFilt k K D)) := by
  classical
  rcases v with v | v
  · letI : AddCommGroup (adeleFilt k K (D + Finsupp.single (Sum.inl v) 1)) :=
      Submodule.addCommGroup _
    letI : Module k (adeleFilt k K (D + Finsupp.single (Sum.inl v) 1)) := Submodule.module _
    let f := finiteAdeleLocalResidueMap k K D v
    let e : (ringOfIntegers k K ⧸ v.asIdeal) ≃ₗ[k] v.asIdeal.ResidueField :=
      LinearEquiv.ofBijective
        ((Algebra.linearMap (ringOfIntegers k K ⧸ v.asIdeal)
          v.asIdeal.ResidueField).restrictScalars k)
        (Ideal.bijective_algebraMap_quotient_residueField v.asIdeal)
    letI : FiniteDimensional k v.asIdeal.ResidueField := e.finiteDimensional
    let p := Submodule.comap (adeleFilt k K (D + Finsupp.single (Sum.inl v) 1)).subtype
      (adeleFilt k K D)
    haveI : Module.Finite k f.range := inferInstance
    haveI : Module.Finite k
        (adeleFilt k K (D + Finsupp.single (Sum.inl v) 1) ⧸ f.ker) :=
      Module.Finite.equiv f.quotKerEquivRange.symm
    exact Module.Finite.equiv (Submodule.quotEquivOfEq f.ker p
      (finiteAdeleLocalResidueMap_ker k K D v))
  · letI : AddCommGroup (adeleFilt k K (D + Finsupp.single (Sum.inr v) 1)) :=
      Submodule.addCommGroup _
    letI : Module k (adeleFilt k K (D + Finsupp.single (Sum.inr v) 1)) := Submodule.module _
    let f := infiniteAdeleLocalResidueMap k K D v
    let e : (infiniteIntegers k K ⧸ v.asIdeal) ≃ₗ[k] v.asIdeal.ResidueField :=
      LinearEquiv.ofBijective
        ((Algebra.linearMap (infiniteIntegers k K ⧸ v.asIdeal)
          v.asIdeal.ResidueField).restrictScalars k)
        (Ideal.bijective_algebraMap_quotient_residueField v.asIdeal)
    letI : FiniteDimensional k v.asIdeal.ResidueField := e.finiteDimensional
    let p := Submodule.comap (adeleFilt k K (D + Finsupp.single (Sum.inr v) 1)).subtype
      (adeleFilt k K D)
    haveI : Module.Finite k f.range := inferInstance
    haveI : Module.Finite k
        (adeleFilt k K (D + Finsupp.single (Sum.inr v) 1) ⧸ f.ker) :=
      Module.Finite.equiv f.quotKerEquivRange.symm
    exact Module.Finite.equiv (Submodule.quotEquivOfEq f.ker p
      (infiniteAdeleLocalResidueMap_ker k K D v))
end FunctionField.Chart
end
end
end
