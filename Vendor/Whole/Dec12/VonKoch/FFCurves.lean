-- MOVED from intake/raw/plans_2026-12-12/von_koch/FFCurves.lean@b75b7a677 (whole file, raw).
import Vendor.P2M.Theorems.Thm_AlgebraicCurve_exists_LPolynomial_of_finite
import Vendor.P2M.Theorems.Thm_AlgebraicCurve_card_effectiveDivisors_mul_eq_sum
import Vendor.P2M.Theorems.Thm_AlgebraicCurve_finite_fixedPoints_restrictAlong_iterate_and_natCard_eq_sum_divisors
import Vendor.Whole.Dec12.VonKoch.FFLefschetz
import Vendor.Whole.Dec12.VonKoch.FFVonKoch

/-!
# Von Koch for every curve over `F_q`, with Lefschetz and the fixed points from the record

For a function field `F` over a finite field `k` that is a curve in the record's sense (`AlgebraicCurve.IsCurveOver`,
essentially of finite type, constants `k`), with `N_m = Σ_{d ∣ m} d · #{places of degree d}` (`pointCount`):
* the degree of the `lcm` of the effective divisors of degree `≤ n` is `Σ_{m ≤ n} N_m` (`lcmDegPlaces_eq_sum_pointCount`);
* Lefschetz holds, with `2g` eigenvalues of product `q^g` (`lefschetz`), from the record's `L`-polynomial
  (`AlgebraicCurve.exists_LPolynomial_of_finite`) and divisor recursion (`AlgebraicCurve.card_effectiveDivisors_mul_eq_sum`)
  through `RH.FFLefschetz.lefschetz_of_LPolynomial`;
* `N_m` is the number of places of the geometric curve fixed by the `m`-th power of Frobenius (`pointCount_eq_fixedPoints`,
  the record's `AlgebraicCurve.finite_fixedPoints_restrictAlong_iterate_and_natCard_eq_sum_divisors`): the `hfix` of every
  such curve;
* von Koch's criterion: the `lcm`'s error is `O(q^{n/2})` exactly when every eigenvalue is on the light cone
  (`lcmBound_iff_lightCone`).
-/

set_option autoImplicit false

namespace RH.FFCurves

open Finset AlgebraicCurve

variable (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F] [IsCurveOver k F] [Algebra.EssFiniteType k F]

/-- The points over `F_{q^m}`: `N_m = Σ_{d ∣ m} d · #{places of degree d}`. -/
noncomputable def pointCount (m : ℕ) : ℕ :=
  ∑ d ∈ Nat.divisors m, d * Nat.card {v : Place k F | v.deg = d}

/-- The degree of the `lcm` of the effective divisors of degree `≤ n`: each place of degree `d ≤ n` enters with
multiplicity `⌊n/d⌋`. -/
noncomputable def lcmDegPlaces (n : ℕ) : ℕ :=
  ∑ d ∈ Icc 1 n, d * Nat.card {v : Place k F | v.deg = d} * (n / d)

omit [Finite k] [IsCurveOver k F] [Algebra.EssFiniteType k F] in
/-- **The `lcm` is the sum of the point counts**, for every curve: `deg lcm_n = Σ_{m ≤ n} N_m`. -/
theorem lcmDegPlaces_eq_sum_pointCount (n : ℕ) :
    lcmDegPlaces k F n = ∑ m ∈ Icc 1 n, pointCount k F m := by
  unfold lcmDegPlaces pointCount
  rw [Finset.sum_comm' (t' := Icc 1 n) (s' := fun d => {m ∈ Icc 1 n | d ∣ m})]
  · refine sum_congr rfl fun d _ => ?_
    rw [sum_const, smul_eq_mul, RH.FFVonKoch.card_dvd_Icc]
    ring
  · intro m d
    simp only [mem_Icc, Nat.mem_divisors, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, hd, hm0⟩
      exact ⟨⟨⟨h1, h2⟩, hd⟩, Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans h2⟩
    · rintro ⟨⟨⟨h1, h2⟩, hd⟩, hd1, hdn⟩
      exact ⟨⟨h1, h2⟩, hd, by omega⟩

omit [Finite k] [IsCurveOver k F] [Algebra.EssFiniteType k F] in
/-- The `lcm`'s error in the record's counts is `RH.FFVonKoch.lcmError`. -/
theorem lcmDegPlaces_sub_eq (n : ℕ) :
    (lcmDegPlaces k F n : ℂ) - ∑ m ∈ Icc 1 n, (((Nat.card k : ℝ) : ℂ) ^ m + 1) =
      RH.FFVonKoch.lcmError (Nat.card k) (pointCount k F) n := by
  rw [lcmDegPlaces_eq_sum_pointCount, RH.FFVonKoch.lcmError]
  push_cast
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun m _ => by ring

/-- **Lefschetz for every curve over `F_q`**, from the record: `2g` Frobenius eigenvalues with product `q^g` and
`N_m = q^m + 1 − Σ α^m` for `m ≥ 1`. -/
theorem lefschetz (hC : ConstantsAreBase k F) :
    ∃ S : Multiset ℂ, RH.FFVonKoch.LefschetzMS (Nat.card k) (pointCount k F) (genusFF k F) S := by
  obtain ⟨L, hdeg, h0, hfe, hA⟩ := exists_LPolynomial_of_finite k F hC
  have hq : 1 ≤ Nat.card k := Nat.card_pos
  obtain ⟨S, hcard, hprod, hN⟩ := RH.FFLefschetz.lefschetz_of_LPolynomial (Nat.card k) (genusFF k F) hq
    (fun n => Nat.card {D : Divisor k F // 0 ≤ D ∧ Divisor.degree D = (n : ℤ)}) (pointCount k F)
    (fun n => card_effectiveDivisors_mul_eq_sum k F n) L hdeg h0 hfe hA
  refine ⟨S, hcard, ?_, fun m hm => ?_⟩
  · rw [hprod]; push_cast; rfl
  · rw [hN m hm]; push_cast; rfl

/-- **Von Koch's criterion for every curve over `F_q`.** The `lcm`'s error is `O(q^{n/2})` exactly when every Frobenius
eigenvalue is on the light cone `|α| = √q`. -/
theorem lcmBound_iff_lightCone (hC : ConstantsAreBase k F) :
    ∃ S : Multiset ℂ, RH.FFVonKoch.LefschetzMS (Nat.card k) (pointCount k F) (genusFF k F) S ∧
      (RH.FFVonKoch.LcmBound (Nat.card k) (pointCount k F) ↔ ∀ α ∈ S, ‖α‖ = Real.sqrt (Nat.card k)) := by
  obtain ⟨S, hS⟩ := lefschetz k F hC
  have hq : (1 : ℝ) < Nat.card k := by exact_mod_cast Finite.one_lt_card
  exact ⟨S, hS, RH.FFVonKoch.lcmBound_iff_lightConeMS hq hS⟩

omit [Algebra.EssFiniteType k F] in
/-- **The fixed points, from the record**: over an algebraically closed `K`, with `φ` the `q`-Frobenius of the geometric
curve `F'` over the curve `F`, `N_r` is the number of places of `F'` fixed by `φ^r`. -/
theorem pointCount_eq_fixedPoints (K F' : Type*) [Field K] [IsAlgClosed K] [Field F'] [Algebra K F'] [Algebra F F']
    [IsCurveOver K F']
    (hfg : ∃ s : Finset F, IntermediateField.adjoin k (s : Set F) = ⊤)
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F F')) = ⊤)
    (φ : F' →ₐ[K] F') (hφi : φ.toRingHom.IsIntegral)
    (hφ : ∀ x : F, φ (algebraMap F F' x) = algebraMap F F' (x ^ Nat.card k)) (r : ℕ) (hr : 0 < r) :
    Nat.card (Function.fixedPoints (Place.restrictAlong φ hφi)^[r]) = pointCount k F r :=
  (finite_fixedPoints_restrictAlong_iterate_and_natCard_eq_sum_divisors k K F F' hfg hgen φ hφi hφ r hr).2

end RH.FFCurves
