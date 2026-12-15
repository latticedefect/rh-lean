-- MOVED from intake/raw/plans_2026-12-12/von_koch/FFAllCurves.lean@b75b7a677 (whole file, raw).
import Vendor.P2M.Theorems.Thm_AlgebraicCurve_sum_divisors_mul_card_places_lt_of_even
import Vendor.P2M.Theorems.Thm_AlgebraicCurve_exists_sub_le_sum_divisors_mul_card_places
import Vendor.Whole.Dec12.VonKoch.FFCurves

/-!
# Von Koch for every curve over every finite field

For every curve `F/k` over a finite field `k = F_q` in the record's sense, with no further hypothesis:
* every Frobenius eigenvalue of its Lefschetz data (`RH.FFCurves.lefschetz`) is on the light cone `|α| = √q`
  (`lightCone`). The record's two Bombieri bounds (`AlgebraicCurve.sum_divisors_mul_card_places_lt_of_even` from above at
  even `r`, `AlgebraicCurve.exists_sub_le_sum_divisors_mul_card_places` from below along `r ∈ m ℕ`) bound the power sums
  `Σ α^r = q^r + 1 − N_r` by `C q^{r/2}` along `r = 2mj`, `j` large; `RH.FFVonKoch.norm_le_of_powerSum_le_progression`
  puts every `|α| ≤ √q`, and the product `q^g` of the `2g` eigenvalues puts them on the cone;
* the degree of the `lcm` of the effective divisors of degree `≤ n` is `Σ_{m ≤ n} (q^m + 1) + O(q^{n/2})`
  (`lcmDegPlaces_bound`): the Poincaré-sphere paper's `lcm` criterion, over every global function field, holds.
-/

set_option autoImplicit false

namespace RH.FFAllCurves

open Finset AlgebraicCurve RH.FFVonKoch RH.FFCurves

variable (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F] [IsCurveOver k F] [Algebra.EssFiniteType k F]

/-- **Weil for every curve over `F_q`**, through Lefschetz and the record's Bombieri bounds: the Lefschetz eigenvalues are
all on the light cone. -/
theorem lightCone (hC : ConstantsAreBase k F) :
    ∃ S : Multiset ℂ, LefschetzMS (Nat.card k) (pointCount k F) (genusFF k F) S ∧
      ∀ α ∈ S, ‖α‖ = Real.sqrt (Nat.card k) := by
  obtain ⟨S, hS⟩ := lefschetz k F hC
  refine ⟨S, hS, ?_⟩
  have hq2 : 1 < Nat.card k := Finite.one_lt_card
  have hq1 : (1 : ℝ) ≤ Nat.card k := by exact_mod_cast hq2.le
  have hR : 0 < Real.sqrt (Nat.card k) := Real.sqrt_pos.2 (by linarith)
  obtain ⟨m0, hm0, c, hlow⟩ := exists_sub_le_sum_divisors_mul_card_places k F hC
  have hMpos : 0 < 2 * m0 := by omega
  have hbig : ∀ j, (genusFF k F + 1) ^ 4 + 1 ≤ j → (genusFF k F + 1) ^ 4 < Nat.card k ^ (2 * m0 * j) := by
    intro j hj
    calc (genusFF k F + 1) ^ 4 < j := by omega
      _ < 2 ^ j := Nat.lt_two_pow_self
      _ ≤ 2 ^ (2 * m0 * j) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left j hMpos)
      _ ≤ Nat.card k ^ (2 * m0 * j) := Nat.pow_le_pow_left hq2 _
  let α : Fin S.toList.length → ℂ := fun i => S.toList.get i
  have hps : ∀ j, (genusFF k F + 1) ^ 4 + 1 ≤ j →
      ‖∑ i, α i ^ (2 * m0 * j)‖ ≤ (|c| + (2 * (genusFF k F : ℝ) + 1)) * Real.sqrt (Nat.card k) ^ (2 * m0 * j) := by
    intro j hj
    have hj1 : 1 ≤ j := by omega
    have hr0 : 0 < 2 * m0 * j := Nat.mul_pos hMpos hj1
    have hlo : (Nat.card k : ℝ) ^ (2 * m0 * j) + 1 - c * Real.sqrt (Nat.card k) ^ (2 * m0 * j) ≤
        (pointCount k F (2 * m0 * j) : ℝ) :=
      hlow (2 * m0 * j) hr0 (Dvd.dvd.mul_right (dvd_mul_left m0 2) j)
    have hup : (pointCount k F (2 * m0 * j) : ℝ) < (Nat.card k : ℝ) ^ (2 * m0 * j) + 1 +
        (2 * (genusFF k F : ℝ) + 1) * Real.sqrt (Nat.card k) ^ (2 * m0 * j) :=
      sum_divisors_mul_card_places_lt_of_even k F hC (2 * m0 * j) ⟨m0 * j, by ring⟩ (hbig j hj)
    rw [sum_get_pow]
    have hN := hS.2.2 (2 * m0 * j) (by omega)
    have e : (S.map (· ^ (2 * m0 * j))).sum =
        (((Nat.card k : ℝ) ^ (2 * m0 * j) + 1 - (pointCount k F (2 * m0 * j) : ℝ) : ℝ) : ℂ) := by
      have hN' := hN
      push_cast at hN' ⊢
      rw [hN']
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hs : 0 ≤ Real.sqrt (Nat.card k) ^ (2 * m0 * j) := by positivity
    have hg : 0 ≤ (2 * (genusFF k F : ℝ) + 1) := by positivity
    have hc : c * Real.sqrt (Nat.card k) ^ (2 * m0 * j) ≤ |c| * Real.sqrt (Nat.card k) ^ (2 * m0 * j) :=
      mul_le_mul_of_nonneg_right (le_abs_self c) hs
    have hca : 0 ≤ |c| * Real.sqrt (Nat.card k) ^ (2 * m0 * j) := mul_nonneg (abs_nonneg c) hs
    have hgs : 0 ≤ (2 * (genusFF k F : ℝ) + 1) * Real.sqrt (Nat.card k) ^ (2 * m0 * j) := mul_nonneg hg hs
    constructor <;> nlinarith
  have hle : ∀ x ∈ S, ‖x‖ ≤ Real.sqrt (Nat.card k) := by
    intro x hx
    obtain ⟨i, hi⟩ := List.get_of_mem (Multiset.mem_toList.2 hx)
    have := norm_le_of_powerSum_le_progression α hMpos hR hps i
    change ‖S.toList.get i‖ ≤ _ at this
    rwa [hi] at this
  exact lightConeMS_of_norm_le hq1 hS hle

/-- The `lcm` bound for every curve over `F_q`. -/
theorem lcmBound (hC : ConstantsAreBase k F) : LcmBound (Nat.card k) (pointCount k F) := by
  obtain ⟨S, hS, hcone⟩ := lightCone k F hC
  have hq : (1 : ℝ) < Nat.card k := by exact_mod_cast Finite.one_lt_card
  exact lcmBound_of_lightConeMS hq hS fun α hα => (hcone α hα).le

/-- **Von Koch for every curve over every finite field.** The degree of the `lcm` of the effective divisors of degree
`≤ n` is `Σ_{m ≤ n} (q^m + 1) + O(q^{n/2})`. -/
theorem lcmDegPlaces_bound (hC : ConstantsAreBase k F) :
    ∃ C : ℝ, ∀ n, 1 ≤ n →
      ‖(lcmDegPlaces k F n : ℂ) - ∑ m ∈ Icc 1 n, (((Nat.card k : ℝ) : ℂ) ^ m + 1)‖ ≤
        C * Real.sqrt (Nat.card k) ^ n := by
  obtain ⟨C, hC'⟩ := lcmBound k F hC
  exact ⟨C, fun n hn => by rw [lcmDegPlaces_sub_eq]; exact hC' n hn⟩

end RH.FFAllCurves
