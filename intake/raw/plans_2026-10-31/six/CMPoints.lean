import Mathlib

/-!
# `RH.CMPoints.fricke_pairing_eq_zero`, `RH.CMPoints.fricke_mass_eq_half` (2026-10-31)
`conj ω = ω²`, `1 + ω + ω² = 0`; the three swaps of `ZMod 3` by `decide`; the masses from `normSq_add/sub`, `|ω| = 1`
and the pairing. LSP-checked at the pin, pure trio. Intake (not built).
-/

namespace RH.CMPoints

lemma conj_eq_sq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : (starRingEnd ℂ) ω = ω ^ 2 := by
  have h3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hn : ‖ω‖ = 1 := hω.norm'_eq_one (by norm_num)
  have h1 : (starRingEnd ℂ) ω * ω = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  calc (starRingEnd ℂ) ω = (starRingEnd ℂ) ω * ω ^ 3 := by rw [h3, mul_one]
    _ = ((starRingEnd ℂ) ω * ω) * ω ^ 2 := by ring
    _ = ω ^ 2 := by rw [h1, one_mul]

lemma one_add_add {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : 1 + ω + ω ^ 2 = 0 := by
  have := hω.geom_sum_eq_zero (by norm_num : 1 < 3)
  simpa [Finset.sum_range_succ] using this

lemma sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) : ∑ k, f k = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

lemma swap_cases {σ : Equiv.Perm (ZMod 3)} (hσ : σ.IsSwap) :
    σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 := by
  obtain ⟨a, b, hab, rfl⟩ := hσ
  revert a b; decide

lemma val0 : (0 : ZMod 3).val = 0 := rfl
lemma val1 : (1 : ZMod 3).val = 1 := rfl
lemma val2 : (2 : ZMod 3).val = 2 := rfl
lemma swap012 : Equiv.swap (0 : ZMod 3) 1 2 = 2 := by decide
lemma swap021 : Equiv.swap (0 : ZMod 3) 2 1 = 1 := by decide
lemma swap120 : Equiv.swap (1 : ZMod 3) 2 0 = 0 := by decide

theorem fricke_pairing_eq_zero {ω : ℂ} (hω : IsPrimitiveRoot ω 3) {σ : Equiv.Perm (ZMod 3)} (hσ : σ.IsSwap) :
    ∑ k : ZMod 3, (starRingEnd ℂ) (ω ^ k.val) * ω ^ (σ k).val = 0 := by
  have hc := conj_eq_sq hω
  have h3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hs := one_add_add hω
  rw [sum_zmod3]
  rcases swap_cases hσ with rfl | rfl | rfl
  · simp only [map_pow, hc, Equiv.swap_apply_left, Equiv.swap_apply_right, swap012, val0, val1, val2]
    linear_combination hs + (ω ^ 3 + 1) * h3
  · simp only [map_pow, hc, Equiv.swap_apply_left, Equiv.swap_apply_right, swap021, val0, val1, val2]
    linear_combination ω ^ 2 * hs
  · simp only [map_pow, hc, Equiv.swap_apply_left, Equiv.swap_apply_right, swap120, val0, val1, val2]
    linear_combination hs + (ω + ω ^ 2) * h3

theorem fricke_mass_eq_half {ω : ℂ} (hω : IsPrimitiveRoot ω 3) {σ : Equiv.Perm (ZMod 3)} (hσ : σ.IsSwap) :
    ∑ k : ZMod 3, ‖(ω ^ k.val + ω ^ (σ k).val) / 2‖ ^ 2 = 3 / 2 ∧
      ∑ k : ZMod 3, ‖(ω ^ k.val - ω ^ (σ k).val) / 2‖ ^ 2 = 3 / 2 := by
  have hn : ‖ω‖ = 1 := hω.norm'_eq_one (by norm_num)
  have hp := fricke_pairing_eq_zero hω hσ
  have hq : ∑ k : ZMod 3, (ω ^ k.val * (starRingEnd ℂ) (ω ^ (σ k).val)).re = 0 := by
    have : ∑ k : ZMod 3, ω ^ k.val * (starRingEnd ℂ) (ω ^ (σ k).val)
        = (starRingEnd ℂ) (∑ k : ZMod 3, (starRingEnd ℂ) (ω ^ k.val) * ω ^ (σ k).val) := by
      simp [map_sum]
    rw [← Complex.re_sum, this, hp, map_zero, Complex.zero_re]
  have hu : ∀ n : ℕ, Complex.normSq (ω ^ n) = 1 := by
    intro n; rw [Complex.normSq_eq_norm_sq, norm_pow, hn]; simp
  have h4 : Complex.normSq 2 = 4 := by rw [Complex.normSq_ofNat]; norm_num
  constructor
  · calc ∑ k : ZMod 3, ‖(ω ^ k.val + ω ^ (σ k).val) / 2‖ ^ 2
        = ∑ k : ZMod 3, (1 / 2 + (ω ^ k.val * (starRingEnd ℂ) (ω ^ (σ k).val)).re / 2) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_add, hu, hu, h4]; ring
      _ = 3 / 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hq]; simp
  · calc ∑ k : ZMod 3, ‖(ω ^ k.val - ω ^ (σ k).val) / 2‖ ^ 2
        = ∑ k : ZMod 3, (1 / 2 - (ω ^ k.val * (starRingEnd ℂ) (ω ^ (σ k).val)).re / 2) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_sub, hu, hu, h4]; ring
      _ = 3 / 2 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hq]; simp

end RH.CMPoints
