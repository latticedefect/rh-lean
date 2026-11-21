import Mathlib
import Theorems.Thm_RH_riemann_hypothesis
import Theorems.Thm_RH_generalized_riemann_hypothesis

/-- Solution side: the same statement, proved by this tree's root `RH.riemann_hypothesis`.
Builds only once the root is proved; until then this file is the contract, not a check. -/
theorem RH_for_comparator : RiemannHypothesis :=
  RH.riemann_hypothesis

/-- Solution side: the same statement, proved by this tree's second root `RH.generalized_riemann_hypothesis`. -/
theorem GRH_for_comparator : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  RH.generalized_riemann_hypothesis

/-! The strip forms from the nonvanishing statement: a zero of `L(χ, s)` in `0 < Re s < 1` is a zero of the primitive
character inducing `χ` (the Euler factors `1 - χ(p) p^{-s}` do not vanish for `Re s > 0`), hence of the completed
`L`-function (the gamma factor does not vanish for `Re s > 0`); the functional equation of the inverse primitive
character moves it to `1 - s`. Right of the line either point contradicts the nonvanishing statement. -/
namespace GRHStrip

open DirichletCharacter Complex

lemma eulerFactor_ne_zero {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 0 < s.re) {p : ℕ}
    (hp : p.Prime) : 1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : χ p * (p : ℂ) ^ (-s) = 1 := by linear_combination -h
  have hpow : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos hp.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hn : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    calc ‖χ p‖ * ‖(p : ℂ) ^ (-s)‖ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ := by
          gcongr; exact χ.norm_le_one _
      _ < 1 := by rwa [one_mul]
  rw [h1, norm_one] at hn
  exact lt_irrefl _ hn

lemma LFunction_primitiveCharacter_eq_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s ≠ 1) (hz : LFunction χ s = 0) :
    haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    LFunction χ.primitiveCharacter s = 0 := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter (s := s) (Or.inr hs1)
  rw [changeLevel_primitiveCharacter] at hc
  rw [hc] at hz
  rcases mul_eq_zero.1 hz with h | h
  · exact h
  · obtain ⟨p, hp, hp0⟩ := Finset.prod_eq_zero_iff.1 h
    exact absurd hp0 (eulerFactor_ne_zero _ hs0 (Nat.prime_of_mem_primeFactors hp))

lemma gammaFactor_ne_zero {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    gammaFactor χ s ≠ 0 := by
  unfold gammaFactor
  split_ifs
  · exact Gammaℝ_ne_zero_of_re_pos hs
  · exact Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)

lemma completedLFunction_eq_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 0 < s.re) (hz : LFunction χ s = 0) : completedLFunction χ s = 0 := by
  have h := LFunction_eq_completed_div_gammaFactor χ s (Or.inl (by rintro rfl; simp at hs))
  rw [hz, eq_comm, div_eq_zero_iff] at h
  exact h.resolve_right (gammaFactor_ne_zero χ hs)

lemma LFunction_eq_zero_of_completed {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 0 < s.re) (hz : completedLFunction χ s = 0) : LFunction χ s = 0 := by
  rw [LFunction_eq_completed_div_gammaFactor χ s (Or.inl (by rintro rfl; simp at hs)), hz, zero_div]

theorem zeros_of_grh (h : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 := by
  intro N _ χ s h0 h1 hz
  have hs1 : s ≠ 1 := by rintro rfl; simp at h1
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hz0 := LFunction_primitiveCharacter_eq_zero χ h0 hs1 hz
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hprim : IsPrimitive χ.primitiveCharacter⁻¹ := by
      rw [isPrimitive_def, conductor_inv]; exact χ.primitiveCharacter_isPrimitive
    have hfe := hprim.completedLFunction_one_sub s
    rw [inv_inv, completedLFunction_eq_zero _ h0 hz0, mul_zero] at hfe
    have hre : 0 < (1 - s).re := by rw [sub_re, one_re]; linarith
    refine h _ χ.primitiveCharacter⁻¹ (1 - s) (by rw [sub_re, one_re]; linarith)
      (Or.inr ?_) (LFunction_eq_zero_of_completed _ hre hfe)
    intro e
    have : s = 0 := by linear_combination -e
    rw [this, zero_re] at h0
    exact lt_irrefl _ h0
  · exact heq
  · exact absurd hz0 (h _ χ.primitiveCharacter s hgt (Or.inr hs1))

end GRHStrip

/-- Solution side: the strip form, from the second root by `GRHStrip.zeros_of_grh`. -/
theorem GRH_zeros_for_comparator : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 :=
  GRHStrip.zeros_of_grh RH.generalized_riemann_hypothesis

/-- Solution side: the strip form for primitive characters, the case `χ.IsPrimitive` of the strip form. -/
theorem GRH_primitive_zeros_for_comparator : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 :=
  fun N _ χ _ s h0 h1 hz => GRH_zeros_for_comparator N χ s h0 h1 hz
