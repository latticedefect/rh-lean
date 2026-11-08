import Mathlib

/-!
# Vanishing integrals count a pair's position mod 2

Near a pair of zeros the critical trail's velocity is `≈ e^{-iκt} c (t² - q)` in the rescaled variable:
`q = A² > 0` for two on-line zeros at `±A` (two cusps), `q = -a² < 0` for a pair that has left the line by `a`
(no cusps), `q = 0` for a double zero. The model trail is `P_q(x) = ∫₀ˣ e^{-is}(s² - q) ds` (the bridge model of
V62 with `A²` replaced by any real `q`).

A **mirror vanishing integral** is `∫_{-x}^{x} e^{-is}(s² - q) ds = 0`, i.e. `P_q(-x) = P_q(x)`: a self-crossing of
the trail over the pair.

* `pairTrail_eq`, `pairTrail_re`, `pairTrail_neg`, **`pairTrail_cross_iff`**: closed form, mirror symmetry, and
  `P_q(-x) = P_q(x) ⟺ (x² - 2 - q) sin x + 2x cos x = 0`.
* **`crossings_offline`**: `q ≤ 0` (the pair has left the line, or is double): exactly ONE mirror vanishing integral
  with `x ∈ (0, π]`.
* **`crossings_online_close`**: `0 < q < π²/4 - 2` (a close on-line pair): exactly TWO.
* **`crossings_online_far`**: `π²/4 - 2 < q < π²/4`: NONE.
* **`crossings_odd_iff_offline`**: for `q < π²/4`, `q ≠ π²/4 - 2`, the number of vanishing integrals over the pair is
  odd iff `q ≤ 0`. Parity of vanishing integrals detects whether the pair sits on the line.
-/

open Complex Real Set

namespace Generations

/-- The pair model trail. -/
noncomputable def pairTrail (q x : ℝ) : ℂ := ∫ s in (0 : ℝ)..x, exp (-(s : ℂ) * I) * ((s : ℂ) ^ 2 - (q : ℂ))

lemma pair_hasDerivAt (q s : ℝ) :
    HasDerivAt (fun s : ℝ => exp (-(s : ℂ) * I) * (I * (s : ℂ) ^ 2 + 2 * s - I * (2 + (q : ℂ))))
      (exp (-(s : ℂ) * I) * ((s : ℂ) ^ 2 - (q : ℂ))) s := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
  have he : HasDerivAt (fun s : ℝ => exp (-(s : ℂ) * I)) (exp (-(s : ℂ) * I) * (-1 * I)) s :=
    ((h1.neg.mul_const I)).cexp
  have hq : HasDerivAt (fun s : ℝ => I * (s : ℂ) ^ 2 + 2 * s - I * (2 + (q : ℂ)))
      (I * (2 * (s : ℂ)) + 2) s := by
    have := (((h1.pow 2).const_mul I).add (h1.const_mul 2)).sub_const (I * (2 + (q : ℂ)))
    convert this using 1
    push_cast; ring
  convert he.mul hq using 1
  ring_nf
  rw [I_sq]
  ring

theorem pairTrail_eq (q x : ℝ) :
    pairTrail q x = exp (-(x : ℂ) * I) * (I * (x : ℂ) ^ 2 + 2 * x - I * (2 + (q : ℂ))) + I * (2 + (q : ℂ)) := by
  unfold pairTrail
  have hc : Continuous fun s : ℝ => exp (-(s : ℂ) * I) * ((s : ℂ) ^ 2 - (q : ℂ)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => pair_hasDerivAt q s) (hc.intervalIntegrable _ _)]
  simp

/-- `(x² - 2 - q) sin x + 2x cos x`. -/
noncomputable def pairRe (q x : ℝ) : ℝ := (x ^ 2 - 2 - q) * Real.sin x + 2 * x * Real.cos x

theorem pairTrail_re (q x : ℝ) : (pairTrail q x).re = pairRe q x := by
  rw [pairTrail_eq, pairRe]
  have e : exp (-(x : ℂ) * I) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * I := by
    rw [show -(x : ℂ) * I = ((-x : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I]
    rw [← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [e]
  simp [Complex.mul_re, Complex.mul_im, pow_two, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  ring

theorem pairTrail_neg (q x : ℝ) : pairTrail q (-x) = -(starRingEnd ℂ) (pairTrail q x) := by
  rw [pairTrail_eq, pairTrail_eq]
  simp only [map_add, map_mul, map_sub, Complex.conj_I, map_pow, Complex.conj_ofReal, map_ofNat]
  rw [← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

/-- **A mirror vanishing integral over the pair is a zero of `pairRe`.** -/
theorem pairTrail_cross_iff (q x : ℝ) : pairTrail q (-x) = pairTrail q x ↔ pairRe q x = 0 := by
  rw [pairTrail_neg, ← pairTrail_re]
  constructor
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · intro h
    apply Complex.ext <;> simp [h]

lemma pairRe_hasDerivAt (q x : ℝ) : HasDerivAt (pairRe q) ((x ^ 2 - q) * Real.cos x) x := by
  have h := ((((hasDerivAt_id x).pow 2).sub_const 2).sub_const q).mul (Real.hasDerivAt_sin x) |>.add
    (((hasDerivAt_id x).const_mul 2).mul (Real.hasDerivAt_cos x))
  unfold pairRe
  convert h using 1
  simp
  ring

lemma pairRe_cont (q : ℝ) : Continuous (pairRe q) := by unfold pairRe; fun_prop

lemma pairRe_zero (q : ℝ) : pairRe q 0 = 0 := by simp [pairRe]

lemma pairRe_pi (q : ℝ) : pairRe q π = -2 * π := by simp [pairRe]

lemma pairRe_half_pi (q : ℝ) : pairRe q (π / 2) = π ^ 2 / 4 - 2 - q := by simp [pairRe]; ring

/-- The vanishing integrals over the pair, `x ∈ (0, π]`. -/
def pairCrossings (q : ℝ) : Set ℝ := {x ∈ Ioc 0 π | pairTrail q (-x) = pairTrail q x}

lemma pairCrossings_eq (q : ℝ) : pairCrossings q = {x ∈ Ioc 0 π | pairRe q x = 0} := by
  ext x; simp only [pairCrossings, Set.mem_setOf_eq, pairTrail_cross_iff]

/-! ### Monotone pieces -/

lemma pairRe_strictAnti_hi {q : ℝ} (hq : q < (π / 2) ^ 2) : StrictAntiOn (pairRe q) (Icc (π / 2) π) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (pairRe_cont q).continuousOn (fun x hx => ?_)
  rw [interior_Icc] at hx
  rw [(pairRe_hasDerivAt q x).deriv]
  have hc : Real.cos x < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hx.1 (by linarith [hx.2, Real.pi_pos])
  have hx0 : 0 < π / 2 := by positivity
  have : 0 < x ^ 2 - q := by nlinarith [hx.1]
  exact mul_neg_of_pos_of_neg this hc

lemma pairRe_strictMono_lo {q : ℝ} {a : ℝ} (ha : 0 ≤ a) (hq : q ≤ a ^ 2) :
    StrictMonoOn (pairRe q) (Icc a (π / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (pairRe_cont q).continuousOn (fun x hx => ?_)
  rw [interior_Icc] at hx
  rw [(pairRe_hasDerivAt q x).deriv]
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, ha, Real.pi_pos], hx.2⟩
  have : 0 < x ^ 2 - q := by nlinarith [hx.1]
  exact mul_pos this hc

lemma pairRe_strictAnti_0A {A : ℝ} (hA : 0 < A) (hA2 : A < π / 2) :
    StrictAntiOn (pairRe (A ^ 2)) (Icc 0 A) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (pairRe_cont _).continuousOn (fun x hx => ?_)
  rw [interior_Icc] at hx
  rw [(pairRe_hasDerivAt _ x).deriv]
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have : x ^ 2 - A ^ 2 < 0 := by nlinarith [hx.1, hx.2]
  exact mul_neg_of_neg_of_pos this hc

lemma pairRe_at_A {A : ℝ} (hA : 0 < A) (hA2 : A < π / 2) : pairRe (A ^ 2) A < 0 := by
  have hc : 0 < Real.cos A := Real.cos_pos_of_mem_Ioo ⟨by linarith, hA2⟩
  have ht : A < Real.tan A := Real.lt_tan hA hA2
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
  simp only [pairRe]
  nlinarith

lemma pi_sq_div_four_sub_two_pos : 0 < π ^ 2 / 4 - 2 := by
  have := Real.pi_gt_three; nlinarith

/-! ### The three regimes -/

/-- **A pair that has left the line (or a double zero) leaves exactly ONE vanishing integral.** -/
theorem crossings_offline {q : ℝ} (hq : q ≤ 0) : (pairCrossings q).ncard = 1 := by
  have hπ := Real.pi_pos
  have hmid : 0 < pairRe q (π / 2) := by rw [pairRe_half_pi]; linarith [pi_sq_div_four_sub_two_pos]
  have hend : pairRe q π < 0 := by rw [pairRe_pi]; linarith
  obtain ⟨x₀, hx₀, h₀⟩ := intermediate_value_Ioo' (by linarith : π / 2 ≤ π) (pairRe_cont q).continuousOn
    ⟨hend, hmid⟩
  have hqsq : q < (π / 2) ^ 2 := by nlinarith
  have hlo := pairRe_strictMono_lo (q := q) (a := 0) le_rfl (by nlinarith)
  have hhi := pairRe_strictAnti_hi hqsq
  rw [pairCrossings_eq, Set.ncard_eq_one]
  refine ⟨x₀, ?_⟩
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨hx0, hxπ⟩, hx⟩
    rcases le_total x (π / 2) with h | h
    · have := hlo ⟨le_rfl, by linarith⟩ ⟨hx0.le, h⟩ hx0
      rw [pairRe_zero, hx] at this
      exact absurd this (lt_irrefl 0)
    · exact hhi.injOn ⟨h, hxπ⟩ ⟨hx₀.1.le, hx₀.2.le⟩ (hx.trans h₀.symm)
  · rintro rfl
    exact ⟨⟨by linarith [hx₀.1], hx₀.2.le⟩, h₀⟩

/-- **A close pair on the line leaves exactly TWO vanishing integrals** (a bridge pair). -/
theorem crossings_online_close {q : ℝ} (hq0 : 0 < q) (hq : q < π ^ 2 / 4 - 2) : (pairCrossings q).ncard = 2 := by
  have hπ := Real.pi_pos
  set A : ℝ := Real.sqrt q with hAdef
  have hA0 : 0 < A := Real.sqrt_pos.mpr hq0
  have hAsq : A ^ 2 = q := Real.sq_sqrt hq0.le
  have hA2 : A < π / 2 := by
    have : A ^ 2 < (π / 2) ^ 2 := by rw [hAsq]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  rw [← hAsq] at hq ⊢
  have hmid : 0 < pairRe (A ^ 2) (π / 2) := by rw [pairRe_half_pi]; linarith
  have hend : pairRe (A ^ 2) π < 0 := by rw [pairRe_pi]; linarith
  have hfA := pairRe_at_A hA0 hA2
  obtain ⟨x₁, hx₁, h₁⟩ := intermediate_value_Ioo hA2.le (pairRe_cont _).continuousOn ⟨hfA, hmid⟩
  obtain ⟨x₂, hx₂, h₂⟩ := intermediate_value_Ioo' (by linarith : π / 2 ≤ π) (pairRe_cont _).continuousOn
    ⟨hend, hmid⟩
  have h0A := pairRe_strictAnti_0A hA0 hA2
  have hAm := pairRe_strictMono_lo (q := A ^ 2) (a := A) hA0.le le_rfl
  have hhi := pairRe_strictAnti_hi (q := A ^ 2) (by nlinarith)
  have hne : x₁ ≠ x₂ := by intro h; linarith [hx₁.2, hx₂.1]
  have hset : {x ∈ Ioc 0 π | pairRe (A ^ 2) x = 0} = {x₁, x₂} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨hx0, hxπ⟩, hx⟩
      rcases le_total x A with h | h
      · have := h0A ⟨le_rfl, hA0.le⟩ ⟨hx0.le, h⟩ hx0
        rw [pairRe_zero, hx] at this
        exact absurd this (lt_irrefl 0)
      · rcases le_total x (π / 2) with h' | h'
        · left; exact hAm.injOn ⟨h, h'⟩ ⟨hx₁.1.le, hx₁.2.le⟩ (hx.trans h₁.symm)
        · right; exact hhi.injOn ⟨h', hxπ⟩ ⟨hx₂.1.le, hx₂.2.le⟩ (hx.trans h₂.symm)
    · rintro (rfl | rfl)
      · exact ⟨⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩, h₁⟩
      · exact ⟨⟨by linarith [hx₂.1], hx₂.2.le⟩, h₂⟩
  rw [pairCrossings_eq, hset, Set.ncard_pair hne]

/-- **A far on-line pair leaves no vanishing integral** over it. -/
theorem crossings_online_far {q : ℝ} (hq : π ^ 2 / 4 - 2 < q) (hq2 : q < π ^ 2 / 4) :
    (pairCrossings q).ncard = 0 := by
  have hπ := Real.pi_pos
  have hq0 : 0 < q := lt_trans pi_sq_div_four_sub_two_pos hq
  set A : ℝ := Real.sqrt q with hAdef
  have hA0 : 0 < A := Real.sqrt_pos.mpr hq0
  have hAsq : A ^ 2 = q := Real.sq_sqrt hq0.le
  have hA2 : A < π / 2 := by
    have : A ^ 2 < (π / 2) ^ 2 := by rw [hAsq]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  rw [← hAsq] at hq ⊢
  have hmid : pairRe (A ^ 2) (π / 2) < 0 := by rw [pairRe_half_pi]; linarith
  have h0A := pairRe_strictAnti_0A hA0 hA2
  have hAm := pairRe_strictMono_lo (q := A ^ 2) (a := A) hA0.le le_rfl
  have hhi := pairRe_strictAnti_hi (q := A ^ 2) (by nlinarith)
  have hempty : pairCrossings (A ^ 2) = ∅ := by
    rw [pairCrossings_eq]
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, Set.mem_Ioc]
    rintro ⟨hx0, hxπ⟩ hx
    rcases le_total x A with h | h
    · have := h0A ⟨le_rfl, hA0.le⟩ ⟨hx0.le, h⟩ hx0
      rw [pairRe_zero, hx] at this
      exact lt_irrefl 0 this
    · rcases le_total x (π / 2) with h' | h'
      · have := hAm.monotoneOn ⟨h, h'⟩ ⟨hA2.le, le_rfl⟩ h'
        rw [hx] at this; linarith
      · have := hhi.antitoneOn ⟨le_rfl, by linarith⟩ ⟨h', hxπ⟩ h'
        rw [hx] at this; linarith
  rw [hempty, Set.ncard_empty]

/-- **Parity law.** For `q < π²/4`, `q ≠ π²/4 - 2`: the number of vanishing integrals over the pair is odd iff the
pair is off the line (or double), `q ≤ 0`. -/
theorem crossings_odd_iff_offline {q : ℝ} (hq : q < π ^ 2 / 4) (hne : q ≠ π ^ 2 / 4 - 2) :
    Odd (pairCrossings q).ncard ↔ q ≤ 0 := by
  constructor
  · intro hodd
    by_contra hpos
    push_neg at hpos
    rcases lt_or_gt_of_ne hne with h | h
    · rw [crossings_online_close hpos h] at hodd
      exact absurd hodd (by decide)
    · rw [crossings_online_far h hq] at hodd
      exact absurd hodd (by decide)
  · intro h
    rw [crossings_offline h]
    exact odd_one

end Generations
