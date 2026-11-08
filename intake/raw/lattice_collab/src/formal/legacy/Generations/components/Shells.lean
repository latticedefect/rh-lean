import Mathlib

/-!
# Lattice pinning of a prime shell (V57)

For a shell of integers `(A, B]` and `s` with `Re s > 0`:

* `primeMiss`     = `Σ_{A<p≤B prime} p^{-s} - ∫_A^B x^{-s} dx / log x`        (the primes against their density)
* `compMiss`      = `Σ_{A<n≤B composite} n^{-s} - ∫_A^B x^{-s} (1 - 1/log x) dx`  (the rest against theirs)
* `intMiss`       = `Σ_{A<n≤B} n^{-s} - ∫_A^B x^{-s} dx`                       (all integers against `dx`)

* `shell_identity`: `primeMiss + compMiss = intMiss` (exact).
* `norm_intMiss_le`: **the integers are pinned**: `‖intMiss‖ ≤ (B - A) ‖s‖ A^{-Re s - 1}`. Proved by induction on `B`
  with the mean value inequality for `x ↦ x^{-s}` on each unit step. This is where `ℤ` being a lattice enters: one point
  per unit length.
* `lattice_pinning`: hence `‖primeMiss + compMiss‖ ≤ (B - A) ‖s‖ A^{-Re s - 1}`: in every shell the composites' miss
  cancels the primes' miss, to within the lattice's pinning error.
-/

open Complex MeasureTheory intervalIntegral Set
open scoped Interval

namespace Generations

/-- Twisted sum over the integers of `(A, B]` satisfying `q`. -/
noncomputable def shellSum (q : ℕ → Prop) [DecidablePred q] (A B : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ (Finset.Ioc A B).filter q, (n : ℂ) ^ (-s)

noncomputable def intDensity (A B : ℕ) (s : ℂ) : ℂ := ∫ x in (A : ℝ)..B, (x : ℂ) ^ (-s)

noncomputable def primeDensity (A B : ℕ) (s : ℂ) : ℂ :=
  ∫ x in (A : ℝ)..B, (x : ℂ) ^ (-s) / (Real.log x : ℂ)

noncomputable def compDensity (A B : ℕ) (s : ℂ) : ℂ :=
  ∫ x in (A : ℝ)..B, (x : ℂ) ^ (-s) * (1 - 1 / (Real.log x : ℂ))

noncomputable def primeMiss (A B : ℕ) (s : ℂ) : ℂ := shellSum Nat.Prime A B s - primeDensity A B s

noncomputable def compMiss (A B : ℕ) (s : ℂ) : ℂ :=
  shellSum (fun n => ¬ n.Prime) A B s - compDensity A B s

noncomputable def intMiss (A B : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Ioc A B, (n : ℂ) ^ (-s)) - intDensity A B s

lemma continuousOn_ofReal_cpow (s : ℂ) : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Ioi 0) := by
  intro x hx
  by_cases h : s = 0
  · subst h; simp only [neg_zero, Complex.cpow_zero]; exact continuousWithinAt_const
  exact (hasDerivAt_ofReal_cpow_const (ne_of_gt hx) (neg_ne_zero.mpr h)).continuousAt.continuousWithinAt

lemma continuousOn_log_inv : ContinuousOn (fun x : ℝ => 1 / (Real.log x : ℂ)) (Ioi 1) := by
  intro x hx
  have hx0 : x ≠ 0 := by have : (1 : ℝ) < x := hx; linarith
  have hl : (Real.log x : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (show (1 : ℝ) < x from hx)).ne'
  exact ((continuous_const.continuousAt).div
    ((Complex.continuous_ofReal.continuousAt).comp (Real.continuousAt_log hx0)) hl).continuousWithinAt

lemma uIcc_subset_Ioi {A B : ℕ} {c : ℝ} (hc : c < A) (hAB : A ≤ B) : uIcc (A : ℝ) B ⊆ Ioi c := by
  rw [uIcc_of_le (by exact_mod_cast hAB)]
  intro x hx; exact lt_of_lt_of_le hc hx.1

/-- **Shell identity**: primes' miss + composites' miss = integers' miss. -/
theorem shell_identity {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) (s : ℂ) :
    primeMiss A B s + compMiss A B s = intMiss A B s := by
  have hA1 : (1 : ℝ) < A := by exact_mod_cast (show 1 < A by omega)
  have hsub1 : uIcc (A : ℝ) B ⊆ Ioi 1 := uIcc_subset_Ioi hA1 hAB
  have hsub0 : uIcc (A : ℝ) B ⊆ Ioi 0 := hsub1.trans (Ioi_subset_Ioi zero_le_one)
  have hf : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s)) (uIcc (A : ℝ) B) :=
    (continuousOn_ofReal_cpow s).mono hsub0
  have hg : ContinuousOn (fun x : ℝ => 1 / (Real.log x : ℂ)) (uIcc (A : ℝ) B) :=
    continuousOn_log_inv.mono hsub1
  have i1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s) / (Real.log x : ℂ)) volume A B := by
    refine (ContinuousOn.intervalIntegrable ?_)
    have := hf.mul hg
    refine this.congr (fun x _ => ?_); simp [div_eq_mul_inv]
  have i2 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s) * (1 - 1 / (Real.log x : ℂ))) volume A B :=
    (hf.mul (continuousOn_const.sub hg)).intervalIntegrable
  have hdens : primeDensity A B s + compDensity A B s = intDensity A B s := by
    unfold primeDensity compDensity intDensity
    rw [← intervalIntegral.integral_add i1 i2]
    congr 1; ext x; ring
  have hsum : shellSum Nat.Prime A B s + shellSum (fun n => ¬ n.Prime) A B s =
      ∑ n ∈ Finset.Ioc A B, (n : ℂ) ^ (-s) := by
    unfold shellSum
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  unfold primeMiss compMiss intMiss
  rw [← hsum, ← hdens]; ring

/-- One unit step: `‖(m+1)^{-s} - ∫_m^{m+1} x^{-s} dx‖ ≤ ‖s‖ m^{-Re s - 1}` for `m ≥ 1`. -/
lemma unit_step_le {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 0 < s.re) :
    ‖((m + 1 : ℕ) : ℂ) ^ (-s) - ∫ x in (m : ℝ)..(m + 1 : ℕ), (x : ℂ) ^ (-s)‖ ≤
      ‖s‖ * (m : ℝ) ^ (-s.re - 1) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (fun h => by rw [h] at hs; simp at hs)
  set C : ℝ := ‖s‖ * (m : ℝ) ^ (-s.re - 1) with hC
  have hcast : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
  set f : ℝ → ℂ := fun x => (x : ℂ) ^ (-s) with hfdef
  -- derivative bound on [m, m+1]
  have hderiv : ∀ x ∈ Icc (m : ℝ) (m + 1), HasDerivWithinAt f ((-s) * (x : ℂ) ^ (-s - 1)) (Icc (m : ℝ) (m + 1)) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hm0 hx.1)
    exact (hasDerivAt_ofReal_cpow_const hx0 hs0).hasDerivWithinAt
  have hbound : ∀ x ∈ Icc (m : ℝ) (m + 1), ‖(-s) * (x : ℂ) ^ (-s - 1)‖ ≤ C := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hm0 hx.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre, hC]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact Real.rpow_le_rpow_of_nonpos hm0 hx.1 (by linarith)
  -- pointwise: ‖f(m+1) - f x‖ ≤ C for x ∈ [m, m+1]
  have hpt : ∀ x ∈ Ι (m : ℝ) (m + 1), ‖f (m + 1) - f x‖ ≤ C := by
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    have hxI : x ∈ Icc (m : ℝ) (m + 1) := ⟨hx.1.le, hx.2⟩
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := f) (a := x) (b := (m : ℝ) + 1)
      (fun y hy => (hderiv y ⟨le_trans hxI.1 hy.1, hy.2⟩).mono (Icc_subset_Icc hxI.1 le_rfl))
      (fun y hy => hbound y ⟨le_trans hxI.1 hy.1, hy.2.le⟩) ((m : ℝ) + 1) ⟨hx.2, le_rfl⟩
    calc ‖f (m + 1) - f x‖ ≤ C * ((m : ℝ) + 1 - x) := hmvt
      _ ≤ C * 1 := by
          refine mul_le_mul_of_nonneg_left (by linarith [hx.1]) (by positivity)
      _ = C := mul_one C
  have hint : IntervalIntegrable f volume (m : ℝ) (m + 1) := by
    refine ContinuousOn.intervalIntegrable ((continuousOn_ofReal_cpow s).mono ?_)
    rw [uIcc_of_le (by linarith)]
    intro x hx; exact lt_of_lt_of_le hm0 hx.1
  have key : ((m + 1 : ℕ) : ℂ) ^ (-s) - ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s) =
      ∫ x in (m : ℝ)..(m + 1), (f (m + 1) - f x) := by
    have hc : (∫ x in (m : ℝ)..(m + 1), (f ((m : ℝ) + 1) - f x)) =
        f ((m : ℝ) + 1) - ∫ x in (m : ℝ)..(m + 1), f x := by
      rw [intervalIntegral.integral_sub (f := fun _ => f ((m : ℝ) + 1)) (g := f)
        (continuous_const.intervalIntegrable _ _) hint]
      simp
    rw [hcast, hc]
    simp only [hfdef]
    push_cast; ring
  rw [key]
  calc ‖∫ x in (m : ℝ)..(m + 1), (f (m + 1) - f x)‖ ≤ C * |(m : ℝ) + 1 - m| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hpt
    _ = C := by rw [add_sub_cancel_left, abs_one, mul_one]

/-- **The integers are pinned (ℤ is a lattice):** `‖intMiss A B s‖ ≤ (B - A) ‖s‖ A^{-Re s - 1}`. -/
theorem norm_intMiss_le {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) {s : ℂ} (hs : 0 < s.re) :
    ‖intMiss A B s‖ ≤ ((B : ℝ) - A) * (‖s‖ * (A : ℝ) ^ (-s.re - 1)) := by
  induction B, hAB using Nat.le_induction with
  | base => simp [intMiss, intDensity]
  | succ m hAm ih =>
    have hA0 : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
    have hm1 : 1 ≤ m := le_trans hA hAm
    have hsplit : intMiss A (m + 1) s = intMiss A m s +
        (((m + 1 : ℕ) : ℂ) ^ (-s) - ∫ x in (m : ℝ)..(m + 1 : ℕ), (x : ℂ) ^ (-s)) := by
      unfold intMiss intDensity
      have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Ioi 0) := continuousOn_ofReal_cpow s
      have h1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume A m :=
        (hcont.mono (uIcc_subset_Ioi (c := 0) hA0 hAm)).intervalIntegrable
      have hm0' : ((0 : ℝ)) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have h2 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume m (m + 1 : ℕ) :=
        (hcont.mono (uIcc_subset_Ioi (c := 0) (A := m) (B := m + 1) hm0' (Nat.le_succ m))).intervalIntegrable
      rw [Finset.sum_Ioc_succ_top hAm, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      ring
    rw [hsplit]
    have hstep := unit_step_le hm1 hs
    have hmono : (m : ℝ) ^ (-s.re - 1) ≤ (A : ℝ) ^ (-s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos hA0 (by exact_mod_cast hAm) (by linarith)
    calc ‖intMiss A m s + (((m + 1 : ℕ) : ℂ) ^ (-s) - ∫ x in (m : ℝ)..(m + 1 : ℕ), (x : ℂ) ^ (-s))‖
        ≤ ‖intMiss A m s‖ + ‖s‖ * (m : ℝ) ^ (-s.re - 1) := (norm_add_le _ _).trans (by linarith)
      _ ≤ ((m : ℝ) - A) * (‖s‖ * (A : ℝ) ^ (-s.re - 1)) + ‖s‖ * (A : ℝ) ^ (-s.re - 1) := by
          gcongr
      _ = (((m + 1 : ℕ) : ℝ) - A) * (‖s‖ * (A : ℝ) ^ (-s.re - 1)) := by push_cast; ring

/-- **Lattice pinning of a prime shell:** in every shell `(A, B]` (`A ≥ 2`) the composites' miss cancels the primes'
miss to within `(B - A) ‖s‖ A^{-Re s - 1}`. -/
theorem lattice_pinning {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) {s : ℂ} (hs : 0 < s.re) :
    ‖primeMiss A B s + compMiss A B s‖ ≤ ((B : ℝ) - A) * (‖s‖ * (A : ℝ) ^ (-s.re - 1)) := by
  rw [shell_identity hA hAB s]
  exact norm_intMiss_le (by omega) hAB hs

end Generations
