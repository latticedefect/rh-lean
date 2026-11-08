import ProjectionUniqueness
import DyadicCorrection
import AsymmetricCut
import ActualGate

open Finset ArithmeticFunction
namespace DesertRoot

/-- The finite logarithmic projection equation of the actual symmetrized
rectangular coefficient table. This is not an analytic quotient. -/
def RectangularLogProjection (D : Finset ℕ) (d A B K : ℕ)
    (b : ArithmeticFunction ℝ) : Prop :=
  ∀ n, 0 < n → n ≤ K →
    (∑ ab ∈ n.divisorsAntidiagonal,
      symmetricRectangularCoefficient D d A B ab.1 * b ab.2) =
        symmetricRectangularCoefficient D d A B n * Real.log n

theorem rectangular_two_prefix {D : Finset ℕ} {d B K n : ℕ}
    (hd : 0 < d) (hD : 2 ∈ D) (hB : K ^ d ≤ B) (hn : 0 < n) (hnK : n ≤ K) :
    symmetricRectangularCoefficient D d 2 B n =
      dyadicCoefficientAF (Generations.rootOf d).re n := by
  rw [symmetricRectangularCoefficient_two hd hn hD
      ((Nat.pow_le_pow_left hnK d).trans hB), dyadicCoefficientAF_apply _ hn.ne']

theorem rectangularLogProjection_two_iff {D : Finset ℕ} {d B K : ℕ}
    (hd : 0 < d) (hD : 2 ∈ D) (hB : K ^ d ≤ B) (b : ArithmeticFunction ℝ) :
    RectangularLogProjection D d 2 B K b ↔
      ∀ n, n ≤ K →
        (dyadicCoefficientAF (Generations.rootOf d).re * b) n =
          logWeight (dyadicCoefficientAF (Generations.rootOf d).re) n := by
  have heq (n : ℕ) (hn : 0 < n) (hnK : n ≤ K) :
      (∑ ab ∈ n.divisorsAntidiagonal,
        symmetricRectangularCoefficient D d 2 B ab.1 * b ab.2) =
          (dyadicCoefficientAF (Generations.rootOf d).re * b) n := by
    rw [ArithmeticFunction.mul_apply]
    apply Finset.sum_congr rfl
    intro ab hab
    have hp := Nat.mem_divisorsAntidiagonal.mp hab
    have ha : 0 < ab.1 := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hab)
    have han : ab.1 ≤ n := Nat.le_of_dvd hn ⟨ab.2, hp.1.symm⟩
    rw [rectangular_two_prefix hd hD hB ha (han.trans hnK)]
  constructor
  · intro h n hnK
    by_cases hn : n = 0
    · subst n
      simp
    have hs := h n (Nat.pos_of_ne_zero hn) hnK
    rw [heq n (Nat.pos_of_ne_zero hn) hnK,
      rectangular_two_prefix hd hD hB (Nat.pos_of_ne_zero hn) hnK] at hs
    exact hs
  · intro h n hn hnK
    rw [heq n hn hnK, rectangular_two_prefix hd hD hB hn hnK]
    exact h n hnK

/-- The actual finite projection exists without an unproved analytic input. -/
theorem rectangularLogProjection_two_exists {D : Finset ℕ} {d B K : ℕ}
    (hd : 0 < d) (hD : 2 ∈ D) (hB : K ^ d ≤ B) :
    RectangularLogProjection D d 2 B K
      (ArithmeticFunction.vonMangoldt + dyadicErrorAF (Generations.rootOf d).re) := by
  apply (rectangularLogProjection_two_iff hd hD hB _).mpr
  intro n _
  rw [dyadicCoefficientAF_logarithmic_equation]

/-- Every solution of the actual finite projection has these same
coefficients through K; higher unsupported frequencies are unused. -/
theorem rectangularLogProjection_two_unique {D : Finset ℕ} {d B K : ℕ}
    (hd : 0 < d) (hD : 2 ∈ D) (hB : K ^ d ≤ B) (b : ArithmeticFunction ℝ)
    (hb : RectangularLogProjection D d 2 B K b) :
    ∀ n, n ≤ K → b n =
      (ArithmeticFunction.vonMangoldt + dyadicErrorAF (Generations.rootOf d).re) n := by
  apply convolution_prefix_unique (dyadicCoefficientAF_one _)
  intro n hn
  rw [(rectangularLogProjection_two_iff hd hD hB b).mp hb n hn,
    dyadicCoefficientAF_logarithmic_equation]

/-- Literal original-height weight, with the same real cutoff and taper
as the pre-existing originalMangoldtGate. -/
noncomputable def taperedClock (X t : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - Real.log n / Real.log X) *
    Real.cos (t * Real.log n)

noncomputable def arithmeticReadout (b : ArithmeticFunction ℝ) (X t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, b n * taperedClock X t n

theorem arithmeticReadout_original (X t : ℝ) :
    arithmeticReadout ArithmeticFunction.vonMangoldt X t =
      DesertOctavian.originalMangoldtGate X t := by
  unfold arithmeticReadout DesertOctavian.originalMangoldtGate
  apply Finset.sum_congr rfl
  intro n _
  unfold taperedClock DesertTransfer.gateWeight
  norm_num
  ring

/-- Exact complete correction, with every prime power and all integer
frequencies retained before the proved support reduction. -/
theorem arithmeticReadout_dyadic_difference (c X t : ℝ) :
    arithmeticReadout (ArithmeticFunction.vonMangoldt + dyadicErrorAF c) X t -
      DesertOctavian.originalMangoldtGate X t =
        dyadicCorrection c X t (Nat.log 2 ⌊X⌋₊) := by
  classical
  rw [← arithmeticReadout_original]
  have hsub : Finset.Icc 2 ⌊X⌋₊ ⊆ Finset.Icc 1 ⌊X⌋₊ := by
    intro n hn
    have h := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
  have hext : (∑ n ∈ Finset.Icc 2 ⌊X⌋₊, dyadicError c n * taperedClock X t n) =
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, dyadicError c n * taperedClock X t n := by
    apply Finset.sum_subset hsub
    intro n hn hnot
    have hn1 : n = 1 := by
      have h := Finset.mem_Icc.mp hn
      have h' : ¬(2 ≤ n ∧ n ≤ ⌊X⌋₊) := by simpa only [Finset.mem_Icc] using hnot
      omega
    simp [hn1]
  calc
    _ = ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, dyadicError c n * taperedClock X t n := by
      unfold arithmeticReadout
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      change (ArithmeticFunction.vonMangoldt n + dyadicError c n) * _ - _ = _
      ring
    _ = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, dyadicError c n * taperedClock X t n := hext
    _ = _ := by
      rw [dyadicError_sum]
      unfold dyadicCorrection
      apply Finset.sum_congr rfl
      intro j _
      simp only [taperedClock, Nat.cast_pow, Nat.cast_ofNat]
      ring

/-- A uniform bound on the full finite projection error of the actual
rectangular cut. The original gate itself is not estimated by this theorem. -/
theorem rectangular_projection_error_bound {D : Finset ℕ} {d B : ℕ}
    (hd : 0 < d) (hD : 2 ∈ D) {X : ℝ} (hX : 2 ≤ X)
    (hB : ⌊X⌋₊ ^ d ≤ B) (b : ArithmeticFunction ℝ)
    (hb : RectangularLogProjection D d 2 B ⌊X⌋₊ b) (t : ℝ) :
    |arithmeticReadout b X t - DesertOctavian.originalMangoldtGate X t| ≤
      Real.log 2 / (Real.sqrt 2 - 1) := by
  have he : arithmeticReadout b X t =
      arithmeticReadout (ArithmeticFunction.vonMangoldt + dyadicErrorAF (Generations.rootOf d).re) X t := by
    unfold arithmeticReadout
    apply Finset.sum_congr rfl
    intro n hn
    rw [rectangularLogProjection_two_unique hd hD hB b hb n (Finset.mem_Icc.mp hn).2]
  rw [he, arithmeticReadout_dyadic_difference]
  have hK : ⌊X⌋₊ ≠ 0 := by
    have h := (Nat.one_le_floor_iff X).mpr (show 1 ≤ X by linarith)
    omega
  have hpow : (2 : ℝ) ^ Nat.log 2 ⌊X⌋₊ ≤ X := by
    have hnat := Nat.pow_log_le_self 2 hK
    have hr : (2 : ℝ) ^ Nat.log 2 ⌊X⌋₊ ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hnat
    exact hr.trans (Nat.floor_le (by linarith))
  exact root_dyadicCorrection_bound d hX _ hpow t

end DesertRoot
