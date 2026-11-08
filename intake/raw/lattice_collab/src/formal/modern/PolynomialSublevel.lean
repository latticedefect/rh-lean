import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators
open MeasureTheory Set Polynomial

namespace DesertPolynomialSublevel

/-- A degree-only coefficient bound for the fixed integer interpolation grid. -/
noncomputable def interpolationConstant (d : ℕ) : ℝ :=
  1 + ∑ i ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
    |(Lagrange.basis (Finset.range (d + 1)) (fun j : ℕ => (j : ℝ)) i).coeff k|

theorem interpolationConstant_pos (d : ℕ) : 0 < interpolationConstant d := by
  unfold interpolationConstant
  positivity

theorem coeff_le_of_integer_eval_le (d : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ d)
    (M : ℝ) (hM : 0 ≤ M) (hval : ∀ i ∈ Finset.range (d + 1), |P.eval (i : ℝ)| ≤ M)
    (k : ℕ) : |P.coeff k| ≤ interpolationConstant d * M := by
  classical
  by_cases hk : k ≤ d
  · have hdeg : P.degree < ((Finset.range (d + 1)).card : WithBot ℕ) := by
      rw [Finset.card_range]
      exact lt_of_le_of_lt (degree_le_natDegree) (by exact_mod_cast Nat.lt_succ_of_le hP)
    have hinj : Set.InjOn (fun j : ℕ => (j : ℝ)) (Finset.range (d + 1)) := by
      intro i hi j hj hij
      exact Nat.cast_injective (by simpa only using hij)
    have heq := Lagrange.eq_interpolate hinj hdeg
    rw [heq, Lagrange.interpolate_apply, Polynomial.finset_sum_coeff]
    simp_rw [Polynomial.coeff_C_mul]
    calc
      |∑ i ∈ Finset.range (d + 1), P.eval (i : ℝ) *
          (Lagrange.basis (Finset.range (d + 1)) (fun j : ℕ => (j : ℝ)) i).coeff k| ≤
          ∑ i ∈ Finset.range (d + 1), |P.eval (i : ℝ)| *
          |(Lagrange.basis (Finset.range (d + 1)) (fun j : ℕ => (j : ℝ)) i).coeff k| := by
            simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
              (fun i : ℕ => P.eval (i : ℝ) *
                (Lagrange.basis (Finset.range (d + 1)) (fun j : ℕ => (j : ℝ)) i).coeff k)
              (Finset.range (d + 1))
      _ ≤ ∑ i ∈ Finset.range (d + 1), M *
          (∑ l ∈ Finset.range (d + 1),
            |(Lagrange.basis (Finset.range (d + 1)) (fun j : ℕ => (j : ℝ)) i).coeff l|) := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul (hval i hi)
        · exact Finset.single_le_sum (f := fun l =>
            |(Lagrange.basis (Finset.range (d + 1)) (fun j : ℕ => (j : ℝ)) i).coeff l|)
            (fun l hl => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
        · exact abs_nonneg _
        · exact hM
      _ ≤ interpolationConstant d * M := by
        rw [← Finset.mul_sum]
        unfold interpolationConstant
        rw [mul_comm M]
        exact mul_le_mul_of_nonneg_right (by linarith) hM

  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP (by omega)), abs_zero]
    exact mul_nonneg (le_of_lt (interpolationConstant_pos d)) hM

/-- Positive length forces arbitrarily many quantitatively separated points. -/
theorem exists_separated_finset (E : Set ℝ) (hE : E ⊆ Icc (-1) 1)
    (h : ℝ) (hh : 0 < h) (d : ℕ)
    (hvol : 2 * h * d < volume.real E) :
    ∃ s : Finset ℝ, (∀ x ∈ s, x ∈ E) ∧ s.card = d + 1 ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → h ≤ |x - y| := by
  classical
  induction d with
  | zero =>
    have hne : E.Nonempty := by
      by_contra hempty
      have : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
      simp [this] at hvol
    obtain ⟨x, hx⟩ := hne
    refine ⟨{x}, ?_, by simp, ?_⟩
    · simpa using hx
    · simp
  | succ d ih =>
    have hold : 2 * h * d < volume.real E := by
      push_cast at hvol
      nlinarith
    obtain ⟨s, hsE, hscard, hssep⟩ := ih hold
    let U : Set ℝ := ⋃ y ∈ s, Ioo (y - h) (y + h)
    have hUfin : volume U ≠ ⊤ := by
      apply measure_ne_top_of_subset (s := Ioo (-1 - h) (1 + h))
      · intro x hx
        simp only [U, mem_iUnion] at hx
        obtain ⟨y, hy, hxy⟩ := hx
        have hyE := hE (hsE y hy)
        exact ⟨by linarith [hxy.1, hyE.1], by linarith [hxy.2, hyE.2]⟩
      · rw [Real.volume_Ioo]
        exact ENNReal.ofReal_ne_top
    have hUvol : volume.real U ≤ 2 * h * (d + 1) := by
      calc
        volume.real U ≤ ∑ y ∈ s, volume.real (Ioo (y - h) (y + h)) :=
          measureReal_biUnion_finset_le s _
        _ = ∑ y ∈ s, (2 * h) := by
          apply Finset.sum_congr rfl
          intro y hy
          rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
          ring
        _ = 2 * h * (d + 1) := by simp [hscard]; ring
    have hnot : ¬ E ⊆ U := by
      intro hsub
      have hm := (measureReal_mono hsub hUfin).trans hUvol
      push_cast at hvol
      linarith
    obtain ⟨x, hxE, hxU⟩ := Set.not_subset.mp hnot
    have hxs : ∀ y ∈ s, h ≤ |x - y| := by
      intro y hy
      apply le_of_not_gt
      intro habs
      apply hxU
      have habs' := abs_lt.mp habs
      simp only [U, mem_iUnion]
      exact ⟨y, hy, by constructor <;> linarith⟩
    have hxnot : x ∉ s := by
      intro hxin
      have := hxs x hxin
      simp only [sub_self, abs_zero] at this
      linarith
    refine ⟨insert x s, ?_, by simp [hxnot, hscard], ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hxE
      · exact hsE y hy
    · intro y hy z hz hyz
      rcases Finset.mem_insert.mp hy with rfl | hys
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact False.elim (hyz rfl)
        · exact hxs z hz
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · simpa only [abs_sub_comm] using hxs y hys
        · exact hssep y hys z hz hyz

/-- Lagrange interpolation propagates small values at separated points. -/
theorem eval_le_of_separated (d : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ d)
    (s : Finset ℝ) (hcard : s.card = d + 1)
    (hs : ∀ x ∈ s, x ∈ Icc (-1) 1) (h ε : ℝ) (hh : 0 < h) (hε : 0 ≤ ε)
    (hsep : ∀ x ∈ s, ∀ z ∈ s, x ≠ z → h ≤ |x - z|)
    (hval : ∀ x ∈ s, |P.eval x| ≤ ε) (y : ℝ) (hy : y ∈ Icc 0 (d : ℝ)) :
    |P.eval y| ≤ (d + 1) * ε * (((d + 1) / h) ^ d) := by
  classical
  have hdeg : P.degree < (s.card : WithBot ℕ) := by
    rw [hcard]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hP)
  have hb : ∀ i ∈ s, |(Lagrange.basis s id i).eval y| ≤ ((d + 1) / h) ^ d := by
    intro i hi
    rw [Lagrange.basis, Polynomial.eval_prod, Finset.abs_prod]
    have he : (s.erase i).card = d := by rw [Finset.card_erase_of_mem hi, hcard]; omega
    calc
      (∏ j ∈ s.erase i, |(Lagrange.basisDivisor (id i) (id j)).eval y|) ≤
          ∏ j ∈ s.erase i, ((d + 1) / h) := by
        apply Finset.prod_le_prod (fun j hj => abs_nonneg _)
        intro j hj
        obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
        have hdist := hsep i hi j hjs (Ne.symm hji)
        have hjs' := hs j hjs
        have hnum : |y - j| ≤ d + 1 := by
          rw [abs_le]
          constructor <;> linarith [hy.1, hy.2, hjs'.1, hjs'.2]
        simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_X, id_eq, abs_mul, abs_inv]
        rw [mul_comm, ← div_eq_mul_inv]
        exact div_le_div₀ (by positivity) hnum hh hdist
      _ = ((d + 1) / h) ^ d := by rw [Finset.prod_const, he]
  have heq := Lagrange.eq_interpolate (v := id) (s := s) Function.injective_id.injOn hdeg
  rw [heq, Lagrange.interpolate_apply, Polynomial.eval_finset_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, id_eq]
  calc
    |∑ i ∈ s, P.eval i * (Lagrange.basis s id i).eval y| ≤
        ∑ i ∈ s, |P.eval i| * |(Lagrange.basis s id i).eval y| := by
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
        (fun i : ℝ => P.eval i * (Lagrange.basis s id i).eval y) s
    _ ≤ ∑ i ∈ s, ε * (((d + 1) / h) ^ d) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul (hval i hi) (hb i hi) (abs_nonneg _) hε
    _ = (d + 1) * ε * (((d + 1) / h) ^ d) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      push_cast
      ring

/-- The actual polynomial sublevel set in the fixed interval. -/
def sublevelSet (P : ℝ[X]) (ε : ℝ) : Set ℝ :=
  {x | x ∈ Icc (-1) 1 ∧ |P.eval x| ≤ ε}

/-- An explicit finite constant depending only on the degree bound. -/
noncomputable def sublevelConstant (d : ℕ) : ℝ :=
  interpolationConstant d * (d + 1) * (4 * (d + 1) ^ 2) ^ d

theorem sublevelConstant_pos (d : ℕ) : 0 < sublevelConstant d := by
  unfold sublevelConstant
  exact mul_pos (mul_pos (interpolationConstant_pos d) (by positivity)) (by positivity)

/-- Uniform one-variable sublevel inequality, in a form with no fractional powers. -/
theorem coeff_mul_sublevel_measure_pow_le (d : ℕ) (hd : 0 < d)
    (P : ℝ[X]) (hP : P.natDegree ≤ d) (ε : ℝ) (hε : 0 ≤ ε) (k : ℕ) :
    |P.coeff k| * (volume.real (sublevelSet P ε)) ^ d ≤ sublevelConstant d * ε := by
  classical
  let m := volume.real (sublevelSet P ε)
  have hm : 0 ≤ m := measureReal_nonneg
  by_cases hm0 : m = 0
  · change |P.coeff k| * m ^ d ≤ _
    rw [hm0, zero_pow (Nat.ne_of_gt hd), mul_zero]
    exact mul_nonneg (le_of_lt (sublevelConstant_pos d)) hε
  have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
  let h := m / (4 * (d + 1))
  have hh : 0 < h := div_pos hmpos (by positivity)
  have hhm : h * (4 * (d + 1)) = m := by
    dsimp [h]
    field_simp
  have hvol : 2 * h * d < m := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  obtain ⟨s, hs, hc, hsep⟩ := exists_separated_finset (sublevelSet P ε)
    (fun x hx => hx.1) h hh d hvol
  have hval : ∀ i ∈ Finset.range (d + 1),
      |P.eval (i : ℝ)| ≤ (d + 1) * ε * (((d + 1) / h) ^ d) := by
    intro i hi
    apply eval_le_of_separated d P hP s hc (fun x hx => (hs x hx).1) h ε hh hε hsep
      (fun x hx => (hs x hx).2)
    exact ⟨Nat.cast_nonneg i, by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)⟩
  have hcoeff := coeff_le_of_integer_eval_le d P hP
    ((d + 1) * ε * (((d + 1) / h) ^ d)) (by positivity) hval k
  have hratio : ((d + 1) / h) * m = 4 * (d + 1) ^ 2 := by
    rw [← hhm]
    field_simp
  change |P.coeff k| * m ^ d ≤ _
  calc
    |P.coeff k| * m ^ d ≤
        (interpolationConstant d * ((d + 1) * ε * (((d + 1) / h) ^ d))) * m ^ d :=
      mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hm d)
    _ = interpolationConstant d * (d + 1) * ε * ((((d + 1) / h) * m) ^ d) := by
      rw [mul_pow]
      ring
    _ = sublevelConstant d * ε := by rw [hratio]; unfold sublevelConstant; ring

/-- A coefficient lower bound yields a uniform sublevel-volume power bound. -/
theorem sublevel_measure_le (d : ℕ) (hd : 0 < d) (P : ℝ[X])
    (hP : P.natDegree ≤ d) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hc : ∃ k, δ ≤ |P.coeff k|) :
    volume.real (sublevelSet P ε) ≤ (sublevelConstant d * ε / δ) ^ ((d : ℝ)⁻¹) := by
  obtain ⟨k, hk⟩ := hc
  have hm : 0 ≤ volume.real (sublevelSet P ε) := measureReal_nonneg
  apply (Real.le_rpow_inv_iff_of_pos hm
    (div_nonneg (mul_nonneg (le_of_lt (sublevelConstant_pos d)) hε) (le_of_lt hδ)) (by exact_mod_cast hd)).2
  rw [Real.rpow_natCast]
  apply (le_div_iff₀ hδ).2
  calc
    volume.real (sublevelSet P ε) ^ d * δ = δ * volume.real (sublevelSet P ε) ^ d := mul_comm _ _
    _ ≤ |P.coeff k| * volume.real (sublevelSet P ε) ^ d :=
      mul_le_mul_of_nonneg_right hk (pow_nonneg hm d)
    _ ≤ sublevelConstant d * ε := coeff_mul_sublevel_measure_pow_le d hd P hP ε hε k

#print axioms sublevel_measure_le
#print axioms coeff_mul_sublevel_measure_pow_le

end DesertPolynomialSublevel
