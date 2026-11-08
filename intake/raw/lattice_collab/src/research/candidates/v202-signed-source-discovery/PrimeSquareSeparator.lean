import PrimeSquareWitness

/-! A nonnegative product of eleven squared affine coordinate polynomials.
It annihilates every actual norm-four single output at witnessY, but is
positive on one actual ordered norm-two pair output. -/
noncomputable section
namespace DesertOctavian.V202
open scoped BigOperators
open MvPolynomial
attribute [local irreducible] shell

theorem integerFrame_first_physical (c : VecZ) :
    4 * physicalVec (latticeVec c) 5 = (integerFrame c 0 : ℝ) := by
  have h := integerFrame_reconstruction c 5
  simp only [Fin.sum_univ_eight, frameAxis12, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero] at h
  have hr : 4 * (latticeVec c 5 : ℝ) = (integerFrame c 0 : ℝ) * 12 := by
    exact_mod_cast h
  simp only [physicalVec, Pi.smul_apply, smul_eq_mul, castZ]
  linarith

theorem norm_four_frame_first_bounds (c : VecZ) (hc : latticeN c = 4) :
    -5 ≤ integerFrame c 0 ∧ integerFrame c 0 ≤ 5 := by
  have h : integerFrame c 0 ^ 2 ≤ 32 := by
    calc
      _ ≤ ∑ i : Fin 8, integerFrame c i ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (integerFrame c i)) (Finset.mem_univ 0)
      _ = 32 := by rw [integerFrame_sum_sq, hc]; norm_num
  constructor <;> nlinarith

/-- Every complete-shell output has a bounded integral selector value. -/
theorem norm_four_selector_integer (c : ShellIndex 4) :
    ∃ k : ℤ, k ∈ Finset.Icc (-5) 5 ∧
      frameSelector (unweigh (V158.shellMap 4 (by omega) c witnessY)) = (k : ℝ) := by
  obtain ⟨d, hd⟩ := ((mem_shell 4 c.val).mp c.property).1
  have hm : latticeVec d ∈ shell 4 := by rw [hd]; exact c.property
  have hn : latticeN d = 4 := (latticeVec_mem_shell_iff d 4).mp hm
  refine ⟨integerFrame d 0, Finset.mem_Icc.mpr (norm_four_frame_first_bounds d hn), ?_⟩
  rw [V158.shellMap_physical, witnessY_unweigh,
    frameSelector_norm_four _ (physicalVec_norm_shell c.property), ← hd,
    integerFrame_first_physical]

def separator (v : VecR) : ℝ :=
  ∏ k ∈ Finset.Icc (-5 : ℤ) 5, (frameSelector v - (k : ℝ)) ^ 2

def selectorPolynomial : MvPolynomial (Fin 8) ℝ :=
  C (-40/7) * X 5 + C (48/7) * X 6

def separatorPolynomial : MvPolynomial (Fin 8) ℝ :=
  ∏ k ∈ Finset.Icc (-5 : ℤ) 5, (selectorPolynomial - C (k : ℝ)) ^ 2

theorem selectorPolynomial_eval (v : VecR) :
    eval v selectorPolynomial = frameSelector v := by
  simp [selectorPolynomial, frameSelector]

theorem separatorPolynomial_eval (v : VecR) :
    eval v separatorPolynomial = separator v := by
  simp [separatorPolynomial, separator, selectorPolynomial_eval]

theorem selectorPolynomial_totalDegree : selectorPolynomial.totalDegree ≤ 1 := by
  unfold selectorPolynomial
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)

theorem separatorPolynomial_totalDegree : separatorPolynomial.totalDegree ≤ 22 := by
  unfold separatorPolynomial
  apply (totalDegree_finset_prod _ _).trans
  calc
    _ ≤ ∑ _k ∈ Finset.Icc (-5 : ℤ) 5, 2 := by
      apply Finset.sum_le_sum
      intro k hk
      apply (totalDegree_pow _ _).trans
      have hd : (selectorPolynomial - C (k : ℝ)).totalDegree ≤ 1 := by
        exact (totalDegree_sub _ _).trans
          (max_le selectorPolynomial_totalDegree (by rw [totalDegree_C]; omega))
      omega
    _ = 22 := by norm_num; rfl

theorem separator_nonneg (v : VecR) : 0 ≤ separator v :=
  Finset.prod_nonneg (fun _ _ => sq_nonneg _)

theorem separator_continuous : Continuous separator := by
  have h := MvPolynomial.continuous_eval separatorPolynomial
  simpa only [separatorPolynomial_eval] using h

def sphereSeparator (y : ClockSphere) : ℝ := separator (unweigh y)

theorem sphereSeparator_continuous : Continuous sphereSeparator := by
  change Continuous (fun y : ClockSphere => separator (unweigh (y : ClockEuclidean)))
  apply separator_continuous.comp
  apply continuous_pi
  intro i
  change Continuous (fun y : ClockSphere => (y : ClockEuclidean) i / Real.sqrt (clockWeight i))
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 8) i).continuous.comp
    continuous_subtype_val).div_const _

theorem separator_single_zero (c : ShellIndex 4) :
    sphereSeparator (V158.shellMap 4 (by omega) c witnessY) = 0 := by
  obtain ⟨k, hk, he⟩ := norm_four_selector_integer c
  unfold sphereSeparator separator
  apply Finset.prod_eq_zero hk
  simp only [he, sub_self, zero_pow (by decide : 2 ≠ 0)]

theorem separator_pair_pos :
    0 < sphereSeparator (V158.returnMap 2 (by omega) witnessA witnessB witnessY) := by
  unfold sphereSeparator separator
  apply Finset.prod_pos
  intro k _
  rw [witness_pair_selector]
  apply sq_pos_of_ne_zero
  intro h
  have hr : (49 : ℝ) * (k : ℝ) = 4 := by linarith
  have hi : (49 : ℤ) * k = 4 := by exact_mod_cast hr
  omega

end DesertOctavian.V202
