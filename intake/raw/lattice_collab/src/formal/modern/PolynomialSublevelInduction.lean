import MultivariatePolynomialSublevel

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace DesertPolynomialSublevel

/-- A completely explicit recursive uniform bound; the input is ε/δ. -/
noncomputable def sublevelEnvelope (d : ℕ) : ℕ → ℝ → ℝ
  | 0, r => if 1 ≤ r then 1 else 0
  | n + 1, r => 2 * sublevelEnvelope d n (Real.sqrt r) +
      ((sublevelConstant d * Real.sqrt r) ^ ((d : ℝ)⁻¹)) * 2 ^ n

theorem sublevelEnvelope_nonneg (d n : ℕ) (r : ℝ) : 0 ≤ sublevelEnvelope d n r := by
  induction n generalizing r with
  | zero => simp only [sublevelEnvelope]; split <;> norm_num
  | succ n ih =>
    simp only [sublevelEnvelope]
    exact add_nonneg (mul_nonneg (by norm_num) (ih _))
      (mul_nonneg (Real.rpow_nonneg (mul_nonneg
        (le_of_lt (sublevelConstant_pos d)) (Real.sqrt_nonneg _)) _) (by positivity))

private theorem sqrt_ratio_identity (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ε / (δ * Real.sqrt (ε / δ)) = Real.sqrt (ε / δ) := by
  have hr : 0 < ε / δ := div_pos hε hδ
  have hs : 0 < Real.sqrt (ε / δ) := Real.sqrt_pos.2 hr
  apply (div_eq_iff (ne_of_gt (mul_pos hδ hs))).2
  have hsq := Real.sq_sqrt (le_of_lt hr)
  have hratio : ε / δ * δ = ε := div_mul_cancel₀ ε (ne_of_gt hδ)
  nlinarith

/-- Every finite dimension has an explicit uniform envelope, with the coefficient
lower bound carried through actual polynomial coefficient slices. -/
theorem cube_sublevel_envelope (n d : ℕ) (hd : 0 < d)
    (P : MvPolynomial (Fin n) ℝ) (hP : P.totalDegree ≤ d)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hc : ∃ m, δ ≤ |MvPolynomial.coeff m P|) :
    cubeMeasure n {y | |MvPolynomial.eval y P| ≤ ε} ≤
      ENNReal.ofReal (sublevelEnvelope d n (ε / δ)) := by
  induction n generalizing ε δ with
  | zero =>
    obtain ⟨m, hm⟩ := hc
    have hmzero : m = 0 := by ext i; exact Fin.elim0 i
    rw [hmzero] at hm
    by_cases hδε : δ ≤ ε
    · have hr : 1 ≤ ε / δ := (le_div_iff₀ hδ).2 (by simpa using hδε)
      simp only [sublevelEnvelope, if_pos hr, ENNReal.ofReal_one]
      exact (measure_mono (Set.subset_univ _)).trans (by simp)
    · have hr : ¬ 1 ≤ ε / δ := by
        intro hr
        exact hδε (by simpa using (le_div_iff₀ hδ).1 hr)
      have hempty : {y : Fin 0 → ℝ | |MvPolynomial.eval y P| ≤ ε} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        have hev : MvPolynomial.eval y P = MvPolynomial.coeff 0 P := by
          nth_rewrite 1 [MvPolynomial.eq_C_of_isEmpty P]
          simp
        change |MvPolynomial.eval y P| ≤ ε at hy
        rw [hev] at hy
        exact hδε (hm.trans hy)
      simp [hempty, sublevelEnvelope, hr]
  | succ n ih =>
    obtain ⟨k, m, hm⟩ := sliceCoefficient_has_large_coeff P δ hc
    let Q := (MvPolynomial.finSuccEquiv ℝ n P).coeff k
    let η := δ * Real.sqrt (ε / δ)
    have hη : 0 < η := mul_pos hδ (Real.sqrt_pos.2 (div_pos hε hδ))
    have hηratio : η / δ = Real.sqrt (ε / δ) := by dsimp [η]; field_simp
    have hεratio : ε / η = Real.sqrt (ε / δ) := sqrt_ratio_identity ε δ hε hδ
    have hind := ih Q (sliceCoefficient_degree P d k hP) η δ hη hδ ⟨m, hm⟩
    rw [hηratio] at hind
    calc
      cubeMeasure (n + 1) {y | |MvPolynomial.eval y P| ≤ ε} ≤
          2 * cubeMeasure n {y | |MvPolynomial.eval y Q| < η} +
          ENNReal.ofReal ((sublevelConstant d * ε / η) ^ ((d : ℝ)⁻¹)) * 2 ^ n :=
        cube_sublevel_split P d hd hP ε η (le_of_lt hε) hη k
      _ ≤ 2 * ENNReal.ofReal (sublevelEnvelope d n (Real.sqrt (ε / δ))) +
          ENNReal.ofReal ((sublevelConstant d * ε / η) ^ ((d : ℝ)⁻¹)) * 2 ^ n := by
        have hbad : cubeMeasure n {y | |MvPolynomial.eval y Q| < η} ≤
            ENNReal.ofReal (sublevelEnvelope d n (Real.sqrt (ε / δ))) := by
          apply le_trans (b := cubeMeasure n {y | |MvPolynomial.eval y Q| ≤ η})
          · exact measure_mono (fun y hy => show |MvPolynomial.eval y Q| ≤ η from le_of_lt hy)
          · exact hind
        exact add_le_add (mul_le_mul_right hbad 2) le_rfl
      _ = ENNReal.ofReal (sublevelEnvelope d (n + 1) (ε / δ)) := by
        have hp : 0 ≤ (sublevelConstant d * Real.sqrt (ε / δ)) ^ ((d : ℝ)⁻¹) :=
          Real.rpow_nonneg (mul_nonneg (le_of_lt (sublevelConstant_pos d)) (Real.sqrt_nonneg _)) _
        have hnon1 : 0 ≤ 2 * sublevelEnvelope d n (Real.sqrt (ε / δ)) :=
          mul_nonneg (by norm_num) (sublevelEnvelope_nonneg d n _)
        have hnon2 : 0 ≤ (sublevelConstant d * Real.sqrt (ε / δ)) ^ ((d : ℝ)⁻¹) * 2 ^ n :=
          mul_nonneg hp (by positivity)
        rw [sublevelEnvelope, ENNReal.ofReal_add hnon1 hnon2,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul hp]
        simp only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        rw [mul_div_assoc, hεratio]

/-- Degree/dimension-only constants for a convenient power bound. -/
noncomputable def dimensionConstant (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => 2 * dimensionConstant d n +
      (sublevelConstant d) ^ ((d : ℝ)⁻¹) * 2 ^ n

noncomputable def dimensionExponent (d n : ℕ) : ℝ := (d : ℝ)⁻¹ / 2 ^ n

theorem dimensionConstant_pos (d n : ℕ) : 0 < dimensionConstant d n := by
  induction n with
  | zero => simp [dimensionConstant]
  | succ n ih =>
    exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) ih)
      (mul_nonneg (Real.rpow_nonneg (le_of_lt (sublevelConstant_pos d)) _) (by positivity))

theorem dimensionExponent_pos (d n : ℕ) (hd : 0 < d) : 0 < dimensionExponent d n := by
  unfold dimensionExponent
  positivity

/-- The explicit envelope decays by a fixed positive power, uniformly over all
polynomials of the stated degree and coefficient scale. -/
theorem sublevelEnvelope_le_power (d n : ℕ) (hd : 0 < d)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    sublevelEnvelope d n r ≤ dimensionConstant d n * r ^ dimensionExponent d n := by
  induction n generalizing r with
  | zero =>
    by_cases h1 : 1 ≤ r
    · have heq : r = 1 := le_antisymm hr1 h1
      simp [heq, sublevelEnvelope, dimensionConstant]
    · simp only [sublevelEnvelope, if_neg h1, dimensionConstant, one_mul]
      exact Real.rpow_nonneg (le_of_lt hr) _
  | succ n ih =>
    have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
    have hs1 : Real.sqrt r ≤ 1 := (Real.sqrt_le_one).2 hr1
    have hpow : (Real.sqrt r) ^ dimensionExponent d n = r ^ dimensionExponent d (n + 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hr)]
      congr 1
      unfold dimensionExponent
      rw [pow_succ]
      field_simp
    have hexp : dimensionExponent d (n + 1) ≤ (1 / 2) * (d : ℝ)⁻¹ := by
      have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      unfold dimensionExponent
      rw [pow_succ]
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n * 2)).2
      have hdi : 0 ≤ (d : ℝ)⁻¹ := by positivity
      nlinarith
    have hfiber : (sublevelConstant d * Real.sqrt r) ^ ((d : ℝ)⁻¹) ≤
        (sublevelConstant d) ^ ((d : ℝ)⁻¹) * r ^ dimensionExponent d (n + 1) := by
      rw [Real.mul_rpow (le_of_lt (sublevelConstant_pos d)) (Real.sqrt_nonneg r),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hr)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hr hr1 hexp)
        (Real.rpow_nonneg (le_of_lt (sublevelConstant_pos d)) _)
    calc
      sublevelEnvelope d (n + 1) r = 2 * sublevelEnvelope d n (Real.sqrt r) +
          (sublevelConstant d * Real.sqrt r) ^ ((d : ℝ)⁻¹) * 2 ^ n := rfl
      _ ≤ 2 * (dimensionConstant d n * (Real.sqrt r) ^ dimensionExponent d n) +
          ((sublevelConstant d) ^ ((d : ℝ)⁻¹) * r ^ dimensionExponent d (n + 1)) * 2 ^ n := by
        exact add_le_add (mul_le_mul_of_nonneg_left (ih _ hs hs1) (by norm_num))
          (mul_le_mul_of_nonneg_right hfiber (by positivity))
      _ = dimensionConstant d (n + 1) * r ^ dimensionExponent d (n + 1) := by
        rw [hpow, dimensionConstant]
        ring

/-- Uniform finite-dimensional polynomial sublevel bound with exponent 1/(2^n d).
The exponent is intentionally nonoptimal, and is positive for every fixed n,d. -/
theorem cube_sublevel_power (n d : ℕ) (hd : 0 < d)
    (P : MvPolynomial (Fin n) ℝ) (hP : P.totalDegree ≤ d)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hεδ : ε ≤ δ)
    (hc : ∃ m, δ ≤ |MvPolynomial.coeff m P|) :
    (cubeMeasure n).real {y | |MvPolynomial.eval y P| ≤ ε} ≤
      dimensionConstant d n * (ε / δ) ^ dimensionExponent d n := by
  have hr : 0 < ε / δ := div_pos hε hδ
  have hr1 : ε / δ ≤ 1 := (div_le_one hδ).2 hεδ
  have henv := cube_sublevel_envelope n d hd P hP ε δ hε hδ hc
  have hpower := sublevelEnvelope_le_power d n hd (ε / δ) hr hr1
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (le_of_lt (dimensionConstant_pos d n)) (Real.rpow_nonneg (le_of_lt hr) _))
    (henv.trans (ENNReal.ofReal_le_ofReal hpower))

theorem dimensionConstant_ge_mass (d n : ℕ) : (2 : ℝ) ^ n ≤ dimensionConstant d n := by
  induction n with
  | zero => simp [dimensionConstant]
  | succ n ih =>
    have hp : 0 ≤ (sublevelConstant d) ^ ((d : ℝ)⁻¹) * 2 ^ n :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt (sublevelConstant_pos d)) _) (by positivity)
    simp only [dimensionConstant, pow_succ]
    nlinarith

/-- The same fixed-power estimate, including thresholds larger than the coefficient scale. -/
theorem cube_sublevel_power_all (n d : ℕ) (hd : 0 < d)
    (P : MvPolynomial (Fin n) ℝ) (hP : P.totalDegree ≤ d)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hc : ∃ m, δ ≤ |MvPolynomial.coeff m P|) :
    (cubeMeasure n).real {y | |MvPolynomial.eval y P| ≤ ε} ≤
      dimensionConstant d n * (ε / δ) ^ dimensionExponent d n := by
  by_cases hεδ : ε ≤ δ
  · exact cube_sublevel_power n d hd P hP ε δ hε hδ hεδ hc
  · have hr : 1 ≤ ε / δ := (le_div_iff₀ hδ).2 (by linarith)
    have hpow : 1 ≤ (ε / δ) ^ dimensionExponent d n :=
      Real.one_le_rpow hr (le_of_lt (dimensionExponent_pos d n hd))
    calc
      (cubeMeasure n).real {y | |MvPolynomial.eval y P| ≤ ε} ≤ (cubeMeasure n).real univ :=
        measureReal_mono (Set.subset_univ _)
      _ = (2 : ℝ) ^ n := by simp [Measure.real, ENNReal.toReal_pow]
      _ ≤ dimensionConstant d n := dimensionConstant_ge_mass d n
      _ ≤ dimensionConstant d n * (ε / δ) ^ dimensionExponent d n := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow
          (le_of_lt (dimensionConstant_pos d n))

/-- The product box measure is exactly ordinary Lebesgue measure restricted to the box. -/
theorem cubeMeasure_eq_restrict (n : ℕ) :
    cubeMeasure n = (volume : Measure (Fin n → ℝ)).restrict
      (Set.univ.pi (fun _ => Icc (-1) 1)) := by
  simpa only [cubeMeasure, intervalMeasure] using
    (Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure ℝ))
      (fun _ => Icc (-1) 1)).symm

theorem cube_sublevel_measure_eq_volume (n : ℕ) (P : MvPolynomial (Fin n) ℝ) (ε : ℝ) :
    cubeMeasure n {y | |MvPolynomial.eval y P| ≤ ε} =
      volume {y : Fin n → ℝ | (∀ i, y i ∈ Icc (-1) 1) ∧ |MvPolynomial.eval y P| ≤ ε} := by
  rw [cubeMeasure_eq_restrict, Measure.restrict_apply
    (isClosed_le (MvPolynomial.continuous_eval P).abs continuous_const).measurableSet]
  congr 1
  ext y
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  exact and_comm

/-- Actual Lebesgue-box sublevel estimate, uniform in all polynomial coefficients. -/
theorem multivariate_sublevel_measure_le (n d : ℕ) (hd : 0 < d)
    (P : MvPolynomial (Fin n) ℝ) (hP : P.totalDegree ≤ d)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hc : ∃ m, δ ≤ |MvPolynomial.coeff m P|) :
    volume.real {y : Fin n → ℝ | (∀ i, y i ∈ Icc (-1) 1) ∧ |MvPolynomial.eval y P| ≤ ε} ≤
      dimensionConstant d n * (ε / δ) ^ dimensionExponent d n := by
  have h := cube_sublevel_power_all n d hd P hP ε δ hε hδ hc
  simpa only [Measure.real, cube_sublevel_measure_eq_volume] using h

/-- The concrete degree/dimension needed by the rational stereographic chart. -/
theorem seven_variable_degree_thirty_sublevel
    (P : MvPolynomial (Fin 7) ℝ) (hP : P.totalDegree ≤ 30)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hc : ∃ m, δ ≤ |MvPolynomial.coeff m P|) :
    volume.real {y : Fin 7 → ℝ | (∀ i, y i ∈ Icc (-1) 1) ∧ |MvPolynomial.eval y P| ≤ ε} ≤
      dimensionConstant 30 7 * (ε / δ) ^ (1 / 3840 : ℝ) := by
  have h := multivariate_sublevel_measure_le 7 30 (by norm_num) P hP ε δ hε hδ hc
  norm_num [dimensionExponent] at h ⊢
  exact h

#print axioms seven_variable_degree_thirty_sublevel
#print axioms multivariate_sublevel_measure_le
#print axioms cube_sublevel_power
#print axioms cube_sublevel_envelope

end DesertPolynomialSublevel
