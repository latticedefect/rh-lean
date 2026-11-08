import DefectEnergy

namespace DesertOctavian.V133

theorem weightedBasisSum_normSq_eq_zero_iff (F : VecR →ₗ[ℝ] VecR) :
    weightedBasisSum (fun v => normSq (F v)) = 0 ↔ ∀ v, F v = 0 := by
  constructor
  · intro h
    have hw (i : Fin 8) : (0 : ℝ) < inverseWeightSix i := by
      fin_cases i <;> norm_num [inverseWeightSix]
    have hn (i : Fin 8) : 0 ≤ inverseWeightSix i * normSq (F (coordinateBasis i)) :=
      mul_nonneg (hw i).le (normSq_nonneg _)
    rw [weightedBasisSum_eq_sum] at h
    have he (i : Fin 8) : inverseWeightSix i * normSq (F (coordinateBasis i)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp h i (Finset.mem_univ i)
    have hb (i : Fin 8) : F (coordinateBasis i) = 0 := by
      apply (normSq_eq_zero_iff _).mp
      exact (mul_eq_zero.mp (he i)).resolve_left (ne_of_gt (hw i))
    intro v
    rw [← coordinate_expansion v]
    simp only [map_sum, map_smul, hb, smul_zero, Finset.sum_const_zero]
  · intro h
    simp only [h, normSq, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero, weightedBasisSum]

theorem defectEnergy_eq_zero_iff (a b c : VecR) :
    defectEnergy a b c = 0 ↔ ∀ v, continuationDefect a b c v = 0 :=
  weightedBasisSum_normSq_eq_zero_iff (defectLinear a b c)

theorem defect_zero_iff_gram3 (a b c : VecR) :
    (∀ v, continuationDefect a b c v = 0) ↔ gram3 a b c = 0 := by
  rw [← defectEnergy_eq_zero_iff, defectEnergy_eq_gram3]
  constructor <;> intro h <;> linarith

/-- Full operator equality, for every input, rather than a sampled basis condition. -/
theorem factorization_iff_gram3 (a b c : VecR) :
    (∀ v, star a (star (octConj b) (star c v)) =
      star (star a (star (octConj b) c)) v) ↔ gram3 a b c = 0 := by
  simpa only [continuationDefect, sub_eq_zero] using defect_zero_iff_gram3 a b c

variable {R : Type*} [CommRing R]

def gram2 (a b : Fin 8 → R) : R := normSq a * normSq b - weightedInner a b ^ 2

theorem weightedInner_smul_left (r : R) (x y : Fin 8 → R) :
    weightedInner (r • x) y = r * weightedInner x y := by
  rw [weightedInner_comm, weightedInner_smul_right, weightedInner_comm y x]

theorem weightedInner_sub_left (x y z : Fin 8 → R) :
    weightedInner (x - y) z = weightedInner x z - weightedInner y z := by
  simp only [weightedInner, Pi.sub_apply]
  ring

theorem normSq_three_combination (r s t : R) (a b c : Fin 8 → R) :
    normSq (r • c - s • a - t • b) =
      r ^ 2 * normSq c + s ^ 2 * normSq a + t ^ 2 * normSq b -
      2 * r * s * weightedInner a c - 2 * r * t * weightedInner b c +
      2 * s * t * weightedInner a b := by
  simp only [normSq_sub, normSq_smul, weightedInner_sub_left,
    weightedInner_smul_left, weightedInner_smul_right]
  rw [weightedInner_comm c a, weightedInner_comm c b]
  ring

/-- The exact residual from projection onto the two represented directions. -/
theorem projection_residual_norm (a b c : Fin 8 → R) :
    normSq (gram2 a b • c -
      (normSq b * weightedInner a c - weightedInner a b * weightedInner b c) • a -
      (normSq a * weightedInner b c - weightedInner a b * weightedInner a c) • b) =
      gram2 a b * gram3 a b c := by
  rw [normSq_three_combination]
  dsimp [gram2, gram3]
  ring

theorem gram3_linear_combination (a b : Fin 8 → R) (r s : R) :
    gram3 a b (r • a + s • b) = 0 := by
  simp only [gram3, normSq_add, normSq_smul, weightedInner_add_right,
    weightedInner_smul_left, weightedInner_smul_right, weightedInner_self]
  rw [weightedInner_comm b a]
  ring

/-- In the independent case, the complete factorization kernel is this plane. -/
theorem factorization_iff_plane (a b c : VecR) (hd : 0 < gram2 a b) :
    (∀ v, star a (star (octConj b) (star c v)) =
      star (star a (star (octConj b) c)) v) ↔
      ∃ r s : ℝ, c = r • a + s • b := by
  rw [factorization_iff_gram3]
  constructor
  · intro hg
    let d := gram2 a b
    let u := normSq b * weightedInner a c - weightedInner a b * weightedInner b c
    let w := normSq a * weightedInner b c - weightedInner a b * weightedInner a c
    have hd0 : d ≠ 0 := ne_of_gt hd
    have hz : d • c - u • a - w • b = 0 := by
      apply (normSq_eq_zero_iff _).mp
      change normSq (gram2 a b • c -
        (normSq b * weightedInner a c - weightedInner a b * weightedInner b c) • a -
        (normSq a * weightedInner b c - weightedInner a b * weightedInner a c) • b) = 0
      rw [projection_residual_norm, hg, mul_zero]
    refine ⟨u / d, w / d, ?_⟩
    funext i
    have hi := congrFun hz i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    change c i = (u / d) * a i + (w / d) * b i
    calc
      c i = (d * c i) / d := by field_simp [hd0]
      _ = (u * a i + w * b i) / d := by congr 1; linear_combination hi
      _ = _ := by ring
  · rintro ⟨r, s, rfl⟩
    exact gram3_linear_combination a b r s

/-- A denominator-free quantitative law, retaining the degenerate case. -/
theorem defectEnergy_projection_residual (a b c : Fin 8 → R) :
    gram2 a b * defectEnergy a b c =
      96 * normSq (gram2 a b • c -
        (normSq b * weightedInner a c - weightedInner a b * weightedInner b c) • a -
        (normSq a * weightedInner b c - weightedInner a b * weightedInner a c) • b) := by
  rw [defectEnergy_eq_gram3, projection_residual_norm]
  ring

theorem two_vector_residual_norm (a b : Fin 8 → R) :
    normSq (normSq a • b - weightedInner a b • a) = normSq a * gram2 a b := by
  rw [normSq_sub, normSq_smul, normSq_smul, weightedInner_smul_left,
    weightedInner_smul_right, weightedInner_comm b a]
  dsimp [gram2]
  ring

theorem gram2_nonneg (a b : VecR) : 0 ≤ gram2 a b := by
  by_cases ha : normSq a = 0
  · have haz : a = 0 := (normSq_eq_zero_iff a).mp ha
    subst a
    simp [gram2, normSq, weightedInner]
  · have hqa : 0 < normSq a := lt_of_le_of_ne (normSq_nonneg a) (Ne.symm ha)
    have hn := normSq_nonneg (normSq a • b - weightedInner a b • a)
    rw [two_vector_residual_norm] at hn
    exact nonneg_of_mul_nonneg_right hn hqa

/-- The exceptional case admits every continuation, including zero factors. -/
theorem factorization_of_gram2_zero (a b c : VecR) (hd : gram2 a b = 0) :
    ∀ v, star a (star (octConj b) (star c v)) =
      star (star a (star (octConj b) c)) v := by
  apply (factorization_iff_gram3 a b c).mpr
  by_cases ha : normSq a = 0
  · have haz : a = 0 := (normSq_eq_zero_iff a).mp ha
    subst a
    simp [gram3, normSq, weightedInner]
  · have hz : normSq a • b - weightedInner a b • a = 0 := by
      apply (normSq_eq_zero_iff _).mp
      rw [two_vector_residual_norm, hd, mul_zero]
    have hc := congrArg (fun x : VecR => weightedInner x c) hz
    simp only [weightedInner_sub_left, weightedInner_smul_left] at hc
    have hcz : weightedInner (0 : VecR) c = 0 := by simp [weightedInner]
    rw [hcz] at hc
    have hm : normSq a * gram3 a b c = 0 := by
      dsimp [gram2] at hd
      dsimp [gram3]
      linear_combination (normSq a * normSq c - weightedInner a c ^ 2) * hd -
        (normSq a * weightedInner b c - weightedInner a b * weightedInner a c) * hc
    exact (mul_eq_zero.mp hm).resolve_left ha

end DesertOctavian.V133
