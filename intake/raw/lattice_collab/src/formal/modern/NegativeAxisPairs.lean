import NegativeAxis
import CircularBoundaryPairs

namespace DesertOctavian.V148
open V133 V134 V138 V144 V146

/-- Exact physical Gram determinant of every signed axis product. -/
theorem axis_gram (d : Bool) (n : Fin 4) (v z : ℝ) :
    gram2 (axisP d n v z) (octConj (axisI n))=
      (axisNorm n)^2*axisWeight n*v^2 := by
  cases d <;> fin_cases n <;>
    simp [axisP,axisI,axisNorm,axisWeight,gram2,normSq,weightedInner,octConj,
      Matrix.cons_val] <;> ring

theorem axis_gram_pos (d : Bool) (n : Fin 4) (v z : ℝ) (hv : v≠0) :
    0<gram2 (axisP d n v z) (octConj (axisI n)) := by
  rw [axis_gram]
  have hn : 0<(axisNorm n : ℝ) := by fin_cases n <;> norm_num [axisNorm]
  have hw : 0<(axisWeight n : ℝ) := by fin_cases n <;> norm_num [axisWeight]
  exact mul_pos (mul_pos (sq_pos_of_pos hn) hw) (sq_pos_of_ne_zero hv)

private def axisSlope (n : Fin 4) : ℝ := ![-1,-2,-3,1] n

private theorem axisSlope_ne_zero (n : Fin 4) : axisSlope n≠0 := by
  fin_cases n <;> norm_num [axisSlope]

private theorem axis_conjP (d : Bool) (n : Fin 4) (v z : ℝ) :
    octConj (axisP d n v z) =
      (if d then z else -z) • axisI n+(axisSlope n*v) • axisE n := by
  funext m
  cases d <;> fin_cases n <;> fin_cases m <;>
    simp [axisP,axisI,axisE,axisSlope,octConj,Matrix.cons_val]

private theorem plane_change (a b : VecR) (s t : ℝ) (ht : t≠0) (i : VecR) :
    (∃ l k : ℝ, i=l • (s • a+t • b)+k • a) ↔
      ∃ l k : ℝ, i=l • a+k • b := by
  constructor
  · rintro ⟨l,k,rfl⟩
    refine ⟨l*s+k,l*t,?_⟩
    funext m
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · rintro ⟨l,k,rfl⟩
    refine ⟨k/t,l-(k/t)*s,?_⟩
    funext m
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring

/-- The defect plane is exactly the named coordinate plane when the axis is nonzero. -/
theorem axis_input_plane_iff (d : Bool) (n : Fin 4) (v z : ℝ) (i : VecR) (hv : v≠0) :
    (∃ l k : ℝ, i=l • octConj (axisP d n v z)+k • axisI n) ↔
      ∃ l k : ℝ, i=l • axisI n+k • axisE n := by
  rw [axis_conjP]
  exact plane_change _ _ _ _ (mul_ne_zero (axisSlope_ne_zero n) hv) i

/-- Complete real one-axis pair law. Rational exhaustion is a separate theorem. -/
theorem axis_actual_pair_iff (d : Bool) (n : Fin 4) (c u w v z : ℝ)
    (a i j : VecR) (hb : c^2=2*(u^2+w^2)) (hc : c≠0)
    (ha : alphaCoordinates d false u w a=axisAlpha d n v z) (hv : v≠0) (hi : i≠0) :
    (∀ b, (normSq i)⁻¹ • star j (star i b)=negativeOperator d false
      (quaternion (if d then c else 0) u (if d then 0 else c) w) a b) ↔
    j=negativeOperator d false
      (quaternion (if d then c else 0) u (if d then 0 else c) w) a (octConj i) ∧
      ∃ l k : ℝ, i=l • axisI n+k • axisE n := by
  simp only [axis_actual_operator d n c u w v z a _ hb hc ha]
  rw [scaled_product_pair_iff _ _ _ i j
    (inv_ne_zero (mul_ne_zero hc (axisNorm_ne_zero n))) (axis_gram_pos d n v z hv) hi]
  rw [axis_input_plane_iff d n v z i hv]

/-- Unit one-axis conics preserve the actual physical norm. -/
theorem axis_actual_operator_norm (d : Bool) (n : Fin 4) (c u w v z : ℝ)
    (a b : VecR) (hb : c^2=2*(u^2+w^2)) (hc : c≠0)
    (ha : alphaCoordinates d false u w a=axisAlpha d n v z)
    (hn : z^2+axisWeight n*v^2=c^2) :
    normSq (negativeOperator d false
      (quaternion (if d then c else 0) u (if d then 0 else c) w) a b)=normSq b := by
  rw [axis_actual_operator d n c u w v z a b hb hc ha]
  apply scaled_product_norm
  rw [axisP_norm,axisI_norm,hn]
  field_simp [hc,axisNorm_ne_zero (K:=ℝ) n]

/-- The forced output of every represented nonzero one-axis input has equal physical norm. -/
theorem axis_actual_pair_norm (d : Bool) (n : Fin 4) (c u w v z : ℝ)
    (a i j : VecR) (hb : c^2=2*(u^2+w^2)) (hc : c≠0)
    (ha : alphaCoordinates d false u w a=axisAlpha d n v z)
    (hn : z^2+axisWeight n*v^2=c^2) (hv : v≠0) (hi : i≠0)
    (hr : ∀ b, (normSq i)⁻¹ • star j (star i b)=negativeOperator d false
      (quaternion (if d then c else 0) u (if d then 0 else c) w) a b) :
    normSq j=normSq i := by
  have hj := ((axis_actual_pair_iff d n c u w v z a i j hb hc ha hv hi).mp hr).1
  rw [hj,axis_actual_operator_norm d n c u w v z a (octConj i) hb hc ha hn,normSq_octConj]

private theorem scalar_pair_iff (r : ℝ) (i j : VecR) (hi : i≠0) :
    (∀ b, (normSq i)⁻¹ • star j (star i b)=r • b) ↔ j=r • octConj i := by
  constructor
  · intro hh
    exact normalized_representation_output (r • LinearMap.id) i j hi hh
  · rintro rfl b
    rw [star_smul_left,star_octConj_left,smul_smul,smul_smul]
    have hq := ne_of_gt (normSq_pos i hi)
    have he : (normSq i)⁻¹*r*normSq i=r := by field_simp
    rw [he]

/-- Scalar endpoints have the full eight-coordinate input space, with unique forced output. -/
theorem axis_scalar_actual_pair_iff (d : Bool) (n : Fin 4) (c u w z : ℝ)
    (a i j : VecR) (hb : c^2=2*(u^2+w^2)) (hc : c≠0)
    (ha : alphaCoordinates d false u w a=axisAlpha d n 0 z) (hi : i≠0) :
    (∀ b, (normSq i)⁻¹ • star j (star i b)=negativeOperator d false
      (quaternion (if d then c else 0) u (if d then 0 else c) w) a b) ↔
      j=((if d then z else -z)/c) • octConj i := by
  simp only [axis_scalar_actual_operator d n c u w z a _ hb hc ha]
  exact scalar_pair_iff _ i j hi

/-- Every nonzero vector represents every scalar unit endpoint and keeps its physical norm. -/
theorem axis_scalar_full8 (d : Bool) (n : Fin 4) (c u w z : ℝ)
    (a : VecR) (hb : c^2=2*(u^2+w^2)) (hc : c≠0)
    (ha : alphaCoordinates d false u w a=axisAlpha d n 0 z) (hz : z^2=c^2) :
    (((if d then z else -z)/c)=1 ∨ ((if d then z else -z)/c)=-1) ∧
    ∀ i : VecR, i≠0 → ∃! j : VecR,
      (∀ b, (normSq i)⁻¹ • star j (star i b)=negativeOperator d false
        (quaternion (if d then c else 0) u (if d then 0 else c) w) a b) ∧
        normSq j=normSq i := by
  refine ⟨axis_scalar_sign d c z hc hz,?_⟩
  intro i hi
  refine ⟨((if d then z else -z)/c) • octConj i,⟨?_,?_⟩,?_⟩
  · exact (axis_scalar_actual_pair_iff d n c u w z a i _ hb hc ha hi).mpr rfl
  · rw [normSq_smul,normSq_octConj]
    rcases axis_scalar_sign d c z hc hz with h | h <;> rw [h] <;> norm_num
  · intro j hj
    exact (axis_scalar_actual_pair_iff d n c u w z a i j hb hc ha hi).mp hj.1

end DesertOctavian.V148
