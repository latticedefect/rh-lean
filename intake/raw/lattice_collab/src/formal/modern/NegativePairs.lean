import NegativeFactors
import CircularBoundaryPairs

namespace DesertOctavian.V147
open V133 V134 V138 V144 V146

variable {R : Type*} [CommRing R]

/-- Exact Gram polynomial, before positivity or conic normalization. -/
theorem negative_gram (d b : Bool) (s t c z : R) :
    gram2 (negativeJ d b c z) (octConj (negativeI d b s t)) =
      z^2*(if d then t^2 else s^2)+conicWeight b*c^2*(s^2+t^2) := by
  cases d <;> cases b <;>
    simp [gram2,negativeI,negativeJ,conicWeight,normSq,octConj,weightedInner] <;> ring

/-- Interior Gram positivity includes both pure-z and zero-z conic endpoints. -/
theorem negative_gram_positive (d b : Bool) (s t c z : ℝ)
    (hs : s≠0) (ht : t≠0) (hc : z^2+conicWeight b*c^2=s^2+t^2) :
    0 < gram2 (negativeJ d b c z) (octConj (negativeI d b s t)) := by
  rw [negative_gram]
  have hs2 : 0<s^2 := sq_pos_of_ne_zero hs
  have ht2 : 0<t^2 := sq_pos_of_ne_zero ht
  have hQ : 0<s^2+t^2 := add_pos hs2 ht2
  have hw : 0<(conicWeight b : ℝ) := by cases b <;> norm_num [conicWeight]
  have hd : 0<(if d then t^2 else s^2) := by cases d <;> assumption
  by_cases hz : z=0
  · have hc2 : 0<c^2 := by
      by_contra hn
      have hh : c^2=0 := le_antisymm (le_of_not_gt hn) (sq_nonneg c)
      simp only [hz,zero_pow (by decide : 2≠0),hh,mul_zero,add_zero] at hc
      linarith
    have hp := mul_pos (mul_pos hw hc2) hQ
    simpa [hz] using hp
  · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hz) hd)
      (mul_nonneg (mul_nonneg (le_of_lt hw) (sq_nonneg c)) (le_of_lt hQ))

/-- The normalized ordered product preserves the physical norm. -/
theorem negative_factor_isometry (d b : Bool) (s t c z : ℝ)
    (hQ : s^2+t^2≠0) (hc : z^2+conicWeight b*c^2=s^2+t^2) :
    ((s^2+t^2)⁻¹)^2*normSq (negativeJ d b c z)*normSq (negativeI d b s t)=1 := by
  rw [negativeI_norm,negativeJ_norm,hc]
  field_simp [hQ]

/-- The full physical norm is preserved by the actual normalized operator. -/
theorem negative_operator_norm (d b : Bool) (s u t w c z : ℝ) (a v : VecR)
    (hb : s^2+t^2=2*(u^2+w^2)) (hQ : s^2+t^2≠0)
    (ha : alphaCoordinates d false u w a=conicAlpha d b c z)
    (hc : z^2+conicWeight b*c^2=s^2+t^2) :
    normSq (negativeOperator d false (quaternion s u t w) a v)=normSq v := by
  rw [negative_operator_factors d b s u t w c z a v hb hQ ha]
  exact scaled_product_norm _ _ _ v (negative_factor_isometry d b s t c z hQ hc)

/-- The entire represented input plane and the forced output, in both directions. -/
theorem negative_pair_iff (d b : Bool) (s u t w c z : ℝ) (a i j : VecR)
    (hb : s^2+t^2=2*(u^2+w^2)) (hs : s≠0) (ht : t≠0)
    (ha : alphaCoordinates d false u w a=conicAlpha d b c z)
    (hc : z^2+conicWeight b*c^2=s^2+t^2) (hi : i≠0) :
    (∀ v, (normSq i)⁻¹ • star j (star i v)=
      negativeOperator d false (quaternion s u t w) a v) ↔
      j=(s^2+t^2)⁻¹ • star (negativeJ d b c z) (star (negativeI d b s t) (octConj i)) ∧
      ∃ l k : ℝ, i=l • octConj (negativeJ d b c z)+k • negativeI d b s t := by
  have hQ : s^2+t^2≠0 := ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (sq_nonneg t))
  simp only [negative_operator_factors d b s u t w c z a _ hb hQ ha]
  exact scaled_product_pair_iff _ _ _ i j (inv_ne_zero hQ)
    (negative_gram_positive d b s t c z hs ht hc) hi

/-- Every represented pair has equal physical norms, including all signed conic endpoints. -/
theorem negative_pair_norm (d b : Bool) (s u t w c z : ℝ) (a i j : VecR)
    (hb : s^2+t^2=2*(u^2+w^2)) (hs : s≠0) (ht : t≠0)
    (ha : alphaCoordinates d false u w a=conicAlpha d b c z)
    (hc : z^2+conicWeight b*c^2=s^2+t^2) (hi : i≠0)
    (hr : ∀ v, (normSq i)⁻¹ • star j (star i v)=
      negativeOperator d false (quaternion s u t w) a v) :
    normSq j=normSq i := by
  have hQ : s^2+t^2≠0 := ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (sq_nonneg t))
  have hj := ((negative_pair_iff d b s u t w c z a i j hb hs ht ha hc hi).mp hr).1
  rw [hj,scaled_product_norm _ _ _ _ (negative_factor_isometry d b s t c z hQ hc),normSq_octConj]

/-- Exhaustive actual-input endpoint: every admitted multiplier has its complete represented plane. -/
theorem negative_actual_pairs (d : Bool) (s u t w : ℝ) (a : VecR)
    (hb : s^2+t^2=2*(u^2+w^2)) (hU : u^2+w^2≠0) (hs : s≠0) (ht : t≠0)
    (hu : FieldUnit a) (hk : ScalarSymmetric (negativeOperator d false (quaternion s u t w) a)) :
    ∃ (b : Bool) (c z : ℝ), alphaCoordinates d false u w a=conicAlpha d b c z ∧
      z^2+conicWeight b*c^2=s^2+t^2 ∧
      ∀ (i j : VecR), i≠0 →
      ((∀ v, (normSq i)⁻¹ • star j (star i v)=
        negativeOperator d false (quaternion s u t w) a v) ↔
      j=(s^2+t^2)⁻¹ • star (negativeJ d b c z) (star (negativeI d b s t) (octConj i)) ∧
      ∃ l k : ℝ, i=l • octConj (negativeJ d b c z)+k • negativeI d b s t) := by
  obtain ⟨b,c,z,ha,hc⟩ := negative_actual_conic_labels d s u t w a hb hU hs ht ⟨hu,hk⟩
  exact ⟨b,c,z,ha,hc,fun i j hi => negative_pair_iff d b s u t w c z a i j hb hs ht ha hc hi⟩

/-- Both kappa signs and every admitted negative-epsilon interior multiplier are covered. -/
theorem negative_actual_pairs_all_signs (d k : Bool) (s u t w : ℝ) (a : VecR)
    (hb : s^2+t^2=2*(u^2+w^2)) (hU : u^2+w^2≠0) (hs : s≠0) (ht : t≠0)
    (hu : FieldUnit a) (hk : ScalarSymmetric (negativeOperator d k (quaternion s u t w) a)) :
    k=false ∧
    ∃ (b : Bool) (c z : ℝ), alphaCoordinates d k u w a=conicAlpha d b c z ∧
      z^2+conicWeight b*c^2=s^2+t^2 ∧
      ∀ (i j : VecR), i≠0 →
      ((∀ v, (normSq i)⁻¹ • star j (star i v)=
        negativeOperator d k (quaternion s u t w) a v) ↔
      j=(s^2+t^2)⁻¹ • star (negativeJ d b c z) (star (negativeI d b s t) (octConj i)) ∧
      ∃ l k : ℝ, i=l • octConj (negativeJ d b c z)+k • negativeI d b s t) := by
  have hk0 := negative_interior_kappa d k s u t w a hb hU hs ht hu hk
  subst k
  exact ⟨rfl,negative_actual_pairs d s u t w a hb hU hs ht hu hk⟩

end DesertOctavian.V147
