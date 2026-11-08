import NegativeRankOne
import CircularBoundaryPairs

namespace DesertOctavian.V148
open V133 V134 V138 V144 V146

variable {R : Type*} [CommRing R]

/-- Every represented input lies in this retained, ordered two-plane. -/
def rankIn (k : Bool) (A B C F l m : R) : Fin 8 → R :=
  l • octConj (rankP k A B)+m • octConj (rankR k C F)

/-- Its physical norm has no mixed term because the original supports are orthogonal. -/
theorem rankIn_norm (k : Bool) (A B C F l m : R) :
    normSq (rankIn k A B C F l m) =
      l^2*normSq (rankP k A B)+m^2*normSq (rankR k C F) := by
  cases k <;> simp [rankIn,rankP,rankR,octConj,normSq] <;> ring

/-- Exact Gram polynomial, independent of order or positivity assumptions. -/
theorem rank_gram (k : Bool) (A B C F : R) :
    gram2 (rankP k A B) (octConj (octConj (rankR k C F))) =
      normSq (rankP k A B)*normSq (rankR k C F) := by
  rw [octConj_involutive]
  simp only [gram2,rank_inner,zero_pow (by decide : 2≠0),sub_zero]

private theorem rank_output_false_0 (A B C F l m : R) :
    star (rankP false A B) (star (octConj (rankR false C F))
      (octConj (rankIn false A B C F l m))) 0 =
      ((-l) • (normSq (rankP false A B) • rankR false C F) +
      m • (normSq (rankR false C F) • rankP false A B)) 0 := by
  simp [rankIn,rankP,rankR,octConj,star,normSq]
  ring

private theorem rank_output_false_1 (A B C F l m : R) :
    star (rankP false A B) (star (octConj (rankR false C F))
      (octConj (rankIn false A B C F l m))) 1 =
      ((-l) • (normSq (rankP false A B) • rankR false C F) +
      m • (normSq (rankR false C F) • rankP false A B)) 1 := by
  simp [rankIn,rankP,rankR,octConj,star,normSq]
  ring

private theorem rank_output_false_2 (A B C F l m : R) :
    star (rankP false A B) (star (octConj (rankR false C F))
      (octConj (rankIn false A B C F l m))) 2 =
      ((-l) • (normSq (rankP false A B) • rankR false C F) +
      m • (normSq (rankR false C F) • rankP false A B)) 2 := by
  simp [rankIn,rankP,rankR,octConj,star,normSq]
  ring

private theorem rank_output_false_3 (A B C F l m : R) :
    star (rankP false A B) (star (octConj (rankR false C F))
      (octConj (rankIn false A B C F l m))) 3 =
      ((-l) • (normSq (rankP false A B) • rankR false C F) +
      m • (normSq (rankR false C F) • rankP false A B)) 3 := by
  simp [rankIn,rankP,rankR,octConj,star,normSq]
  ring

private theorem rank_output_false_4 (A B C F l m : R) :
    star (rankP false A B) (star (octConj (rankR false C F))
      (octConj (rankIn false A B C F l m))) 4 =
      ((-l) • (normSq (rankP false A B) • rankR false C F) +
      m • (normSq (rankR false C F) • rankP false A B)) 4 := by
  simp [rankIn,rankP,rankR,octConj,star,normSq]
  ring

private theorem rank_output_false_5 (A B C F l m : R) :
    star (rankP false A B) (star (octConj (rankR false C F))
      (octConj (rankIn false A B C F l m))) 5 =
      ((-l) • (normSq (rankP false A B) • rankR false C F) +
      m • (normSq (rankR false C F) • rankP false A B)) 5 := by
  simp [rankIn,rankP,rankR,octConj,star,normSq]
  ring

private theorem rank_output_false_6 (A B C F l m : R) :
    star (rankP false A B) (star (octConj (rankR false C F))
      (octConj (rankIn false A B C F l m))) 6 =
      ((-l) • (normSq (rankP false A B) • rankR false C F) +
      m • (normSq (rankR false C F) • rankP false A B)) 6 := by
  simp [rankIn,rankP,rankR,octConj,star,normSq]
  ring

private theorem rank_output_false_7 (A B C F l m : R) :
    star (rankP false A B) (star (octConj (rankR false C F))
      (octConj (rankIn false A B C F l m))) 7 =
      ((-l) • (normSq (rankP false A B) • rankR false C F) +
      m • (normSq (rankR false C F) • rankP false A B)) 7 := by
  simp [rankIn,rankP,rankR,octConj,star,normSq]
  ring

private theorem rank_output_true_0 (A B C F l m : R) :
    star (rankP true A B) (star (octConj (rankR true C F))
      (octConj (rankIn true A B C F l m))) 0 =
      ((-l) • (normSq (rankP true A B) • rankR true C F) +
      m • (normSq (rankR true C F) • rankP true A B)) 0 := by
  simp [rankIn,rankP,rankR,octConj,star,normSq]
  ring

private theorem rank_output_true_1 (A B C F l m : R) :
    star (rankP true A B) (star (octConj (rankR true C F))
      (octConj (rankIn true A B C F l m))) 1 =
      ((-l) • (normSq (rankP true A B) • rankR true C F) +
      m • (normSq (rankR true C F) • rankP true A B)) 1 := by
  simp [rankIn,rankP,rankR,octConj,star,normSq]
  ring

private theorem rank_output_true_2 (A B C F l m : R) :
    star (rankP true A B) (star (octConj (rankR true C F))
      (octConj (rankIn true A B C F l m))) 2 =
      ((-l) • (normSq (rankP true A B) • rankR true C F) +
      m • (normSq (rankR true C F) • rankP true A B)) 2 := by
  simp [rankIn,rankP,rankR,octConj,star,normSq]
  ring

private theorem rank_output_true_3 (A B C F l m : R) :
    star (rankP true A B) (star (octConj (rankR true C F))
      (octConj (rankIn true A B C F l m))) 3 =
      ((-l) • (normSq (rankP true A B) • rankR true C F) +
      m • (normSq (rankR true C F) • rankP true A B)) 3 := by
  simp [rankIn,rankP,rankR,octConj,star,normSq]
  ring

private theorem rank_output_true_4 (A B C F l m : R) :
    star (rankP true A B) (star (octConj (rankR true C F))
      (octConj (rankIn true A B C F l m))) 4 =
      ((-l) • (normSq (rankP true A B) • rankR true C F) +
      m • (normSq (rankR true C F) • rankP true A B)) 4 := by
  simp [rankIn,rankP,rankR,octConj,star,normSq]
  ring

private theorem rank_output_true_5 (A B C F l m : R) :
    star (rankP true A B) (star (octConj (rankR true C F))
      (octConj (rankIn true A B C F l m))) 5 =
      ((-l) • (normSq (rankP true A B) • rankR true C F) +
      m • (normSq (rankR true C F) • rankP true A B)) 5 := by
  simp [rankIn,rankP,rankR,octConj,star,normSq]
  ring

private theorem rank_output_true_6 (A B C F l m : R) :
    star (rankP true A B) (star (octConj (rankR true C F))
      (octConj (rankIn true A B C F l m))) 6 =
      ((-l) • (normSq (rankP true A B) • rankR true C F) +
      m • (normSq (rankR true C F) • rankP true A B)) 6 := by
  simp [rankIn,rankP,rankR,octConj,star,normSq]
  ring

private theorem rank_output_true_7 (A B C F l m : R) :
    star (rankP true A B) (star (octConj (rankR true C F))
      (octConj (rankIn true A B C F l m))) 7 =
      ((-l) • (normSq (rankP true A B) • rankR true C F) +
      m • (normSq (rankR true C F) • rankP true A B)) 7 := by
  simp [rankIn,rankP,rankR,octConj,star,normSq]
  ring

/-- The matching unnormalized output on the entire input plane. -/
theorem rank_output (k : Bool) (A B C F l m : R) :
    star (rankP k A B) (star (octConj (rankR k C F))
      (octConj (rankIn k A B C F l m))) =
      (-l) • (normSq (rankP k A B) • rankR k C F) +
      m • (normSq (rankR k C F) • rankP k A B) := by
  funext n
  cases k <;> fin_cases n
  · exact rank_output_false_0 A B C F l m
  · exact rank_output_false_1 A B C F l m
  · exact rank_output_false_2 A B C F l m
  · exact rank_output_false_3 A B C F l m
  · exact rank_output_false_4 A B C F l m
  · exact rank_output_false_5 A B C F l m
  · exact rank_output_false_6 A B C F l m
  · exact rank_output_false_7 A B C F l m
  · exact rank_output_true_0 A B C F l m
  · exact rank_output_true_1 A B C F l m
  · exact rank_output_true_2 A B C F l m
  · exact rank_output_true_3 A B C F l m
  · exact rank_output_true_4 A B C F l m
  · exact rank_output_true_5 A B C F l m
  · exact rank_output_true_6 A B C F l m
  · exact rank_output_true_7 A B C F l m

section Field
variable {K : Type*} [Field K]

/-- Explicit forced output in the same coefficient field, preserving the c denominator. -/
def rankOut (k : Bool) (c A B C F l m : K) : Fin 8 → K :=
  c⁻¹ • ((-l) • (normSq (rankP k A B) • rankR k C F) +
    m • (normSq (rankR k C F) • rankP k A B))

/-- The product norm condition is exactly the physical isometry scaling. -/
theorem rank_isometry_factor (k : Bool) (c A B C F : K) (hc : c≠0)
    (hn : normSq (rankP k A B)*normSq (rankR k C F)=c^2) :
    (c⁻¹)^2*normSq (rankP k A B)*normSq (octConj (rankR k C F))=1 := by
  rw [normSq_octConj]
  calc
    _ = (c⁻¹)^2*(normSq (rankP k A B)*normSq (rankR k C F)) := by ring
    _ = 1 := by rw [hn]; field_simp [hc]

end Field

/-- There is no scalar degeneration: the admitted rank-one plane has positive Gram. -/
theorem rank_gram_positive (k : Bool) (c A B C F : ℝ) (hc : c≠0)
    (hn : normSq (rankP k A B)*normSq (rankR k C F)=c^2) :
    0<gram2 (rankP k A B) (octConj (octConj (rankR k C F))) := by
  rw [rank_gram,hn]
  exact sq_pos_of_ne_zero hc

/-- Every labelled pair has the displayed equal physical norm, including zero labels. -/
theorem rank_pair_norm_formula (k : Bool) (c A B C F l m : ℝ) (hc : c≠0)
    (hn : normSq (rankP k A B)*normSq (rankR k C F)=c^2) :
    normSq (rankOut k c A B C F l m)=normSq (rankIn k A B C F l m) ∧
    normSq (rankIn k A B C F l m)=
      l^2*normSq (rankP k A B)+m^2*normSq (rankR k C F) := by
  refine ⟨?_,rankIn_norm k A B C F l m⟩
  unfold rankOut
  rw [← rank_output,scaled_product_norm _ _ _ _ (rank_isometry_factor k c A B C F hc hn),
    normSq_octConj]

/-- Nonzero plane parameters give positive physical norm; neither direction collapses. -/
theorem rankIn_positive (k : Bool) (c A B C F l m : ℝ) (hc : c≠0)
    (hn : normSq (rankP k A B)*normSq (rankR k C F)=c^2)
    (hlm : l≠0 ∨ m≠0) : 0<normSq (rankIn k A B C F l m) := by
  have hp : 0<normSq (rankP k A B) := by
    nlinarith [normSq_nonneg (rankP k A B),normSq_nonneg (rankR k C F),sq_pos_of_ne_zero hc]
  have hr : 0<normSq (rankR k C F) := by
    nlinarith [normSq_nonneg (rankP k A B),normSq_nonneg (rankR k C F),sq_pos_of_ne_zero hc]
  rw [rankIn_norm]
  rcases hlm with hl | hm
  · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hl) hp)
      (mul_nonneg (sq_nonneg m) (le_of_lt hr))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg l) (le_of_lt hp))
      (mul_pos (sq_pos_of_ne_zero hm) hr)

/-- The literal actual operator preserves the full physical norm. -/
theorem negative_rank_operator_norm (d k : Bool) (c u w A B C F : ℝ) (a v : VecR)
    (hb : c^2=2*(u^2+w^2)) (hc : c≠0)
    (ha : alphaCoordinates d k u w a=rankAlpha d k A B C F)
    (hn : normSq (rankP k A B)*normSq (rankR k C F)=c^2) :
    normSq (negativeOperator d k (rankOuter d c u w) a v)=normSq v := by
  rw [negative_rank_operator d k c u w A B C F a v hb hc ha]
  exact scaled_product_norm _ _ _ v (rank_isometry_factor k c A B C F hc hn)

/-- Complete real input plane and unique forced output of the actual operator. -/
theorem negative_rank_pair_iff (d k : Bool) (c u w A B C F : ℝ) (a i j : VecR)
    (hb : c^2=2*(u^2+w^2)) (hc : c≠0)
    (ha : alphaCoordinates d k u w a=rankAlpha d k A B C F)
    (hn : normSq (rankP k A B)*normSq (rankR k C F)=c^2) (hi : i≠0) :
    (∀ v, (normSq i)⁻¹ • star j (star i v)=
      negativeOperator d k (rankOuter d c u w) a v) ↔
      j=negativeOperator d k (rankOuter d c u w) a (octConj i) ∧
      ∃ l m : ℝ, i=rankIn k A B C F l m := by
  simp only [negative_rank_operator d k c u w A B C F a _ hb hc ha,rankIn]
  exact scaled_product_pair_iff _ _ _ i j (inv_ne_zero hc)
    (rank_gram_positive k c A B C F hc hn) hi

/-- Explicit complete ordered pairs, retaining both independent plane labels. -/
theorem negative_rank_explicit_pair_iff (d k : Bool) (c u w A B C F : ℝ) (a i j : VecR)
    (hb : c^2=2*(u^2+w^2)) (hc : c≠0)
    (ha : alphaCoordinates d k u w a=rankAlpha d k A B C F)
    (hn : normSq (rankP k A B)*normSq (rankR k C F)=c^2) (hi : i≠0) :
    (∀ v, (normSq i)⁻¹ • star j (star i v)=
      negativeOperator d k (rankOuter d c u w) a v) ↔
      ∃ l m : ℝ, i=rankIn k A B C F l m ∧ j=rankOut k c A B C F l m := by
  rw [negative_rank_pair_iff d k c u w A B C F a i j hb hc ha hn hi]
  constructor
  · rintro ⟨hj,l,m,hi'⟩
    refine ⟨l,m,hi',?_⟩
    rw [hj,hi',negative_rank_operator d k c u w A B C F a _ hb hc ha,rank_output]
    rfl
  · rintro ⟨l,m,hi',hj⟩
    refine ⟨?_,l,m,hi'⟩
    rw [hj,hi',negative_rank_operator d k c u w A B C F a _ hb hc ha,rank_output]
    rfl

/-- Every represented pair has equal full physical norms. -/
theorem negative_rank_pair_norm (d k : Bool) (c u w A B C F : ℝ) (a i j : VecR)
    (hb : c^2=2*(u^2+w^2)) (hc : c≠0)
    (ha : alphaCoordinates d k u w a=rankAlpha d k A B C F)
    (hn : normSq (rankP k A B)*normSq (rankR k C F)=c^2) (hi : i≠0)
    (hr : ∀ v, (normSq i)⁻¹ • star j (star i v)=
      negativeOperator d k (rankOuter d c u w) a v) :
    normSq j=normSq i := by
  have hj := ((negative_rank_pair_iff d k c u w A B C F a i j hb hc ha hn hi).mp hr).1
  rw [hj,negative_rank_operator_norm d k c u w A B C F a _ hb hc ha hn,normSq_octConj]

/-- Every actual admitted W/B4 multiplier has this exhaustive real factor system. -/
theorem negative_rank_actual_pairs (d k : Bool) (c u w : ℝ) (a : VecR)
    (hb : c^2=2*(u^2+w^2)) (hc : c≠0)
    (hu : FieldUnit a) (hk : ScalarSymmetric (negativeOperator d k (rankOuter d c u w) a)) :
    ∃ A B C F : ℝ, alphaCoordinates d k u w a=rankAlpha d k A B C F ∧
      normSq (rankP k A B)*normSq (rankR k C F)=c^2 ∧
      ∀ (i j : VecR), i≠0 →
        ((∀ v, (normSq i)⁻¹ • star j (star i v)=
          negativeOperator d k (rankOuter d c u w) a v) ↔
          ∃ l m : ℝ, i=rankIn k A B C F l m ∧ j=rankOut k c A B C F l m) := by
  have hU : u^2+w^2≠0 := by
    intro hh
    rw [hh,mul_zero] at hb
    exact hc (sq_eq_zero_iff.mp hb)
  obtain ⟨A,B,C,F,ha,hn⟩ := negative_rank_actual_labels d k c u w a hb hU hu hk
  exact ⟨A,B,C,F,ha,hn,fun i j hi =>
    negative_rank_explicit_pair_iff d k c u w A B C F a i j hb hc ha hn hi⟩

end DesertOctavian.V148
