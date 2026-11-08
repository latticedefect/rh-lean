import SliceFactors
import CircularBoundaryPairs

/-! Rational factors for every actual admitted full unit on the remaining slice.
The original ordered operator is retained on every real input. -/
namespace DesertOctavian.V157
open V133 V134 V138 V151 V152 V156

/-- Rational admission supplies all polynomial hypotheses, without discarding
any zero stratum of the outer or multiplier coordinates. -/
theorem slice_unit_constraints (b a : VecQ) (hb : SliceOuter b) (h4 : b 4≠0)
    (hs : ScalarSymmetric (admissionOperator b a true true true)) (hf : FieldUnit a) :
    V155.PureSupport a ∧ a 0*a 1+3*a 6*a 7=0 ∧ b 2*b 0*a 1=0 ∧
      b 2*b 0*a 7=0 ∧ a 0≠0 ∧ normSq a=1 := by
  have hq : 0<normSq b := by
    rw [slice_normSq b hb]
    nlinarith [sq_nonneg (b 0),sq_nonneg (b 2),sq_pos_of_ne_zero h4]
  obtain ⟨hk,hn,hc⟩ := (actual_slice_fieldUnit_iff b a hb h4 (ne_of_gt hq)).mp ⟨hs,hf⟩
  have hx := pure_fieldUnit_scalar_ne_zero a hk.1 hf
  have hw : b 2*b 0*a 7=0 := by nlinarith [hk.2]
  have he : a 0*(b 2*b 0*a 1)=0 := by
    linear_combination b 2*b 0*hc-3*a 6*hw
  exact ⟨hk.1,hc,(mul_eq_zero.mp he).resolve_left hx,hw,hx,hn⟩

/-- The scale and the literal multiplication order follow from the raw identity. -/
theorem slice_normalized_product {K : Type*} [Field K] (b a v : Fin 8 → K)
    (hb : SliceOuter b) (ha : V155.PureSupport a)
    (hc : a 0*a 1+3*a 6*a 7=0)
    (hu : b 2*b 0*a 1=0) (hw : b 2*b 0*a 7=0) (hn : sliceN b a≠0) :
    admissionOperator b a true true true v=
      (normSq b*sliceN b a)⁻¹ • star (sliceP b a) (star (sliceF b a) v) := by
  rw [admissionOperator_identity,slice_product b a v hb ha hc hu hw,smul_smul]
  congr 1
  simp [mul_inv_rev,hn,mul_assoc,mul_left_comm]

private theorem castQ_norm (v : VecQ) : normSq (castQ v)=(normSq v : ℚ) := by
  exact normSq_ratCast v

private theorem castQ_inner (v w : VecQ) :
    weightedInner (castQ v) (castQ w)=(weightedInner v w : ℚ) := by
  simp only [weightedInner,castQ]
  push_cast
  rfl

private theorem castQ_add (v w : VecQ) : castQ (v+w)=castQ v+castQ w := by
  ext k
  simp [castQ]

private theorem sliceN_castQ (b a : VecQ) :
    sliceN (castQ b) (castQ a)=(sliceN b a : ℚ) := by
  simp only [sliceN,sliceDelta,sliceAlpha,castQ]
  push_cast
  rfl

private theorem sliceF_castQ (b a : VecQ) :
    sliceF (castQ b) (castQ a)=castQ (sliceF b a) := by
  ext k
  fin_cases k <;> simp [sliceF,sliceBeta,sliceGamma,sliceAlpha,castQ]

private theorem sliceP_castQ (b a : VecQ) :
    sliceP (castQ b) (castQ a)=castQ (sliceP b a) := by
  ext k
  fin_cases k <;> simp [sliceP,sliceN,sliceBeta,sliceGamma,sliceDelta,sliceAlpha,castQ]

private theorem sliceOuter_castQ (b : VecQ) (hb : SliceOuter b) : SliceOuter (castQ b) := by
  rcases hb with ⟨h1,h3,h5,h6,h7⟩
  exact ⟨by simp [castQ,h1],by simp [castQ,h3],by simp [castQ,h5],
    by simp [castQ,h6],by simp [castQ,h7]⟩

private theorem pureSupport_castQ (a : VecQ) (ha : V155.PureSupport a) :
    V155.PureSupport (castQ a) := by
  rcases ha with ⟨h2,h3,h4,h5⟩
  exact ⟨by simp [castQ,h2],by simp [castQ,h3],by simp [castQ,h4],by simp [castQ,h5]⟩

private theorem gram2_castQ (v w : VecQ) :
    gram2 (castQ v) (castQ w)=(gram2 v w : ℚ) := by
  simp only [gram2,castQ_norm,castQ_inner]
  push_cast
  rfl

/-- Exact actual-operator identity, universally on real inputs, from arbitrary
rational eight-coordinate admission data. -/
theorem actual_slice_ordered_product (b a : VecQ) (hb : SliceOuter b) (h4 : b 4≠0)
    (hs : ScalarSymmetric (admissionOperator b a true true true)) (hf : FieldUnit a)
    (v : VecR) :
    admissionOperator (castQ b) (castQ a) true true true v=
      ((normSq b*sliceN b a : ℚ) : ℝ)⁻¹ •
        star (castQ (sliceP b a)) (star (castQ (sliceF b a)) v) := by
  obtain ⟨ha,hc,hu,hw,hx,_⟩ := slice_unit_constraints b a hb h4 hs hf
  have hn := sliceN_pos b a h4 hx
  have hc' : castQ a 0*castQ a 1+3*castQ a 6*castQ a 7=0 := by
    dsimp [castQ]; exact_mod_cast hc
  have hu' : castQ b 2*castQ b 0*castQ a 1=0 := by
    dsimp [castQ]; exact_mod_cast hu
  have hw' : castQ b 2*castQ b 0*castQ a 7=0 := by
    dsimp [castQ]; exact_mod_cast hw
  have hn' : sliceN (castQ b) (castQ a)≠0 := by
    rw [sliceN_castQ]; exact_mod_cast (ne_of_gt hn)
  rw [slice_normalized_product _ _ _ (sliceOuter_castQ b hb)
    (pureSupport_castQ a ha) hc' hu' hw' hn',castQ_norm,sliceN_castQ,
    sliceP_castQ,sliceF_castQ]
  simp only [Rat.cast_mul]

private theorem admitted_norm_pos (b a : VecQ) (hb : SliceOuter b) (h4 : b 4≠0)
    (hs : ScalarSymmetric (admissionOperator b a true true true)) (hf : FieldUnit a) :
    0<normSq b ∧ 0<sliceN b a := by
  constructor
  · rw [slice_normSq b hb]
    nlinarith [sq_nonneg (b 0),sq_nonneg (b 2),sq_pos_of_ne_zero h4]
  · exact sliceN_pos b a h4 (slice_unit_constraints b a hb h4 hs hf).2.2.2.2.1

private theorem admitted_gram_pos (b a : VecQ) (hb : SliceOuter b) (h4 : b 4≠0)
    (hs : ScalarSymmetric (admissionOperator b a true true true)) (hf : FieldUnit a) :
    0<gram2 (castQ (sliceP b a)) (octConj (castQ (sliceF b a))) := by
  obtain ⟨ha,hc,hu,hw,hx,hn⟩ := slice_unit_constraints b a hb h4 hs hf
  rw [octConj_castQ,gram2_castQ]
  exact_mod_cast slice_gram_pos b a hb ha hc hu hw h4 hx hn

/-- Explicit rational factors have the same positive norm and represent the
actual operator on every real vector. -/
theorem actual_slice_equal_norm_witness (b a : VecQ) (hb : SliceOuter b) (h4 : b 4≠0)
    (hs : ScalarSymmetric (admissionOperator b a true true true)) (hf : FieldUnit a) :
    normSq (sliceF b a)=sliceN b a ∧
    normSq ((normSq b)⁻¹ • sliceP b a)=sliceN b a ∧ 0<sliceN b a ∧
    ∀ v : VecR, (normSq (castQ (sliceF b a)))⁻¹ •
      star (castQ ((normSq b)⁻¹ • sliceP b a)) (star (castQ (sliceF b a)) v)=
      admissionOperator (castQ b) (castQ a) true true true v := by
  obtain ⟨ha,hc,hu,hw,_,hn⟩ := slice_unit_constraints b a hb h4 hs hf
  obtain ⟨hq,hN⟩ := admitted_norm_pos b a hb h4 hs hf
  refine ⟨sliceF_norm b a,?_,hN,?_⟩
  · rw [normSq_smul,sliceP_norm b a hb ha hc hu hw,hn]
    field_simp [ne_of_gt hq]
  · intro v
    rw [actual_slice_ordered_product b a hb h4 hs hf v,castQ_norm,sliceF_norm,
      castQ_smul,star_smul_left,smul_smul]
    congr 1
    simp only [Rat.cast_inv,Rat.cast_mul,mul_inv_rev]

/-- Rational descent of this plane uses a nonzero first coordinate and the
physical inner product, and introduces no extension-field coefficients. -/
private theorem rational_plane_iff (p f i : VecQ) (hp : p 0≠0) (hf : f 0=0)
    (hn : normSq f≠0) :
    (∃ l k : ℝ, castQ i=l • castQ p+k • castQ f) ↔
      ∃ l k : ℚ, i=l • p+k • f := by
  constructor
  · rintro ⟨l,k,hi⟩
    let lq : ℚ := i 0/p 0
    let kq : ℚ := (weightedInner f i-lq*weightedInner f p)/normSq f
    have hp' : (p 0 : ℝ)≠0 := by exact_mod_cast hp
    have hn' : ((normSq f : ℚ) : ℝ)≠0 := by exact_mod_cast hn
    have hi0 : (i 0 : ℝ)=l*(p 0 : ℝ) := by
      have he := congrFun hi 0
      simpa [castQ,hf] using he
    have hl : (lq : ℝ)=l := by
      dsimp [lq]
      push_cast
      exact (div_eq_iff hp').mpr hi0
    have he := congrArg (weightedInner (castQ f)) hi
    rw [weightedInner_add_right,weightedInner_smul_right,weightedInner_smul_right,
      weightedInner_self,castQ_inner,castQ_inner,castQ_norm] at he
    have hk : (kq : ℝ)=k := by
      dsimp [kq]
      push_cast
      rw [hl]
      apply (div_eq_iff hn').mpr
      linarith [he]
    refine ⟨lq,kq,castQ_injective ?_⟩
    rw [castQ_add,castQ_smul,castQ_smul,hl,hk]
    exact hi
  · rintro ⟨l,k,rfl⟩
    exact ⟨l,k,by rw [castQ_add,castQ_smul,castQ_smul]⟩

/-- All rational ordered pairs are exhausted by the explicit rational plane
and the actual forced output; equality is tested on every real input. -/
theorem actual_slice_pairs_iff (b a i j : VecQ) (hb : SliceOuter b) (h4 : b 4≠0)
    (hs : ScalarSymmetric (admissionOperator b a true true true)) (hf : FieldUnit a)
    (hi : i≠0) :
    (∀ v : VecR, (normSq (castQ i))⁻¹ • star (castQ j) (star (castQ i) v)=
      admissionOperator (castQ b) (castQ a) true true true v) ↔
      j=admissionOperator b a true true true (octConj i) ∧
      ∃ l k : ℚ, i=l • octConj (sliceP b a)+k • sliceF b a := by
  obtain ⟨hq,hN⟩ := admitted_norm_pos b a hb h4 hs hf
  have hr : ((normSq b*sliceN b a : ℚ) : ℝ)⁻¹≠0 := by
    apply inv_ne_zero
    exact_mod_cast mul_ne_zero (ne_of_gt hq) (ne_of_gt hN)
  simp only [actual_slice_ordered_product b a hb h4 hs hf]
  rw [V144.scaled_product_pair_iff _ _ _ _ _ hr
    (admitted_gram_pos b a hb h4 hs hf) (castQ_ne_zero i hi)]
  have hout : ((normSq b*sliceN b a : ℚ) : ℝ)⁻¹ •
      star (castQ (sliceP b a)) (star (castQ (sliceF b a)) (octConj (castQ i)))=
      castQ (admissionOperator b a true true true (octConj i)) := by
    rw [← actual_slice_ordered_product b a hb h4 hs hf,
      octConj_castQ,admissionOperator_castQ]
  rw [hout,castQ_injective.eq_iff,octConj_castQ]
  rw [rational_plane_iff (octConj (sliceP b a)) (sliceF b a) i
    (by simpa [octConj,sliceP_zero] using neg_ne_zero.mpr (ne_of_gt hN))
    (sliceF_zero b a) (by rw [sliceF_norm]; exact ne_of_gt hN)]

/-- The actual operator preserves physical norm, with the normalization checked
against the explicit ordered factors. -/
theorem actual_slice_operator_norm (b a : VecQ) (hb : SliceOuter b) (h4 : b 4≠0)
    (hs : ScalarSymmetric (admissionOperator b a true true true)) (hf : FieldUnit a)
    (v : VecR) :
    normSq (admissionOperator (castQ b) (castQ a) true true true v)=normSq v := by
  obtain ⟨ha,hc,hu,hw,_,hn⟩ := slice_unit_constraints b a hb h4 hs hf
  obtain ⟨hq,hN⟩ := admitted_norm_pos b a hb h4 hs hf
  rw [actual_slice_ordered_product b a hb h4 hs hf]
  apply V144.scaled_product_norm
  rw [castQ_norm,castQ_norm,sliceP_norm b a hb ha hc hu hw,sliceF_norm,hn]
  have hq' : ((normSq b : ℚ) : ℝ)≠0 := by exact_mod_cast ne_of_gt hq
  have hN' : ((sliceN b a : ℚ) : ℝ)≠0 := by exact_mod_cast ne_of_gt hN
  push_cast
  field_simp [hq',hN']

/-- Every represented rational pair, not only the explicit witness, has equal
positive physical norms. -/
theorem actual_slice_pair_norm (b a i j : VecQ) (hb : SliceOuter b) (h4 : b 4≠0)
    (hs : ScalarSymmetric (admissionOperator b a true true true)) (hf : FieldUnit a)
    (hi : i≠0)
    (hr : ∀ v : VecR, (normSq (castQ i))⁻¹ • star (castQ j) (star (castQ i) v)=
      admissionOperator (castQ b) (castQ a) true true true v) :
    normSq j=normSq i ∧ 0<normSq i := by
  have hj := ((actual_slice_pairs_iff b a i j hb h4 hs hf hi).mp hr).1
  have he := actual_slice_operator_norm b a hb h4 hs hf (octConj (castQ i))
  rw [octConj_castQ,admissionOperator_castQ,← hj,castQ_norm,castQ_norm,normSq_octConj] at he
  refine ⟨by exact_mod_cast he,?_⟩
  have hp := normSq_pos (castQ i) (castQ_ne_zero i hi)
  rw [castQ_norm] at hp
  exact_mod_cast hp

/-- The scalar branches, including both signs of the identity, are impossible
on this rational identity slice. -/
theorem actual_slice_not_scalar (b a : VecQ) (hb : SliceOuter b) (h4 : b 4≠0)
    (hs : ScalarSymmetric (admissionOperator b a true true true)) (hf : FieldUnit a)
    (c : ℝ) :
    ¬(∀ v : VecR, admissionOperator (castQ b) (castQ a) true true true v=c • v) := by
  intro he
  obtain ⟨ha,hc,hu,hw,_,_⟩ := slice_unit_constraints b a hb h4 hs hf
  obtain ⟨hq,hN⟩ := admitted_norm_pos b a hb h4 hs hf
  have hp : admissionOperator b a true true true (octConj (sliceF b a))=
      (normSq b)⁻¹ • sliceP b a := by
    rw [admissionOperator_identity,sliceP_forced b a hb ha hc hu hw]
  have hh := he (castQ (octConj (sliceF b a)))
  rw [admissionOperator_castQ,hp,castQ_smul] at hh
  have hzero := congrFun hh 0
  have hz : ((normSq b : ℚ) : ℝ)⁻¹*(-((sliceN b a : ℚ) : ℝ))=0 := by
    simpa [castQ,octConj,sliceF_zero,sliceP_zero] using hzero
  have hq' : ((normSq b : ℚ) : ℝ)≠0 := by exact_mod_cast ne_of_gt hq
  have hN' : ((sliceN b a : ℚ) : ℝ)≠0 := by exact_mod_cast ne_of_gt hN
  exact (mul_ne_zero (inv_ne_zero hq') (neg_ne_zero.mpr hN')) hz

end DesertOctavian.V157
