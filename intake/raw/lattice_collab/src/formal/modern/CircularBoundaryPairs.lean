import CircularBoundaryOperators

namespace DesertOctavian.V144
open V133 V134 V138 V143

/-- A literal scaled ordered product, used only after an actual operator identity. -/
noncomputable def scaledProduct (r : ℝ) (p q : VecR) : VecR →ₗ[ℝ] VecR where
  toFun := fun v => r • star p (star q v)
  map_add' := by
    intro v z
    simp only [star_add_right,smul_add]
  map_smul' := by
    intro c v
    simp only [star_smul_right,RingHom.id_apply]
    exact smul_comm r c _

/-- The defect/Gram law exhausts the represented plane, not only a constructed family. -/
theorem scaled_product_pair_iff (r : ℝ) (p q i j : VecR)
    (hr : r≠0) (hgram : 0 < gram2 p (octConj q)) (hi : i≠0) :
    (∀ v, (normSq i)⁻¹ • star j (star i v)=r • star p (star q v)) ↔
      j=r • star p (star q (octConj i)) ∧
      ∃ l k : ℝ, i=l • octConj p + k • q := by
  have hinput : (∀ v, (normSq i)⁻¹ •
      star (scaledProduct r p q (octConj i)) (star i v)=scaledProduct r p q v) ↔
      ∃ l k : ℝ, i=l • octConj p+k • q := by
    rw [normalized_representation_iff _ i hi]
    have he : (∀ v, scaledProduct r p q (star (octConj i) v)=
        star (scaledProduct r p q (octConj i)) v) ↔
        (∀ v, star p (star q (star (octConj i) v))=
          star (star p (star q (octConj i))) v) := by
      change (∀ v, r • star p (star q (star (octConj i) v))=
        star (r • star p (star q (octConj i))) v) ↔ _
      simp only [star_smul_left]
      constructor
      · intro hh v
        exact (smul_right_injective _ hr) (hh v)
      · intro hh v
        rw [hh v]
    rw [he]
    have hf := factorization_iff_plane p (octConj q) (octConj i) hgram
    simp only [octConj_involutive] at hf
    rw [hf]
    constructor
    · rintro ⟨l,k,hik⟩
      have hh := congrArg octConj hik
      exact ⟨l,k,by simpa only [octConj_combination,octConj_involutive] using hh⟩
    · rintro ⟨l,k,hik⟩
      exact ⟨l,k,by rw [hik,octConj_combination,octConj_involutive]⟩
  constructor
  · intro hh
    have hj := normalized_representation_output (scaledProduct r p q) i j hi hh
    refine ⟨hj,?_⟩
    apply hinput.mp
    simpa only [← hj] using hh
  · rintro ⟨hj,hik⟩
    rw [hj]
    exact hinput.mpr hik

/-- Isometry is an explicit norm identity; it is never inferred from a scalar norm alone. -/
theorem scaled_product_norm (r : ℝ) (p q v : VecR)
    (hu : r^2*normSq p*normSq q=1) :
    normSq (r • star p (star q v))=normSq v := by
  rw [normSq_smul,normSq_star,normSq_star]
  calc
    _ = (r^2*normSq p*normSq q)*normSq v := by ring
    _ = _ := by rw [hu,one_mul]

/-- Every actual full-unit kernel input has labels in its original coefficient field. -/
theorem boundaryS_actual_labels (u t w : ℝ) (a : VecR)
    (hb : t^2=2*(u^2+w^2)) (ha : t≠0)
    (hk : ScalarSymmetric (identityOperator (quaternion 0 u t w) a)) (hu : FieldUnit a) :
    ∃ p0 p1 q0 q1 : ℝ, a=boundaryAS p0 p1 q0 q1 ∧
      (p0^2+6*p1^2)*(q0^2+q1^2)=1 := by
  have he := (identity_s_zero_kernel_iff_real u t w a hb ha).mp hk
  have hu' : FieldUnit (identityBoundaryS (a 0) (a 4) (a 3) (a 7)) := by
    rw [← he]
    exact hu
  obtain ⟨p0,p1,q0,q1,hx,hy,hz,hk',hn⟩ :=
    boundaryS_unit_labels (a 0) (a 4) (a 3) (a 7) hu'
  exact ⟨p0,p1,q0,q1,by simpa only [boundaryAS,hx,hy,hz,hk'] using he,hn⟩

/-- Complete labelled ordered pairs for the literal operator; both directions. -/
theorem boundaryS_pair_iff (u t w p0 p1 q0 q1 : ℝ) (i j : VecR)
    (hb : t^2=2*(u^2+w^2)) (ha : t≠0)
    (hu : (p0^2+6*p1^2)*(q0^2+q1^2)=1) (hi : i≠0) :
    (∀ v, (normSq i)⁻¹ • star j (star i v)=
      identityOperator (quaternion 0 u t w) (boundaryAS p0 p1 q0 q1) v) ↔
    ∃ l k : ℝ,
      i=l • octConj (boundaryPS p0 p1)+k • rightFactor u w q0 q1 ∧
      j=(-t⁻¹) •
        (l • (normSq (boundaryPS p0 p1) • rightFactor u w q0 q1) +
        k • (normSq (rightFactor u w q0 q1) • boundaryPS p0 p1)) := by
  simp only [boundaryS_operator u t w p0 p1 q0 q1 _ hb ha]
  rw [scaled_product_pair_iff (-t⁻¹) (boundaryPS p0 p1)
    (rightFactor u w q0 q1) i j (by simpa using ha)
    (boundaryS_gram u t w p0 p1 q0 q1 hb ha hu) hi]
  constructor
  · rintro ⟨hj,l,k,hik⟩
    refine ⟨l,k,hik,?_⟩
    rw [hj,hik,boundaryS_output]
  · rintro ⟨l,k,hik,hj⟩
    refine ⟨?_,l,k,hik⟩
    rw [hj,hik,boundaryS_output]

/-- Physical norm preservation follows from the exact ordered operator. -/
theorem boundaryS_operator_norm (u t w p0 p1 q0 q1 : ℝ) (v : VecR)
    (hb : t^2=2*(u^2+w^2)) (ha : t≠0)
    (hu : (p0^2+6*p1^2)*(q0^2+q1^2)=1) :
    normSq (identityOperator (quaternion 0 u t w) (boundaryAS p0 p1 q0 q1) v)=normSq v := by
  rw [boundaryS_operator u t w p0 p1 q0 q1 v hb ha]
  exact scaled_product_norm _ _ _ v
    (boundaryS_isometry_factor u t w p0 p1 q0 q1 hb ha hu)

/-- The forced output has exactly the input physical norm, for every represented pair. -/
theorem boundaryS_pair_norm (u t w p0 p1 q0 q1 : ℝ) (i j : VecR)
    (hb : t^2=2*(u^2+w^2)) (ha : t≠0)
    (hu : (p0^2+6*p1^2)*(q0^2+q1^2)=1) (hi : i≠0)
    (hr : ∀ v, (normSq i)⁻¹ • star j (star i v)=
      identityOperator (quaternion 0 u t w) (boundaryAS p0 p1 q0 q1) v) :
    normSq j=normSq i := by
  have hr' : ∀ v, (normSq i)⁻¹ • star j (star i v)=
      (-t⁻¹) • star (boundaryPS p0 p1) (star (rightFactor u w q0 q1) v) := by
    intro v
    rw [hr v,boundaryS_operator u t w p0 p1 q0 q1 v hb ha]
  have hj := (scaled_product_pair_iff (-t⁻¹) (boundaryPS p0 p1)
    (rightFactor u w q0 q1) i j (by simpa using ha)
    (boundaryS_gram u t w p0 p1 q0 q1 hb ha hu) hi).mp hr'
  rw [hj.1,scaled_product_norm _ _ _ _ (boundaryS_isometry_factor u t w p0 p1 q0 q1 hb ha hu),
    normSq_octConj]

/-- Exhaustive actual-input endpoint: one same-field label family covers all real pairs. -/
theorem boundaryS_actual_pairs (u t w : ℝ) (a : VecR)
    (hb : t^2=2*(u^2+w^2)) (ha : t≠0)
    (hk : ScalarSymmetric (identityOperator (quaternion 0 u t w) a)) (hu : FieldUnit a) :
    ∃ p0 p1 q0 q1 : ℝ, a=boundaryAS p0 p1 q0 q1 ∧
      (p0^2+6*p1^2)*(q0^2+q1^2)=1 ∧
      ∀ (i j : VecR), i≠0 →
      ((∀ v, (normSq i)⁻¹ • star j (star i v)=
        identityOperator (quaternion 0 u t w) a v) ↔
      ∃ l k : ℝ,
        i=l • octConj (boundaryPS p0 p1)+k • rightFactor u w q0 q1 ∧
        j=(-t⁻¹) •
          (l • (normSq (boundaryPS p0 p1) • rightFactor u w q0 q1) +
          k • (normSq (rightFactor u w q0 q1) • boundaryPS p0 p1))) := by
  obtain ⟨p0,p1,q0,q1,rfl,hn⟩ := boundaryS_actual_labels u t w a hb ha hk hu
  exact ⟨p0,p1,q0,q1,rfl,hn,fun i j hi =>
    boundaryS_pair_iff u t w p0 p1 q0 q1 i j hb ha hn hi⟩

/-- Every actual full-unit kernel input has labels in its original coefficient field. -/
theorem boundaryT_actual_labels (s u w : ℝ) (a : VecR)
    (hb : s^2=2*(u^2+w^2)) (ha : s≠0)
    (hk : ScalarSymmetric (identityOperator (quaternion s u 0 w) a)) (hu : FieldUnit a) :
    ∃ p0 p1 q0 q1 : ℝ, a=boundaryAT p0 p1 q0 q1 ∧
      (p0^2+3*p1^2)*(q0^2+q1^2)=1 := by
  have he := (identity_t_zero_kernel_iff_real s u w a hb ha).mp hk
  have hu' : FieldUnit (identityBoundaryT (a 0) (a 4) (a 2) (a 6)) := by
    rw [← he]
    exact hu
  obtain ⟨p0,p1,q0,q1,hx,hy,hz,hk',hn⟩ :=
    boundaryT_unit_labels (a 0) (a 4) (a 2) (a 6) hu'
  exact ⟨p0,p1,q0,q1,by simpa only [boundaryAT,hx,hy,hz,hk'] using he,hn⟩

/-- Complete labelled ordered pairs for the literal operator; both directions. -/
theorem boundaryT_pair_iff (s u w p0 p1 q0 q1 : ℝ) (i j : VecR)
    (hb : s^2=2*(u^2+w^2)) (ha : s≠0)
    (hu : (p0^2+3*p1^2)*(q0^2+q1^2)=1) (hi : i≠0) :
    (∀ v, (normSq i)⁻¹ • star j (star i v)=
      identityOperator (quaternion s u 0 w) (boundaryAT p0 p1 q0 q1) v) ↔
    ∃ l k : ℝ,
      i=l • octConj (boundaryPT p0 p1)+k • rightFactor u w q0 q1 ∧
      j=(s⁻¹) •
        (l • (normSq (boundaryPT p0 p1) • rightFactor u w q0 q1) +
        k • (normSq (rightFactor u w q0 q1) • boundaryPT p0 p1)) := by
  simp only [boundaryT_operator s u w p0 p1 q0 q1 _ hb ha]
  rw [scaled_product_pair_iff (s⁻¹) (boundaryPT p0 p1)
    (rightFactor u w q0 q1) i j (by simpa using ha)
    (boundaryT_gram s u w p0 p1 q0 q1 hb ha hu) hi]
  constructor
  · rintro ⟨hj,l,k,hik⟩
    refine ⟨l,k,hik,?_⟩
    rw [hj,hik,boundaryT_output]
  · rintro ⟨l,k,hik,hj⟩
    refine ⟨?_,l,k,hik⟩
    rw [hj,hik,boundaryT_output]

/-- Physical norm preservation follows from the exact ordered operator. -/
theorem boundaryT_operator_norm (s u w p0 p1 q0 q1 : ℝ) (v : VecR)
    (hb : s^2=2*(u^2+w^2)) (ha : s≠0)
    (hu : (p0^2+3*p1^2)*(q0^2+q1^2)=1) :
    normSq (identityOperator (quaternion s u 0 w) (boundaryAT p0 p1 q0 q1) v)=normSq v := by
  rw [boundaryT_operator s u w p0 p1 q0 q1 v hb ha]
  exact scaled_product_norm _ _ _ v
    (boundaryT_isometry_factor s u w p0 p1 q0 q1 hb ha hu)

/-- The forced output has exactly the input physical norm, for every represented pair. -/
theorem boundaryT_pair_norm (s u w p0 p1 q0 q1 : ℝ) (i j : VecR)
    (hb : s^2=2*(u^2+w^2)) (ha : s≠0)
    (hu : (p0^2+3*p1^2)*(q0^2+q1^2)=1) (hi : i≠0)
    (hr : ∀ v, (normSq i)⁻¹ • star j (star i v)=
      identityOperator (quaternion s u 0 w) (boundaryAT p0 p1 q0 q1) v) :
    normSq j=normSq i := by
  have hr' : ∀ v, (normSq i)⁻¹ • star j (star i v)=
      (s⁻¹) • star (boundaryPT p0 p1) (star (rightFactor u w q0 q1) v) := by
    intro v
    rw [hr v,boundaryT_operator s u w p0 p1 q0 q1 v hb ha]
  have hj := (scaled_product_pair_iff (s⁻¹) (boundaryPT p0 p1)
    (rightFactor u w q0 q1) i j (by simpa using ha)
    (boundaryT_gram s u w p0 p1 q0 q1 hb ha hu) hi).mp hr'
  rw [hj.1,scaled_product_norm _ _ _ _ (boundaryT_isometry_factor s u w p0 p1 q0 q1 hb ha hu),
    normSq_octConj]

/-- Exhaustive actual-input endpoint: one same-field label family covers all real pairs. -/
theorem boundaryT_actual_pairs (s u w : ℝ) (a : VecR)
    (hb : s^2=2*(u^2+w^2)) (ha : s≠0)
    (hk : ScalarSymmetric (identityOperator (quaternion s u 0 w) a)) (hu : FieldUnit a) :
    ∃ p0 p1 q0 q1 : ℝ, a=boundaryAT p0 p1 q0 q1 ∧
      (p0^2+3*p1^2)*(q0^2+q1^2)=1 ∧
      ∀ (i j : VecR), i≠0 →
      ((∀ v, (normSq i)⁻¹ • star j (star i v)=
        identityOperator (quaternion s u 0 w) a v) ↔
      ∃ l k : ℝ,
        i=l • octConj (boundaryPT p0 p1)+k • rightFactor u w q0 q1 ∧
        j=(s⁻¹) •
          (l • (normSq (boundaryPT p0 p1) • rightFactor u w q0 q1) +
          k • (normSq (rightFactor u w q0 q1) • boundaryPT p0 p1))) := by
  obtain ⟨p0,p1,q0,q1,rfl,hn⟩ := boundaryT_actual_labels s u w a hb ha hk hu
  exact ⟨p0,p1,q0,q1,rfl,hn,fun i j hi =>
    boundaryT_pair_iff s u w p0 p1 q0 q1 i j hb ha hn hi⟩

/-- No scalar-operator exception: its zeroth output is zero but it is an isometry. -/
theorem boundaryS_not_scalar (u t w p0 p1 q0 q1 : ℝ)
    (hb : t^2=2*(u^2+w^2)) (ha : t≠0)
    (hu : (p0^2+6*p1^2)*(q0^2+q1^2)=1) :
    ¬∃ c : ℝ, ∀ v, identityOperator (quaternion 0 u t w)
      (boundaryAS p0 p1 q0 q1) v=c • v := by
  rintro ⟨c,hc⟩
  let e : VecR := ![1,0,0,0,0,0,0,0]
  have hz := congrFun (hc e) 0
  rw [boundaryS_operator u t w p0 p1 q0 q1 e hb ha] at hz
  have hc0 : c=0 := by
    simpa [e,boundaryPS,rightFactor,star] using hz.symm
  have hn := boundaryS_operator_norm u t w p0 p1 q0 q1 e hb ha hu
  rw [hc e,hc0,zero_smul] at hn
  simp only [e,normSq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Pi.zero_apply] at hn
  norm_num at hn

/-- No scalar-operator exception: its zeroth output is zero but it is an isometry. -/
theorem boundaryT_not_scalar (s u w p0 p1 q0 q1 : ℝ)
    (hb : s^2=2*(u^2+w^2)) (ha : s≠0)
    (hu : (p0^2+3*p1^2)*(q0^2+q1^2)=1) :
    ¬∃ c : ℝ, ∀ v, identityOperator (quaternion s u 0 w)
      (boundaryAT p0 p1 q0 q1) v=c • v := by
  rintro ⟨c,hc⟩
  let e : VecR := ![1,0,0,0,0,0,0,0]
  have hz := congrFun (hc e) 0
  rw [boundaryT_operator s u w p0 p1 q0 q1 e hb ha] at hz
  have hc0 : c=0 := by
    simpa [e,boundaryPT,rightFactor,star] using hz.symm
  have hn := boundaryT_operator_norm s u w p0 p1 q0 q1 e hb ha hu
  rw [hc e,hc0,zero_smul] at hn
  simp only [e,normSq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Pi.zero_apply] at hn
  norm_num at hn

end DesertOctavian.V144
