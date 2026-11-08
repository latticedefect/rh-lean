import CircularTransport
import FullReturn
import BoundaryReturn

namespace DesertOctavian.V143
open V134 V135 V136 V138 V142

private theorem outer_ne_of_s (s u t w : ℝ) (hs : s≠0) :
    quaternion s u t w ≠ 0 := by
  intro he
  have hh := congrFun he 0
  exact hs (by simpa [quaternion] using hh)

/-- Every actual generic multiplier is admitted to the already proved full4
plane. The two circle labels are negated because the literal operator is negative. -/
theorem identity_pair_iff (s u t w : ℝ) (a i j : VecR)
    (hb : s^2+t^2=2*(u^2+w^2)) (hs : s≠0) (ht : t≠0)
    (hscalar : ScalarSymmetric (identityOperator (quaternion s u t w) a))
    (hunit : FieldUnit a) (hi : i≠0) :
    (∀ v, (normSq i)⁻¹ • star j (star i v)=identityOperator (quaternion s u t w) a v) ↔
      ∃ l k : ℝ, i=inFactor s u t w (-a 0) (-a 4) l k ∧
        j=outFactor s u t w (-a 0) (-a 4) l k := by
  have ha := (identity_scalar_iff_circle s u t w a hb hs ht).mp hscalar
  have hu : FieldUnit (circle (a 0) (a 4)) := ha ▸ hunit
  have hc : (-a 0)^2+(-a 4)^2=1 := by
    simpa only [neg_sq] using (fieldUnit_circle_iff (a 0) (a 4)).mp hu
  have hb0 := outer_ne_of_s s u t w hs
  have hop (v : VecR) : identityOperator (quaternion s u t w) a v =
      normalizedOuter (quaternion s u t w) (-a 0) (-a 4) v := by
    calc
      _ = identityOperator (quaternion s u t w) (circle (a 0) (a 4)) v :=
        congrArg (fun z => identityOperator (quaternion s u t w) z v) ha
      _ = _ := identity_circle_apply _ v (a 0) (a 4)
  simp only [hop]
  constructor
  · intro hr
    have hj := normalized_representation_output
      (normalizedOuter (quaternion s u t w) (-a 0) (-a 4)) i j hi hr
    have hr' : ∀ v, (normSq i)⁻¹ •
        star (normalizedOuter (quaternion s u t w) (-a 0) (-a 4) (octConj i))
          (star i v)=normalizedOuter (quaternion s u t w) (-a 0) (-a 4) v := by
      simpa only [← hj] using hr
    obtain ⟨l,k,hl⟩ := (represented_iff_inFactor s u t w (-a 0) (-a 4) i hb0 hb hc hi).mp hr'
    refine ⟨l,k,hl,?_⟩
    rw [hl,forced_output_swap s u t w (-a 0) (-a 4) l k hb0 hb hc] at hj
    exact hj
  · rintro ⟨l,k,rfl,rfl⟩
    exact swap_operator s u t w (-a 0) (-a 4) l k hb0 hb hc hi

/-- The rational circle equation is derived from the actual full field unit. -/
theorem identity_integer_circle (s u t w : ℝ) (a : VecR) (P Q D : ℤ)
    (hb : s^2+t^2=2*(u^2+w^2)) (hs : s≠0) (ht : t≠0) (hD : D≠0)
    (hscalar : ScalarSymmetric (identityOperator (quaternion s u t w) a))
    (hunit : FieldUnit a) (hP : a 0=(P:ℝ)/D) (hQ : a 4=(Q:ℝ)/D) :
    P^2+Q^2=D^2 := by
  have ha := (identity_scalar_iff_circle s u t w a hb hs ht).mp hscalar
  have hu : FieldUnit (circle (a 0) (a 4)) := ha ▸ hunit
  have hc := (fieldUnit_circle_iff (a 0) (a 4)).mp hu
  rw [hP,hQ] at hc
  have hDr : (D:ℝ)≠0 := by exact_mod_cast hD
  field_simp at hc
  exact_mod_cast hc

/-- Every represented ordered pair has equal physical norms. -/
theorem identity_pair_norm (s u t w : ℝ) (a i j : VecR)
    (hb : s^2+t^2=2*(u^2+w^2)) (hs : s≠0) (ht : t≠0)
    (hscalar : ScalarSymmetric (identityOperator (quaternion s u t w) a))
    (hunit : FieldUnit a) (hi : i≠0)
    (hr : ∀ v, (normSq i)⁻¹ • star j (star i v)=identityOperator (quaternion s u t w) a v) :
    normSq j=normSq i := by
  have ha := (identity_scalar_iff_circle s u t w a hb hs ht).mp hscalar
  have hu : FieldUnit (circle (a 0) (a 4)) := ha ▸ hunit
  have hc : (-a 0)^2+(-a 4)^2=1 := by
    simpa only [neg_sq] using (fieldUnit_circle_iff (a 0) (a 4)).mp hu
  obtain ⟨l,k,rfl,rfl⟩ := (identity_pair_iff s u t w a i j hb hs ht hscalar hunit hi).mp hr
  exact swap_norm s u t w (-a 0) (-a 4) l k (outer_ne_of_s s u t w hs) hb hc

/-- Complete original-lattice mesh for an arbitrary admissible multiplier whose
surviving rational coordinates are P/D,Q/D. Integer s,t,A,B describe the full
original quaternion lattice, including half-integral u,w. -/
theorem identity_lattice_mesh_iff (s t A B P Q D : ℤ) (a i j : VecR)
    (hD : D≠0) (hs : s≠0) (ht : t≠0)
    (hbal : 2*(s^2+t^2)=A^2+(2*B-A)^2)
    (hscalar : ScalarSymmetric
      (identityOperator (quaternion (s:ℝ) ((A:ℝ)/2) t ((B:ℝ)-(A:ℝ)/2)) a))
    (hunit : FieldUnit a) (hP : a 0=(P:ℝ)/D) (hQ : a 4=(Q:ℝ)/D) (hi : i≠0) :
    ((∀ v, (normSq i)⁻¹ • star j (star i v)=
      identityOperator (quaternion (s:ℝ) ((A:ℝ)/2) t ((B:ℝ)-(A:ℝ)/2)) a v) ∧
      InOriginalLattice i ∧ InOriginalLattice j) ↔
    ∃ m n : ℤ,
      i=inFactor (s:ℝ) ((A:ℝ)/2) t ((B:ℝ)-(A:ℝ)/2) (((-P:ℤ):ℝ)/D) (((-Q:ℤ):ℝ)/D)
        (((D:ℝ)/returnContent s t A B (-P) (-Q) D)*m)
        (((D:ℝ)/returnContent s t A B (-P) (-Q) D)*n) ∧
      j=outFactor (s:ℝ) ((A:ℝ)/2) t ((B:ℝ)-(A:ℝ)/2) (((-P:ℤ):ℝ)/D) (((-Q:ℤ):ℝ)/D)
        (((D:ℝ)/returnContent s t A B (-P) (-Q) D)*m)
        (((D:ℝ)/returnContent s t A B (-P) (-Q) D)*n) := by
  have hsr : (s:ℝ)≠0 := by exact_mod_cast hs
  have htr : (t:ℝ)≠0 := by exact_mod_cast ht
  have hbr : 2*((s:ℝ)^2+(t:ℝ)^2)=(A:ℝ)^2+(2*(B:ℝ)-(A:ℝ))^2 := by
    exact_mod_cast hbal
  have hb : (s:ℝ)^2+(t:ℝ)^2=2*(((A:ℝ)/2)^2+((B:ℝ)-(A:ℝ)/2)^2) := by
    nlinarith [hbr]
  have hb0 := outer_ne_of_s (s:ℝ) ((A:ℝ)/2) t ((B:ℝ)-(A:ℝ)/2) hsr
  have hG := balanced_content_ne_zero s t A B (-P) (-Q) D hD hbal hb0
  have hp : -a 0=((-P:ℤ):ℝ)/D := by rw [hP]; simp [neg_div]
  have hq : -a 4=((-Q:ℤ):ℝ)/D := by rw [hQ]; simp [neg_div]
  rw [identity_pair_iff _ _ _ _ a i j hb hsr htr hscalar hunit hi,hp,hq]
  constructor
  · rintro ⟨⟨l,k,rfl,rfl⟩,hil,hjl⟩
    obtain ⟨m,n,hl,hk⟩ := (full_pair_mesh_iff s t A B (-P) (-Q) D l k hD hG).mp ⟨hil,hjl⟩
    exact ⟨m,n,by rw [hl,hk],by rw [hl,hk]⟩
  · rintro ⟨m,n,rfl,rfl⟩
    refine ⟨⟨_,_,rfl,rfl⟩,?_⟩
    exact (full_pair_mesh_iff s t A B (-P) (-Q) D _ _ hD hG).mpr ⟨m,n,rfl,rfl⟩

/-- Exact physical norms on the signed mesh, by the existing complete return law. -/
theorem identity_mesh_norm (s t A B P Q D m n : ℤ) (hD : D≠0)
    (hbal : 2*(s^2+t^2)=A^2+(2*B-A)^2) (hcircle : P^2+Q^2=D^2) :
    normSq (inFactor (s:ℝ) ((A:ℝ)/2) t ((B:ℝ)-(A:ℝ)/2) (((-P:ℤ):ℝ)/D) (((-Q:ℤ):ℝ)/D)
      (((D:ℝ)/returnContent s t A B (-P) (-Q) D)*m)
      (((D:ℝ)/returnContent s t A B (-P) (-Q) D)*n)) =
      ((s:ℝ)^2+(t:ℝ)^2)*((D:ℝ)/returnContent s t A B (-P) (-Q) D)^2*
        ((m:ℝ)^2+(n:ℝ)^2) := by
  exact full_mesh_norm s t A B (-P) (-Q) D m n hD hbal (by simpa using hcircle)

/-- All balanced tau_H pairs transport literally; both vectors and their
original lattice coefficients, signs, physical norms and order are unchanged. -/
theorem circularTau_lattice_return_transport (s u t w : ℝ) (a i j : VecR)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    ((∀ v, (normSq i)⁻¹ • star j (star i v)=circularTauOperator (quaternion s u t w) a v) ∧
      InOriginalLattice i ∧ InOriginalLattice j) ↔
    ((∀ v, (normSq i)⁻¹ • star j (star i v)=
      identityOperator (quaternion (-t) u s w) (-clockField a) v) ∧
      InOriginalLattice i ∧ InOriginalLattice j) := by
  simp only [circularTau_transport s u t w a _ hb]

/-- The same represented pairs imply the same attained minimum, when supplied. -/
theorem circularTau_minimum_transport (s u t w : ℝ) (a : VecR) (M : ℝ)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    V139.IsReturnMinimum (circularTauOperator (quaternion s u t w) a) M ↔
      V139.IsReturnMinimum (identityOperator (quaternion (-t) u s w) (-clockField a)) M := by
  have hop : circularTauOperator (quaternion s u t w) a =
      identityOperator (quaternion (-t) u s w) (-clockField a) := by
    funext v
    exact circularTau_transport s u t w a v hb
  rw [hop]

end DesertOctavian.V143
