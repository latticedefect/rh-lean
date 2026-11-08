import IdentityPrimitiveLattice
import CircularBoundaryPairs

namespace DesertOctavian.V145
open V133 V144

/-- Exact identification with the V144 S factor, including conjugation. -/
theorem primitivePS_conj (A C : ℤ) :
    octConj (primitivePS A C)=boundaryPS (A:ℝ) (-(C:ℝ)) := by
  funext n
  fin_cases n <;> simp [primitivePS,identitySSlice,octConj,boundaryPS]

/-- Exact identification with the V144 T factor, including both half coordinates. -/
theorem primitivePT_conj (A C : ℤ) :
    octConj (primitivePT A C)=boundaryPT ((A:ℝ)/2-(C:ℝ)) ((A:ℝ)/2) := by
  funext n
  fin_cases n <;> simp [primitivePT,identityTSlice,octConj,boundaryPT]

theorem primitiveQ_rightFactor (B D : ℤ) :
    primitiveQ B D=V134.rightFactor ((B:ℝ)/2) ((D:ℝ)-(B:ℝ)/2) 1 0 := by
  funext n
  fin_cases n <;> simp [primitiveQ,identitySSlice,V134.rightFactor]

/-- The full forced S output, prior to any rational ratio normalization. -/
theorem s_primitive_output (A C B D : ℤ) (l k : ℝ) :
    star (octConj (primitivePS A C)) (star (primitiveQ B D)
      (octConj (l • primitivePS A C+k • primitiveQ B D))) =
      l • ((sPNorm A C:ℝ) • primitiveQ B D)+
      k • ((qNorm B D:ℝ) • octConj (primitivePS A C)) := by
  have h := boundaryS_output ((B:ℝ)/2) ((D:ℝ)-(B:ℝ)/2)
    (A:ℝ) (-(C:ℝ)) 1 0 l k
  rw [← primitivePS_conj,← primitiveQ_rightFactor,octConj_involutive,
    normSq_octConj,primitivePS_norm,primitiveQ_norm] at h
  exact h

/-- The full forced T output, prior to any rational ratio normalization. -/
theorem t_primitive_output (A C B D : ℤ) (l k : ℝ) :
    star (octConj (primitivePT A C)) (star (primitiveQ B D)
      (octConj (l • primitivePT A C+k • primitiveQ B D))) =
      l • ((tPNorm A C:ℝ) • primitiveQ B D)+
      k • ((qNorm B D:ℝ) • octConj (primitivePT A C)) := by
  have h := boundaryT_output ((B:ℝ)/2) ((D:ℝ)-(B:ℝ)/2)
    ((A:ℝ)/2-(C:ℝ)) ((A:ℝ)/2) 1 0 l k
  rw [← primitivePT_conj,← primitiveQ_rightFactor,octConj_involutive,
    normSq_octConj,primitivePT_norm,primitiveQ_norm] at h
  exact h

theorem s_primitive_gram (A C B D : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1) :
    0 < gram2 (octConj (primitivePS A C)) (octConj (primitiveQ B D)) := by
  have ho : weightedInner (octConj (primitivePS A C))
      (octConj (primitiveQ B D))=0 := by
    simp [weightedInner,primitivePS,primitiveQ,identitySSlice,octConj]
  rw [gram2,ho,normSq_octConj,normSq_octConj,primitivePS_norm,primitiveQ_norm]
  simpa using mul_pos (show (0:ℝ)<sPNorm A C by exact_mod_cast sPNorm_positive A C hAC)
    (show (0:ℝ)<qNorm B D by exact_mod_cast qNorm_positive B D hBD)

theorem t_primitive_gram (A C B D : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1) :
    0 < gram2 (octConj (primitivePT A C)) (octConj (primitiveQ B D)) := by
  have ho : weightedInner (octConj (primitivePT A C))
      (octConj (primitiveQ B D))=0 := by
    simp [weightedInner,primitivePT,primitiveQ,identitySSlice,identityTSlice,octConj]
  rw [gram2,ho,normSq_octConj,normSq_octConj,primitivePT_norm,primitiveQ_norm]
  simpa using mul_pos (show (0:ℝ)<tPNorm A C by exact_mod_cast tPNorm_positive A C hAC)
    (show (0:ℝ)<qNorm B D by exact_mod_cast qNorm_positive B D hBD)

private theorem normalized_swap_coefficients (F G c : ℝ) (N d : ℤ)
    (hu : c^2*F*G=1) (hr : c*F=(N:ℝ)/d) (hN : N≠0) (hd : 0<d) :
    c*G=(d:ℝ)/N := by
  have hN' : (N:ℝ)≠0 := by exact_mod_cast hN
  have hd' : (d:ℝ)≠0 := by exact_mod_cast ne_of_gt hd
  apply (eq_div_iff hN').mpr
  have hr' : c*F*(d:ℝ)=(N:ℝ) := (eq_div_iff hd').mp hr
  rw [← hr']
  calc
    _ = (c^2*F*G)*(d:ℝ) := by ring
    _ = _ := by rw [hu,one_mul]

/-- Exhaustive all-real S pairs with the literal signed forced output. -/
theorem s_primitive_pair_iff (A C B D : ℤ) (c : ℝ) (N d : ℤ) (i j : VecR)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hu : c^2*(sPNorm A C:ℝ)*(qNorm B D:ℝ)=1)
    (hr : c*(sPNorm A C:ℝ)=(N:ℝ)/d) (hN : N≠0) (hd : 0<d) (hi : i≠0) :
    (∀ v, (normSq i)⁻¹ • star j (star i v)=
      c • star (octConj (primitivePS A C)) (star (primitiveQ B D) v)) ↔
      ∃ l k : ℝ, i=l • primitivePS A C+k • primitiveQ B D ∧
        j=((d:ℝ)*k/N) • octConj (primitivePS A C)+
          ((N:ℝ)*l/d) • primitiveQ B D := by
  have hc : c≠0 := by intro hz; simp [hz] at hu
  have hG := normalized_swap_coefficients _ _ c N d hu hr hN hd
  have hout (l k : ℝ) : c • star (octConj (primitivePS A C))
      (star (primitiveQ B D) (octConj (l • primitivePS A C+k • primitiveQ B D)))=
      ((d:ℝ)*k/N) • octConj (primitivePS A C)+((N:ℝ)*l/d) • primitiveQ B D := by
    rw [s_primitive_output,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
    have heF : c*l*(sPNorm A C:ℝ)=(N:ℝ)*l/d := by
      calc _ = (c*(sPNorm A C:ℝ))*l := by ring
           _ = _ := by rw [hr]; ring
    have heG : c*k*(qNorm B D:ℝ)=(d:ℝ)*k/N := by
      calc _ = (c*(qNorm B D:ℝ))*k := by ring
           _ = _ := by rw [hG]; ring
    rw [heF,heG,add_comm]
  rw [scaled_product_pair_iff c _ _ i j hc (s_primitive_gram A C B D hAC hBD) hi]
  simp only [octConj_involutive]
  constructor
  · rintro ⟨hj,l,k,hik⟩
    exact ⟨l,k,hik,by rw [hj,hik,hout]⟩
  · rintro ⟨l,k,hik,hj⟩
    exact ⟨by rw [hj,hik,hout],l,k,hik⟩

/-- Exhaustive all-real T pairs; the P reflection and signed N are retained. -/
theorem t_primitive_pair_iff (A C B D : ℤ) (c : ℝ) (N d : ℤ) (i j : VecR)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hu : c^2*(tPNorm A C:ℝ)*(qNorm B D:ℝ)=1)
    (hr : c*(tPNorm A C:ℝ)=(N:ℝ)/d) (hN : N≠0) (hd : 0<d) (hi : i≠0) :
    (∀ v, (normSq i)⁻¹ • star j (star i v)=
      c • star (octConj (primitivePT A C)) (star (primitiveQ B D) v)) ↔
      ∃ l k : ℝ, i=l • primitivePT A C+k • primitiveQ B D ∧
        j=((d:ℝ)*k/N) • octConj (primitivePT A C)+
          ((N:ℝ)*l/d) • primitiveQ B D := by
  have hc : c≠0 := by intro hz; simp [hz] at hu
  have hG := normalized_swap_coefficients _ _ c N d hu hr hN hd
  have hout (l k : ℝ) : c • star (octConj (primitivePT A C))
      (star (primitiveQ B D) (octConj (l • primitivePT A C+k • primitiveQ B D)))=
      ((d:ℝ)*k/N) • octConj (primitivePT A C)+((N:ℝ)*l/d) • primitiveQ B D := by
    rw [t_primitive_output,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
    have heF : c*l*(tPNorm A C:ℝ)=(N:ℝ)*l/d := by
      calc _ = (c*(tPNorm A C:ℝ))*l := by ring
           _ = _ := by rw [hr]; ring
    have heG : c*k*(qNorm B D:ℝ)=(d:ℝ)*k/N := by
      calc _ = (c*(qNorm B D:ℝ))*k := by ring
           _ = _ := by rw [hG]; ring
    rw [heF,heG,add_comm]
  rw [scaled_product_pair_iff c _ _ i j hc (t_primitive_gram A C B D hAC hBD) hi]
  simp only [octConj_involutive]
  constructor
  · rintro ⟨hj,l,k,hik⟩
    exact ⟨l,k,hik,by rw [hj,hik,hout]⟩
  · rintro ⟨l,k,hik,hj⟩
    exact ⟨by rw [hj,hik,hout],l,k,hik⟩

/-- The normalized S ordered operator preserves the physical quadratic norm. -/
theorem s_primitive_operator_norm (A C B D : ℤ) (c : ℝ) (v : VecR)
    (hu : c^2*(sPNorm A C:ℝ)*(qNorm B D:ℝ)=1) :
    normSq (c • star (octConj (primitivePS A C)) (star (primitiveQ B D) v))=
      normSq v := by
  apply scaled_product_norm
  simpa only [normSq_octConj,primitivePS_norm,primitiveQ_norm] using hu

/-- The normalized T ordered operator preserves the physical quadratic norm. -/
theorem t_primitive_operator_norm (A C B D : ℤ) (c : ℝ) (v : VecR)
    (hu : c^2*(tPNorm A C:ℝ)*(qNorm B D:ℝ)=1) :
    normSq (c • star (octConj (primitivePT A C)) (star (primitiveQ B D) v))=
      normSq v := by
  apply scaled_product_norm
  simpa only [normSq_octConj,primitivePT_norm,primitiveQ_norm] using hu

/-- Every represented S pair has equal physical norms, including all signs. -/
theorem s_primitive_pair_norm (A C B D : ℤ) (c : ℝ) (i j : VecR)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hu : c^2*(sPNorm A C:ℝ)*(qNorm B D:ℝ)=1) (hi : i≠0)
    (hr : ∀ v, (normSq i)⁻¹ • star j (star i v)=
      c • star (octConj (primitivePS A C)) (star (primitiveQ B D) v)) :
    normSq j=normSq i := by
  have hc : c≠0 := by intro hz; simp [hz] at hu
  have hj := (scaled_product_pair_iff c _ _ i j hc
    (s_primitive_gram A C B D hAC hBD) hi).mp hr
  rw [hj.1,s_primitive_operator_norm A C B D c _ hu,normSq_octConj]

/-- Every represented T pair has equal physical norms, including all signs. -/
theorem t_primitive_pair_norm (A C B D : ℤ) (c : ℝ) (i j : VecR)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hu : c^2*(tPNorm A C:ℝ)*(qNorm B D:ℝ)=1) (hi : i≠0)
    (hr : ∀ v, (normSq i)⁻¹ • star j (star i v)=
      c • star (octConj (primitivePT A C)) (star (primitiveQ B D) v)) :
    normSq j=normSq i := by
  have hc : c≠0 := by intro hz; simp [hz] at hu
  have hj := (scaled_product_pair_iff c _ _ i j hc
    (t_primitive_gram A C B D hAC hBD) hi).mp hr
  rw [hj.1,t_primitive_operator_norm A C B D c _ hu,normSq_octConj]

private theorem orthogonal_plane_eq_zero_iff (P Q : VecR) (F G : ℝ)
    (hF : 0<F) (hG : 0<G)
    (hn : ∀ l k : ℝ, normSq (l • P+k • Q)=l^2*F+k^2*G) (l k : ℝ) :
    l • P+k • Q=0 ↔ l=0 ∧ k=0 := by
  constructor
  · intro hz
    have hh := (normSq_eq_zero_iff _).mpr hz
    rw [hn] at hh
    have hlf : 0≤l^2*F := mul_nonneg (sq_nonneg l) (le_of_lt hF)
    have hkg : 0≤k^2*G := mul_nonneg (sq_nonneg k) (le_of_lt hG)
    have hl : l^2*F=0 := by linarith
    have hk : k^2*G=0 := by linarith
    exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hl).resolve_right (ne_of_gt hF)),
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hk).resolve_right (ne_of_gt hG))⟩
  · rintro ⟨rfl,rfl⟩
    simp

theorem s_primitive_plane_eq_zero_iff (A C B D : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1) (l k : ℝ) :
    l • primitivePS A C+k • primitiveQ B D=0 ↔ l=0 ∧ k=0 :=
  orthogonal_plane_eq_zero_iff _ _ _ _
    (by exact_mod_cast sPNorm_positive A C hAC)
    (by exact_mod_cast qNorm_positive B D hBD)
    (s_primitive_plane_norm A C B D) l k

theorem t_primitive_plane_eq_zero_iff (A C B D : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1) (l k : ℝ) :
    l • primitivePT A C+k • primitiveQ B D=0 ↔ l=0 ∧ k=0 :=
  orthogonal_plane_eq_zero_iff _ _ _ _
    (by exact_mod_cast tPNorm_positive A C hAC)
    (by exact_mod_cast qNorm_positive B D hBD)
    (t_primitive_plane_norm A C B D) l k

theorem s_primitive_plane_ne_zero_iff (A C B D : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1) (l k : ℝ) :
    l • primitivePS A C+k • primitiveQ B D≠0 ↔ l≠0 ∨ k≠0 := by
  rw [ne_eq,s_primitive_plane_eq_zero_iff A C B D hAC hBD]
  tauto

theorem t_primitive_plane_ne_zero_iff (A C B D : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1) (l k : ℝ) :
    l • primitivePT A C+k • primitiveQ B D≠0 ↔ l≠0 ∨ k≠0 := by
  rw [ne_eq,t_primitive_plane_eq_zero_iff A C B D hAC hBD]
  tauto

private theorem plane_difference (P Q : VecR) (l k l' k' : ℝ) :
    (l-l') • P+(k-k') • Q=(l • P+k • Q)-(l' • P+k' • Q) := by
  funext n
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Real coordinates are unique before any integrality or mesh condition. -/
theorem s_primitive_plane_labels_unique (A C B D : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1) (l k l' k' : ℝ)
    (he : l • primitivePS A C+k • primitiveQ B D=
      l' • primitivePS A C+k' • primitiveQ B D) : l=l' ∧ k=k' := by
  have hz : (l-l') • primitivePS A C+(k-k') • primitiveQ B D=0 := by
    rw [plane_difference,he,sub_self]
  have hh := (s_primitive_plane_eq_zero_iff A C B D hAC hBD _ _).mp hz
  exact ⟨sub_eq_zero.mp hh.1,sub_eq_zero.mp hh.2⟩

/-- Real coordinates are unique before any integrality or mesh condition. -/
theorem t_primitive_plane_labels_unique (A C B D : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1) (l k l' k' : ℝ)
    (he : l • primitivePT A C+k • primitiveQ B D=
      l' • primitivePT A C+k' • primitiveQ B D) : l=l' ∧ k=k' := by
  have hz : (l-l') • primitivePT A C+(k-k') • primitiveQ B D=0 := by
    rw [plane_difference,he,sub_self]
  have hh := (t_primitive_plane_eq_zero_iff A C B D hAC hBD _ _).mp hz
  exact ⟨sub_eq_zero.mp hh.1,sub_eq_zero.mp hh.2⟩

end DesertOctavian.V145
