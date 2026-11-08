import IdentityPrimitiveLattice
import CircularBoundaryPairs
import BoundaryNormalization

namespace DesertOctavian.V145
open V133 V134 V135 V138 V143 V144

theorem rational_s_axis (p0 p1 : ℚ) (hp : p0≠0 ∨ p1≠0) :
    ∃ A C : ℤ, Int.gcd A C=1 ∧ ∃ r : ℚ, r≠0 ∧
      p0=r*A ∧ p1= -r*C := by
  have hh : p0≠0 ∨ -p1≠0 := by simpa using hp
  obtain ⟨A,C,hAC,r,hr,h0,h1⟩ := V139.rational_primitive_pair p0 (-p1) hh
  exact ⟨A,C,hAC,r,hr,h0,by linarith⟩

theorem rational_t_axis (p0 p1 : ℚ) (hp : p0≠0 ∨ p1≠0) :
    ∃ A C : ℤ, Int.gcd A C=1 ∧ ∃ r : ℚ, r≠0 ∧
      p0=r*((A:ℚ)/2-C) ∧ p1=r*(A:ℚ)/2 := by
  have hh : 2*p1≠0 ∨ p1-p0≠0 := by
    by_contra hh
    push_neg at hh
    rcases hp with hp | hp <;> apply hp <;> linarith
  obtain ⟨A,C,hAC,r,hr,h0,h1⟩ := V139.rational_primitive_pair (2*p1) (p1-p0) hh
  refine ⟨A,C,hAC,r,hr,?_,?_⟩ <;> linarith

theorem rational_q_axis (x y : ℚ) (hq : x≠0 ∨ y≠0) :
    ∃ B D : ℤ, Int.gcd B D=1 ∧ ∃ z : ℚ, z≠0 ∧
      x=z*(B:ℚ)/2 ∧ y=z*((D:ℚ)-(B:ℚ)/2) := by
  have hh : 2*x≠0 ∨ x+y≠0 := by
    by_contra hh
    push_neg at hh
    rcases hq with hq | hq <;> apply hq <;> linarith
  obtain ⟨B,D,hBD,z,hz,h0,h1⟩ := V139.rational_primitive_pair (2*x) (x+y) hh
  refine ⟨B,D,hBD,z,hz,?_,?_⟩ <;> linarith

private theorem right_coordinates_nonzero (u w q0 q1 : ℚ)
    (hU : u^2+w^2≠0) (hq : q0≠0 ∨ q1≠0) :
    u*q0-w*q1≠0 ∨ u*q1+w*q0≠0 := by
  by_contra hh
  push_neg at hh
  have h0 : q0=0 := (mul_eq_zero.mp (show (u^2+w^2)*q0=0 by
    linear_combination u*hh.1+w*hh.2)).resolve_left hU
  have h1 : q1=0 := (mul_eq_zero.mp (show (u^2+w^2)*q1=0 by
    linear_combination (-w)*hh.1+u*hh.2)).resolve_left hU
  rcases hq with hq | hq <;> contradiction

private theorem right_norm_coordinates (u w q0 q1 : ℚ) :
    normSq (rightFactor u w q0 q1) =
      2*(u*q0-w*q1)^2+2*(u*q1+w*q0)^2 := by
  simp only [rightFactor,normSq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

/-- Actual rational data supply primitive axes and a signed reduced ratio;
no lattice condition or minimum is assumed here. -/
theorem actual_s_normalization (u t w : ℚ) (a : Fin 8 → ℚ)
    (hb : t^2=2*(u^2+w^2)) (ha : t≠0)
    (hk : ScalarSymmetric (identityOperator (quaternion 0 u t w) a)) (hu : FieldUnit a) :
    ∃ A C B D N d : ℤ,
      Int.gcd A C=1 ∧ Int.gcd B D=1 ∧ Int.gcd N d=1 ∧ N≠0 ∧ 0<d ∧
      sPNorm A C*d^2=qNorm B D*N^2 ∧ ∃ c : ℝ,
      c^2*(sPNorm A C:ℝ)*(qNorm B D:ℝ)=1 ∧
      (N:ℝ)/d=c*(sPNorm A C:ℝ) ∧
      ∀ v : VecR, identityOperator (castQ (quaternion 0 u t w)) (castQ a) v =
        c • star (octConj (primitivePS A C)) (star (primitiveQ B D) v) := by
  have hU : u^2+w^2≠0 := by
    intro hz
    rw [hz,mul_zero] at hb
    exact ha (sq_eq_zero_iff.mp hb)
  have he := (identity_s_zero_kernel_iff u t w a hb ha hU).mp hk
  have hu' : FieldUnit (identityBoundaryS (a 0) (a 4) (a 3) (a 7)) := by rw [← he]; exact hu
  obtain ⟨p0,p1,q0,q1,hx,hy,hz,hw,hn⟩ :=
    boundaryS_unit_labels (a 0) (a 4) (a 3) (a 7) hu'
  have he' : a=boundaryAS p0 p1 q0 q1 := by
    simpa only [boundaryAS,hx,hy,hz,hw] using he
  have hp : p0≠0 ∨ p1≠0 := by
    by_contra hh
    push_neg at hh
    simp [hh.1,hh.2] at hn
  have hq : q0≠0 ∨ q1≠0 := by
    by_contra hh
    push_neg at hh
    simp [hh.1,hh.2] at hn
  obtain ⟨A,C,hAC,r,hr,hp0,hp1⟩ := rational_s_axis p0 p1 hp
  obtain ⟨B,D,hBD,z,hz0,hq0,hq1⟩ :=
    rational_q_axis (u*q0-w*q1) (u*q1+w*q0) (right_coordinates_nonzero u w q0 q1 hU hq)
  let c : ℚ := (-t⁻¹)*r*z
  have hP : normSq (boundaryPS p0 p1)=r^2*(sPNorm A C:ℚ) := by
    rw [boundaryPS_norm,hp0,hp1]
    simp only [sPNorm]
    push_cast
    ring
  have hQ : normSq (rightFactor u w q0 q1)=z^2*(qNorm B D:ℚ) := by
    rw [right_norm_coordinates,hq0,hq1]
    simp only [qNorm]
    push_cast
    ring
  have hc : c^2*(sPNorm A C:ℚ)*(qNorm B D:ℚ)=1 := by
    calc
      _ = (-t⁻¹)^2*(r^2*(sPNorm A C:ℚ))*(z^2*(qNorm B D:ℚ)) := by dsimp [c]; ring
      _ = 1 := by rw [← hP,← hQ]; exact boundaryS_isometry_factor u t w p0 p1 q0 q1 hb ha hn
  obtain ⟨N,d,hNd,hN,hd,hbal,hratio⟩ :=
    V139.rational_reduced_balance (sPNorm A C) (qNorm B D) c (sPNorm_positive A C hAC) hc
  refine ⟨A,C,B,D,N,d,hAC,hBD,hNd,hN,hd,hbal,(c:ℝ),?_,?_,?_⟩
  · exact_mod_cast hc
  · exact_mod_cast hratio
  · intro v
    have hbR : (t:ℝ)^2=2*((u:ℝ)^2+(w:ℝ)^2) := by exact_mod_cast hb
    have haR : (t:ℝ)≠0 := by exact_mod_cast ha
    have hbcast : castQ (quaternion 0 u t w)=quaternion 0 (u:ℝ) (t:ℝ) (w:ℝ) := by
      funext n
      fin_cases n <;> simp [castQ,quaternion]
    have hacast : castQ a=boundaryAS (p0:ℝ) (p1:ℝ) (q0:ℝ) (q1:ℝ) := by
      rw [he']
      funext n
      fin_cases n <;> simp [castQ,boundaryAS,identityBoundaryS]
    have hPr : boundaryPS (p0:ℝ) (p1:ℝ)=(r:ℝ) • octConj (primitivePS A C) := by
      funext n
      fin_cases n <;> simp [boundaryPS,primitivePS,identitySSlice,octConj,hp0,hp1]
    have hq0R : (u:ℝ)*(q0:ℝ)-(w:ℝ)*(q1:ℝ)=(z:ℝ)*(B:ℝ)/2 := by exact_mod_cast hq0
    have hq1R : (u:ℝ)*(q1:ℝ)+(w:ℝ)*(q0:ℝ)=(z:ℝ)*((D:ℝ)-(B:ℝ)/2) := by exact_mod_cast hq1
    have hQr : rightFactor (u:ℝ) (w:ℝ) (q0:ℝ) (q1:ℝ)=(z:ℝ) • primitiveQ B D := by
      funext n
      fin_cases n <;> simp [rightFactor,primitiveQ,identitySSlice,hq0R,hq1R]
      ring
    rw [hbcast,hacast,boundaryS_operator _ _ _ _ _ _ _ v hbR haR,hPr,hQr]
    simp only [star_smul_left,star_smul_right,smul_smul]
    congr 1
    dsimp [c]
    push_cast
    ring

/-- Actual rational data supply primitive axes and a signed reduced ratio;
no lattice condition or minimum is assumed here. -/
theorem actual_t_normalization (s u w : ℚ) (a : Fin 8 → ℚ)
    (hb : s^2=2*(u^2+w^2)) (ha : s≠0)
    (hk : ScalarSymmetric (identityOperator (quaternion s u 0 w) a)) (hu : FieldUnit a) :
    ∃ A C B D N d : ℤ,
      Int.gcd A C=1 ∧ Int.gcd B D=1 ∧ Int.gcd N d=1 ∧ N≠0 ∧ 0<d ∧
      tPNorm A C*d^2=qNorm B D*N^2 ∧ ∃ c : ℝ,
      c^2*(tPNorm A C:ℝ)*(qNorm B D:ℝ)=1 ∧
      (N:ℝ)/d=c*(tPNorm A C:ℝ) ∧
      ∀ v : VecR, identityOperator (castQ (quaternion s u 0 w)) (castQ a) v =
        c • star (octConj (primitivePT A C)) (star (primitiveQ B D) v) := by
  have hU : u^2+w^2≠0 := by
    intro hz
    rw [hz,mul_zero] at hb
    exact ha (sq_eq_zero_iff.mp hb)
  have he := (identity_t_zero_kernel_iff s u w a hb ha hU).mp hk
  have hu' : FieldUnit (identityBoundaryT (a 0) (a 4) (a 2) (a 6)) := by rw [← he]; exact hu
  obtain ⟨p0,p1,q0,q1,hx,hy,hz,hw,hn⟩ :=
    boundaryT_unit_labels (a 0) (a 4) (a 2) (a 6) hu'
  have he' : a=boundaryAT p0 p1 q0 q1 := by
    simpa only [boundaryAT,hx,hy,hz,hw] using he
  have hp : p0≠0 ∨ p1≠0 := by
    by_contra hh
    push_neg at hh
    simp [hh.1,hh.2] at hn
  have hq : q0≠0 ∨ q1≠0 := by
    by_contra hh
    push_neg at hh
    simp [hh.1,hh.2] at hn
  obtain ⟨A,C,hAC,r,hr,hp0,hp1⟩ := rational_t_axis p0 p1 hp
  obtain ⟨B,D,hBD,z,hz0,hq0,hq1⟩ :=
    rational_q_axis (u*q0-w*q1) (u*q1+w*q0) (right_coordinates_nonzero u w q0 q1 hU hq)
  let c : ℚ := (s⁻¹)*r*z
  have hP : normSq (boundaryPT p0 p1)=r^2*(tPNorm A C:ℚ) := by
    rw [boundaryPT_norm,hp0,hp1]
    simp only [tPNorm]
    push_cast
    ring
  have hQ : normSq (rightFactor u w q0 q1)=z^2*(qNorm B D:ℚ) := by
    rw [right_norm_coordinates,hq0,hq1]
    simp only [qNorm]
    push_cast
    ring
  have hc : c^2*(tPNorm A C:ℚ)*(qNorm B D:ℚ)=1 := by
    calc
      _ = (s⁻¹)^2*(r^2*(tPNorm A C:ℚ))*(z^2*(qNorm B D:ℚ)) := by dsimp [c]; ring
      _ = 1 := by rw [← hP,← hQ]; exact boundaryT_isometry_factor s u w p0 p1 q0 q1 hb ha hn
  obtain ⟨N,d,hNd,hN,hd,hbal,hratio⟩ :=
    V139.rational_reduced_balance (tPNorm A C) (qNorm B D) c (tPNorm_positive A C hAC) hc
  refine ⟨A,C,B,D,N,d,hAC,hBD,hNd,hN,hd,hbal,(c:ℝ),?_,?_,?_⟩
  · exact_mod_cast hc
  · exact_mod_cast hratio
  · intro v
    have hbR : (s:ℝ)^2=2*((u:ℝ)^2+(w:ℝ)^2) := by exact_mod_cast hb
    have haR : (s:ℝ)≠0 := by exact_mod_cast ha
    have hbcast : castQ (quaternion s u 0 w)=quaternion (s:ℝ) (u:ℝ) 0 (w:ℝ) := by
      funext n
      fin_cases n <;> simp [castQ,quaternion]
    have hacast : castQ a=boundaryAT (p0:ℝ) (p1:ℝ) (q0:ℝ) (q1:ℝ) := by
      rw [he']
      funext n
      fin_cases n <;> simp [castQ,boundaryAT,identityBoundaryT]
    have hPr : boundaryPT (p0:ℝ) (p1:ℝ)=(r:ℝ) • octConj (primitivePT A C) := by
      funext n
      fin_cases n <;> simp [boundaryPT,primitivePT,identityTSlice,octConj,hp0,hp1]
      ring
    have hq0R : (u:ℝ)*(q0:ℝ)-(w:ℝ)*(q1:ℝ)=(z:ℝ)*(B:ℝ)/2 := by exact_mod_cast hq0
    have hq1R : (u:ℝ)*(q1:ℝ)+(w:ℝ)*(q0:ℝ)=(z:ℝ)*((D:ℝ)-(B:ℝ)/2) := by exact_mod_cast hq1
    have hQr : rightFactor (u:ℝ) (w:ℝ) (q0:ℝ) (q1:ℝ)=(z:ℝ) • primitiveQ B D := by
      funext n
      fin_cases n <;> simp [rightFactor,primitiveQ,identitySSlice,hq0R,hq1R]
      ring
    rw [hbcast,hacast,boundaryT_operator _ _ _ _ _ _ _ v hbR haR,hPr,hQr]
    simp only [star_smul_left,star_smul_right,smul_smul]
    congr 1
    dsimp [c]
    push_cast
    ring

end DesertOctavian.V145

