import IdentityNormalization
import BoundaryReturn
import IdentityPairs
import IdentityMesh

namespace DesertOctavian.V145
open V133 V134 V135 V138 V143 V144

/-- A complete mesh with an exact positive quadratic norm supplies an attained
minimum for the original ordered pair-return predicate. The applications below
derive this mesh from the actual rational boundary operator. -/
theorem complete_mesh_return_minimum (T : VecR → VecR)
    (I J : ℤ → ℤ → VecR) (H : ℝ) (hH : 0 < H)
    (hzero : I 0 0=0)
    (hnorm : ∀ m n, normSq (I m n)=H*((m:ℝ)^2+(n:ℝ)^2))
    (hreturn : ∀ i j : VecR, i≠0 →
      (((∀ v, (normSq i)⁻¹ • star j (star i v)=T v) ∧
        InOriginalLattice i ∧ InOriginalLattice j) ↔
        ∃ m n : ℤ, i=I m n ∧ j=J m n)) : V139.IsReturnMinimum T H := by
  have hnorm10 : normSq (I 1 0)=H := by simpa using hnorm 1 0
  have hi : I 1 0≠0 := by
    intro hh
    rw [hh] at hnorm10
    have hz : normSq (0:VecR)=0 := by simp [normSq]
    rw [hz] at hnorm10
    linarith
  have hpair := (hreturn (I 1 0) (J 1 0) hi).mpr ⟨1,0,rfl,rfl⟩
  refine ⟨hH,⟨I 1 0,J 1 0,hi,hpair.2.1,hpair.2.2,hpair.1,hnorm10⟩,?_⟩
  intro i j hni hli hlj hrep
  obtain ⟨m,n,hm,hn⟩ := (hreturn i j hni).mp ⟨hrep,hli,hlj⟩
  have hmn : m≠0 ∨ n≠0 := by
    by_contra hh
    push_neg at hh
    exact hni (by simpa only [hh.1,hh.2,hzero] using hm)
  rw [hm,hnorm]
  exact le_mul_of_one_le_right hH.le (V139.integer_pair_sq_ge_one m n hmn)


/-- The full signed input mesh in the original physical coordinates. -/
noncomputable def sMeshInput (A C B D N d m n : ℤ) : VecR :=
  V140.tMeshL (sPNorm A C) d m n • primitivePS A C+V140.tMeshK (sPNorm A C) N m n • primitiveQ B D

/-- Literal forced output; no antipodal sign or order is discarded. -/
noncomputable def sMeshOutput (A C B D N d m n : ℤ) : VecR :=
  ((d:ℝ)*(V140.tMeshK (sPNorm A C) N m n)/N) • octConj (primitivePS A C)+
    ((N:ℝ)*(V140.tMeshL (sPNorm A C) d m n)/d) • primitiveQ B D

/-- Every real represented original-lattice pair lies in this signed mesh,
and every nonzero mesh input has its displayed original-lattice output. -/
theorem normalized_s_lattice_return_iff (A C B D N d : ℤ) (c : ℝ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hbal : sPNorm A C*d^2=qNorm B D*N^2)
    (hu : c^2*(sPNorm A C:ℝ)*(qNorm B D:ℝ)=1)
    (hr : (N:ℝ)/d=c*(sPNorm A C:ℝ)) (i j : VecR) (hi : i≠0) :
    (((∀ v, (normSq i)⁻¹ • star j (star i v)=
        c • star (octConj (primitivePS A C)) (star (primitiveQ B D) v)) ∧
      InOriginalLattice i ∧ InOriginalLattice j) ↔
      ∃ m n : ℤ, i=sMeshInput A C B D N d m n ∧
        j=sMeshOutput A C B D N d m n) := by
  constructor
  · rintro ⟨hrep,hli,hlj⟩
    obtain ⟨l,k,hi',hj'⟩ :=
      (s_primitive_pair_iff A C B D c N d i j hAC hBD hu hr.symm hN hd hi).mp hrep
    have hc : sReturnCoordinates A C B D N d l k := by
      exact ⟨by simpa only [hi'] using hli,by simpa only [hj'] using hlj⟩
    obtain ⟨m,n,hl,hk⟩ := (s_return_mesh_iff A C B D N d hAC hBD hN hd hcop hbal l k).mp hc
    exact ⟨m,n,by simpa only [hl,hk,sMeshInput] using hi',
      by simpa only [hl,hk,sMeshOutput] using hj'⟩
  · rintro ⟨m,n,hi',hj'⟩
    have hc := (s_return_mesh_iff A C B D N d hAC hBD hN hd hcop hbal
      (V140.tMeshL (sPNorm A C) d m n) (V140.tMeshK (sPNorm A C) N m n)).mpr ⟨m,n,rfl,rfl⟩
    refine ⟨(s_primitive_pair_iff A C B D c N d i j hAC hBD hu hr.symm hN hd hi).mpr
      ⟨V140.tMeshL (sPNorm A C) d m n,V140.tMeshK (sPNorm A C) N m n,hi',hj'⟩,?_,?_⟩
    · simpa only [hi',sMeshInput] using hc.1
    · simpa only [hj',sMeshOutput] using hc.2

/-- Both ordered mesh factors have the exact same physical quadratic norm. -/
theorem s_mesh_norms (A C B D N d m n : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hbal : sPNorm A C*d^2=qNorm B D*N^2) :
    normSq (sMeshInput A C B D N d m n)=V140.tMinimumCoefficient (sPNorm A C) (qNorm B D)*((m:ℝ)^2+(n:ℝ)^2) ∧
    normSq (sMeshOutput A C B D N d m n)=V140.tMinimumCoefficient (sPNorm A C) (qNorm B D)*((m:ℝ)^2+(n:ℝ)^2) := by
  exact ⟨s_mesh_input_norm A C B D N d m n hAC hBD hN hd hcop hbal,
    s_mesh_output_norm A C B D N d m n hAC hBD hN hd hcop hbal⟩

/-- The exact coefficient is attained and bounds every represented
original-lattice pair, not only the constructed mesh witnesses. -/
theorem normalized_s_return_minimum (A C B D N d : ℤ) (c : ℝ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hbal : sPNorm A C*d^2=qNorm B D*N^2)
    (hu : c^2*(sPNorm A C:ℝ)*(qNorm B D:ℝ)=1)
    (hr : (N:ℝ)/d=c*(sPNorm A C:ℝ)) :
    V139.IsReturnMinimum
      (fun v => c • star (octConj (primitivePS A C)) (star (primitiveQ B D) v))
      (V140.tMinimumCoefficient (sPNorm A C) (qNorm B D)) := by
  obtain ⟨H,hH,_,he⟩ := s_minimum_coefficient_odd_integer A C B D N d hAC hBD hN hd hcop hbal
  have hpos : 0<V140.tMinimumCoefficient (sPNorm A C) (qNorm B D) := by rw [he]; exact_mod_cast hH
  apply complete_mesh_return_minimum _ (sMeshInput A C B D N d)
    (sMeshOutput A C B D N d) _ hpos
  · simp [sMeshInput,V140.tMeshL,V140.tMeshK]
  · intro m n
    exact (s_mesh_norms A C B D N d m n hAC hBD hN hd hcop hbal).1
  · exact normalized_s_lattice_return_iff A C B D N d c hAC hBD hN hd hcop hbal hu hr

/-- Complete actual rational identity-boundary return. Primitive coordinates,
mesh shape, norm and attained positive odd minimum are all conclusions. -/
theorem actual_s_boundary_return_law (u t w : ℚ) (a : Fin 8 → ℚ)
    (hb : t^2=2*(u^2+w^2)) (ha : t≠0)
    (hk : ScalarSymmetric (identityOperator (quaternion 0 u t w) a)) (hu : FieldUnit a) :
    ∃ A C B D N d : ℤ,
      Int.gcd A C=1 ∧ Int.gcd B D=1 ∧ Int.gcd N d=1 ∧ N≠0 ∧ 0<d ∧
      sPNorm A C*d^2=qNorm B D*N^2 ∧
      (∀ i j : VecR, i≠0 →
        (((∀ v, (normSq i)⁻¹ • star j (star i v)=
          identityOperator (castQ (quaternion 0 u t w)) (castQ a) v) ∧
          InOriginalLattice i ∧ InOriginalLattice j) ↔
          ∃ m n : ℤ, i=sMeshInput A C B D N d m n ∧
            j=sMeshOutput A C B D N d m n)) ∧
      (∀ m n : ℤ,
        normSq (sMeshInput A C B D N d m n)=V140.tMinimumCoefficient (sPNorm A C) (qNorm B D)*((m:ℝ)^2+(n:ℝ)^2) ∧
        normSq (sMeshOutput A C B D N d m n)=V140.tMinimumCoefficient (sPNorm A C) (qNorm B D)*((m:ℝ)^2+(n:ℝ)^2)) ∧
      (∃ H : ℤ, 0<H ∧ H%2=1 ∧ V140.tMinimumCoefficient (sPNorm A C) (qNorm B D)=(H:ℝ)) ∧
      V139.IsReturnMinimum (identityOperator (castQ (quaternion 0 u t w)) (castQ a)) (V140.tMinimumCoefficient (sPNorm A C) (qNorm B D)) := by
  obtain ⟨A,C,B,D,N,d,hAC,hBD,hcop,hN,hd,hbal,c,hunit,hr,hop⟩ :=
    actual_s_normalization u t w a hb ha hk hu
  refine ⟨A,C,B,D,N,d,hAC,hBD,hcop,hN,hd,hbal,?_,?_,?_,?_⟩
  · intro i j hi
    simpa only [hop] using normalized_s_lattice_return_iff A C B D N d c
      hAC hBD hN hd hcop hbal hunit hr i j hi
  · intro m n
    exact s_mesh_norms A C B D N d m n hAC hBD hN hd hcop hbal
  · exact s_minimum_coefficient_odd_integer A C B D N d hAC hBD hN hd hcop hbal
  · simpa only [V139.IsReturnMinimum,hop] using normalized_s_return_minimum
      A C B D N d c hAC hBD hN hd hcop hbal hunit hr

/-- The full signed input mesh in the original physical coordinates. -/
noncomputable def tMeshInput (A C B D N d m n : ℤ) : VecR :=
  ((d:ℝ)*m) • primitivePT A C+((N:ℝ)*n) • primitiveQ B D

/-- Literal forced output; no antipodal sign or order is discarded. -/
noncomputable def tMeshOutput (A C B D N d m n : ℤ) : VecR :=
  ((d:ℝ)*(((N:ℝ)*n))/N) • octConj (primitivePT A C)+
    ((N:ℝ)*(((d:ℝ)*m))/d) • primitiveQ B D

/-- Every real represented original-lattice pair lies in this signed mesh,
and every nonzero mesh input has its displayed original-lattice output. -/
theorem normalized_t_lattice_return_iff (A C B D N d : ℤ) (c : ℝ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hu : c^2*(tPNorm A C:ℝ)*(qNorm B D:ℝ)=1)
    (hr : (N:ℝ)/d=c*(tPNorm A C:ℝ)) (i j : VecR) (hi : i≠0) :
    (((∀ v, (normSq i)⁻¹ • star j (star i v)=
        c • star (octConj (primitivePT A C)) (star (primitiveQ B D) v)) ∧
      InOriginalLattice i ∧ InOriginalLattice j) ↔
      ∃ m n : ℤ, i=tMeshInput A C B D N d m n ∧
        j=tMeshOutput A C B D N d m n) := by
  constructor
  · rintro ⟨hrep,hli,hlj⟩
    obtain ⟨l,k,hi',hj'⟩ :=
      (t_primitive_pair_iff A C B D c N d i j hAC hBD hu hr.symm hN hd hi).mp hrep
    have hc : tReturnCoordinates A C B D N d l k := by
      exact ⟨by simpa only [hi'] using hli,by simpa only [hj'] using hlj⟩
    obtain ⟨m,n,hl,hk⟩ := (t_return_mesh_iff A C B D N d hAC hBD hN hd hcop l k).mp hc
    exact ⟨m,n,by simpa only [hl,hk,tMeshInput] using hi',
      by simpa only [hl,hk,tMeshOutput] using hj'⟩
  · rintro ⟨m,n,hi',hj'⟩
    have hc := (t_return_mesh_iff A C B D N d hAC hBD hN hd hcop
      (((d:ℝ)*m)) (((N:ℝ)*n))).mpr ⟨m,n,rfl,rfl⟩
    refine ⟨(t_primitive_pair_iff A C B D c N d i j hAC hBD hu hr.symm hN hd hi).mpr
      ⟨((d:ℝ)*m),((N:ℝ)*n),hi',hj'⟩,?_,?_⟩
    · simpa only [hi',tMeshInput] using hc.1
    · simpa only [hj',tMeshOutput] using hc.2

/-- Both ordered mesh factors have the exact same physical quadratic norm. -/
theorem t_mesh_norms (A C B D N d m n : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hbal : tPNorm A C*d^2=qNorm B D*N^2) :
    normSq (tMeshInput A C B D N d m n)=(Int.lcm (tPNorm A C) (qNorm B D):ℝ)*((m:ℝ)^2+(n:ℝ)^2) ∧
    normSq (tMeshOutput A C B D N d m n)=(Int.lcm (tPNorm A C) (qNorm B D):ℝ)*((m:ℝ)^2+(n:ℝ)^2) := by
  exact ⟨t_mesh_input_norm A C B D N d m n hAC hBD hN hd hcop hbal,
    t_mesh_output_norm A C B D N d m n hAC hBD hN hd hcop hbal⟩

/-- The exact coefficient is attained and bounds every represented
original-lattice pair, not only the constructed mesh witnesses. -/
theorem normalized_t_return_minimum (A C B D N d : ℤ) (c : ℝ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hbal : tPNorm A C*d^2=qNorm B D*N^2)
    (hu : c^2*(tPNorm A C:ℝ)*(qNorm B D:ℝ)=1)
    (hr : (N:ℝ)/d=c*(tPNorm A C:ℝ)) :
    V139.IsReturnMinimum
      (fun v => c • star (octConj (primitivePT A C)) (star (primitiveQ B D) v))
      (Int.lcm (tPNorm A C) (qNorm B D):ℝ) := by
  obtain ⟨H,hH,_,he⟩ := t_minimum_coefficient_odd_integer A C B D N d hAC hBD hN hd hcop hbal
  have hpos : 0<(Int.lcm (tPNorm A C) (qNorm B D):ℝ) := by rw [he]; exact_mod_cast hH
  apply complete_mesh_return_minimum _ (tMeshInput A C B D N d)
    (tMeshOutput A C B D N d) _ hpos
  · simp [tMeshInput]
  · intro m n
    exact (t_mesh_norms A C B D N d m n hAC hBD hN hd hcop hbal).1
  · exact normalized_t_lattice_return_iff A C B D N d c hAC hBD hN hd hcop hu hr

/-- Complete actual rational identity-boundary return. Primitive coordinates,
mesh shape, norm and attained positive odd minimum are all conclusions. -/
theorem actual_t_boundary_return_law (s u w : ℚ) (a : Fin 8 → ℚ)
    (hb : s^2=2*(u^2+w^2)) (ha : s≠0)
    (hk : ScalarSymmetric (identityOperator (quaternion s u 0 w) a)) (hu : FieldUnit a) :
    ∃ A C B D N d : ℤ,
      Int.gcd A C=1 ∧ Int.gcd B D=1 ∧ Int.gcd N d=1 ∧ N≠0 ∧ 0<d ∧
      tPNorm A C*d^2=qNorm B D*N^2 ∧
      (∀ i j : VecR, i≠0 →
        (((∀ v, (normSq i)⁻¹ • star j (star i v)=
          identityOperator (castQ (quaternion s u 0 w)) (castQ a) v) ∧
          InOriginalLattice i ∧ InOriginalLattice j) ↔
          ∃ m n : ℤ, i=tMeshInput A C B D N d m n ∧
            j=tMeshOutput A C B D N d m n)) ∧
      (∀ m n : ℤ,
        normSq (tMeshInput A C B D N d m n)=(Int.lcm (tPNorm A C) (qNorm B D):ℝ)*((m:ℝ)^2+(n:ℝ)^2) ∧
        normSq (tMeshOutput A C B D N d m n)=(Int.lcm (tPNorm A C) (qNorm B D):ℝ)*((m:ℝ)^2+(n:ℝ)^2)) ∧
      (∃ H : ℤ, 0<H ∧ H%2=1 ∧ (Int.lcm (tPNorm A C) (qNorm B D):ℝ)=(H:ℝ)) ∧
      V139.IsReturnMinimum (identityOperator (castQ (quaternion s u 0 w)) (castQ a)) (Int.lcm (tPNorm A C) (qNorm B D):ℝ) := by
  obtain ⟨A,C,B,D,N,d,hAC,hBD,hcop,hN,hd,hbal,c,hunit,hr,hop⟩ :=
    actual_t_normalization s u w a hb ha hk hu
  refine ⟨A,C,B,D,N,d,hAC,hBD,hcop,hN,hd,hbal,?_,?_,?_,?_⟩
  · intro i j hi
    simpa only [hop] using normalized_t_lattice_return_iff A C B D N d c
      hAC hBD hN hd hcop hunit hr i j hi
  · intro m n
    exact t_mesh_norms A C B D N d m n hAC hBD hN hd hcop hbal
  · exact t_minimum_coefficient_odd_integer A C B D N d hAC hBD hN hd hcop hbal
  · simpa only [V139.IsReturnMinimum,hop] using normalized_t_return_minimum
      A C B D N d c hAC hBD hN hd hcop hbal hunit hr

end DesertOctavian.V145
