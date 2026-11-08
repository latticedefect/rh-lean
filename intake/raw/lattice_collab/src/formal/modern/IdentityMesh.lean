import IdentityArithmetic

namespace DesertOctavian.V145
open V135

/-- Input and literal conjugated-P forced output on the new S carrier. -/
def sReturnCoordinates (A C B D N d : ℤ) (l k : ℝ) : Prop :=
  InOriginalLattice (l • primitivePS A C+k • primitiveQ B D) ∧
  InOriginalLattice (((d:ℝ)*k/N) • octConj (primitivePS A C)+
    ((N:ℝ)*l/d) • primitiveQ B D)

/-- Input and literal conjugated-P forced output on the new T carrier. -/
def tReturnCoordinates (A C B D N d : ℤ) (l k : ℝ) : Prop :=
  InOriginalLattice (l • primitivePT A C+k • primitiveQ B D) ∧
  InOriginalLattice (((d:ℝ)*k/N) • octConj (primitivePT A C)+
    ((N:ℝ)*l/d) • primitiveQ B D)

/-- All real S paired-lattice coordinates, with its two parity branches
selected by the new physical norm and with the sign of N retained. -/
theorem s_return_mesh_iff (A C B D N d : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hbal : sPNorm A C*d^2=qNorm B D*N^2) (l k : ℝ) :
    sReturnCoordinates A C B D N d l k ↔
      ∃ m n : ℤ, l=V140.tMeshL (sPNorm A C) d m n ∧
        k=V140.tMeshK (sPNorm A C) N m n := by
  obtain ⟨hNo,hdo,_⟩ := s_unit_parity A C B D N d hAC hBD hcop hbal
  have hglue := s_unit_glue_iff A C B D N d hAC hBD hcop hbal
  unfold sReturnCoordinates
  rw [s_conjugate_primitive_plane_lattice_iff]
  by_cases hF : sPNorm A C%2=0
  · have hg := hglue.mpr hF
    rw [s_plane_glued_grid_iff A C B D hAC hBD hg,
      s_plane_glued_grid_iff A C B D hAC hBD hg]
    simpa only [V140.tMeshL,V140.tMeshK,hF,ite_true] using
      V140.t_half_swap_mesh_iff N d hN hd hcop hNo hdo l k
  · have hg : ¬(A%2=0 ∧ B%2=0) := fun h => hF (hglue.mp h)
    rw [s_plane_unglued_grid_iff A C B D hAC hBD hg,
      s_plane_unglued_grid_iff A C B D hAC hBD hg]
    simpa only [V140.tMeshL,V140.tMeshK,hF,ite_false] using
      V140.t_integral_swap_mesh_iff N d hN hd hcop l k

/-- The independent T carrier has a complete integral swap mesh. -/
theorem t_return_mesh_iff (A C B D N d : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1) (l k : ℝ) :
    tReturnCoordinates A C B D N d l k ↔
      ∃ m n : ℤ, l=(d:ℝ)*m ∧ k=(N:ℝ)*n := by
  unfold tReturnCoordinates
  rw [t_conjugate_primitive_plane_lattice_iff,
    t_primitive_plane_lattice_iff A C B D hAC hBD,
    t_primitive_plane_lattice_iff A C B D hAC hBD]
  exact V140.t_integral_swap_mesh_iff N d hN hd hcop l k

/-- The forced output has the same physical quadratic norm before any mesh
specialization. This scalar arithmetic retains the actual signed ratios. -/
theorem swap_norm_eq (F G N d : ℤ) (hN : N≠0) (hd : d≠0)
    (hbal : F*d^2=G*N^2) (l k : ℝ) :
    (F:ℝ)*((d:ℝ)*k/N)^2+(G:ℝ)*((N:ℝ)*l/d)^2 =
      (F:ℝ)*l^2+(G:ℝ)*k^2 := by
  have hNr : (N:ℝ)≠0 := by exact_mod_cast hN
  have hdr : (d:ℝ)≠0 := by exact_mod_cast hd
  have he : (F:ℝ)*(d:ℝ)^2=(G:ℝ)*(N:ℝ)^2 := by exact_mod_cast hbal
  have hF : (F:ℝ)*(d:ℝ)^2/(N:ℝ)^2=(G:ℝ) :=
    (div_eq_iff (pow_ne_zero 2 hNr)).mpr he
  have hG : (G:ℝ)*(N:ℝ)^2/(d:ℝ)^2=(F:ℝ) :=
    (div_eq_iff (pow_ne_zero 2 hdr)).mpr he.symm
  calc
    _ = ((F:ℝ)*(d:ℝ)^2/(N:ℝ)^2)*k^2+
        ((G:ℝ)*(N:ℝ)^2/(d:ℝ)^2)*l^2 := by ring
    _ = _ := by rw [hF,hG]; ring

/-- The new S partial reflection also preserves the plane's physical norm. -/
theorem s_conjugate_primitive_plane_norm (A C B D : ℤ) (l k : ℝ) :
    normSq (l • octConj (primitivePS A C)+k • primitiveQ B D)=
      l^2*(sPNorm A C:ℝ)+k^2*(qNorm B D:ℝ) := by
  simp only [primitivePS,primitiveQ,identitySSlice,octConj,normSq,sPNorm,qNorm,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val]
  push_cast
  ring

/-- The new T partial reflection also preserves the plane's physical norm. -/
theorem t_conjugate_primitive_plane_norm (A C B D : ℤ) (l k : ℝ) :
    normSq (l • octConj (primitivePT A C)+k • primitiveQ B D)=
      l^2*(tPNorm A C:ℝ)+k^2*(qNorm B D:ℝ) := by
  simp only [primitivePT,primitiveQ,identitySSlice,identityTSlice,octConj,normSq,
    tPNorm,qNorm,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val]
  push_cast
  ring

/-- S physical mesh input norm with its lcm or half-lcm coefficient. -/
theorem s_mesh_input_norm (A C B D N d m n : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hbal : sPNorm A C*d^2=qNorm B D*N^2) :
    normSq (V140.tMeshL (sPNorm A C) d m n • primitivePS A C+
      V140.tMeshK (sPNorm A C) N m n • primitiveQ B D)=
      V140.tMinimumCoefficient (sPNorm A C) (qNorm B D)*((m:ℝ)^2+(n:ℝ)^2) := by
  rw [s_primitive_plane_norm]
  simpa only [mul_comm] using V140.t_mesh_norm_eq (sPNorm A C) (qNorm B D) N d m n
    (sPNorm_positive A C hAC) (qNorm_positive B D hBD) hN hd hcop hbal

/-- T physical mesh input norm with its lcm coefficient. -/
theorem t_mesh_input_norm (A C B D N d m n : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hbal : tPNorm A C*d^2=qNorm B D*N^2) :
    normSq (((d:ℝ)*m) • primitivePT A C+((N:ℝ)*n) • primitiveQ B D)=
      (Int.lcm (tPNorm A C) (qNorm B D):ℝ)*((m:ℝ)^2+(n:ℝ)^2) := by
  rw [t_primitive_plane_norm]
  simpa only [mul_comm] using V139.mesh_norm_eq_lcm (tPNorm A C) (qNorm B D) N d m n
    (tPNorm_positive A C hAC) (qNorm_positive B D hBD) hN hd hcop hbal

/-- S physical forced-output norm, retaining the literal conjugated P axis. -/
theorem s_mesh_output_norm (A C B D N d m n : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hbal : sPNorm A C*d^2=qNorm B D*N^2) :
    normSq (((d:ℝ)*V140.tMeshK (sPNorm A C) N m n/N) • octConj (primitivePS A C)+
      ((N:ℝ)*V140.tMeshL (sPNorm A C) d m n/d) • primitiveQ B D)=
      V140.tMinimumCoefficient (sPNorm A C) (qNorm B D)*((m:ℝ)^2+(n:ℝ)^2) := by
  rw [s_conjugate_primitive_plane_norm]
  calc
    _ = (sPNorm A C:ℝ)*(V140.tMeshL (sPNorm A C) d m n)^2+
        (qNorm B D:ℝ)*(V140.tMeshK (sPNorm A C) N m n)^2 := by
      simpa only [mul_comm] using swap_norm_eq (sPNorm A C) (qNorm B D) N d
        hN (ne_of_gt hd) hbal (V140.tMeshL (sPNorm A C) d m n)
        (V140.tMeshK (sPNorm A C) N m n)
    _ = _ := V140.t_mesh_norm_eq _ _ N d m n
      (sPNorm_positive A C hAC) (qNorm_positive B D hBD) hN hd hcop hbal

/-- T physical forced-output norm, retaining the literal signed ratios. -/
theorem t_mesh_output_norm (A C B D N d m n : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hbal : tPNorm A C*d^2=qNorm B D*N^2) :
    normSq (((d:ℝ)*((N:ℝ)*n)/N) • octConj (primitivePT A C)+
      ((N:ℝ)*((d:ℝ)*m)/d) • primitiveQ B D)=
      (Int.lcm (tPNorm A C) (qNorm B D):ℝ)*((m:ℝ)^2+(n:ℝ)^2) := by
  rw [t_conjugate_primitive_plane_norm]
  calc
    _ = (tPNorm A C:ℝ)*((d:ℝ)*m)^2+(qNorm B D:ℝ)*((N:ℝ)*n)^2 := by
      simpa only [mul_comm] using swap_norm_eq (tPNorm A C) (qNorm B D) N d
        hN (ne_of_gt hd) hbal ((d:ℝ)*m) ((N:ℝ)*n)
    _ = _ := V139.mesh_norm_eq_lcm _ _ N d m n
      (tPNorm_positive A C hAC) (qNorm_positive B D hBD) hN hd hcop hbal

/-- The S coefficient is intrinsically a positive odd integer even in its
half-lcm branch; this follows from the newly derived primitive parity. -/
theorem s_minimum_coefficient_odd_integer (A C B D N d : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hbal : sPNorm A C*d^2=qNorm B D*N^2) :
    ∃ H : ℤ, 0<H ∧ H%2=1 ∧
      V140.tMinimumCoefficient (sPNorm A C) (qNorm B D)=(H:ℝ) := by
  have hres := s_unit_lcm_residue A C B D N d hAC hBD hN hd hcop hbal
  let L : ℤ := Int.lcm (sPNorm A C) (qNorm B D)
  have hp : 0<L := by
    change (0:ℤ)<(Int.lcm (sPNorm A C) (qNorm B D):ℤ)
    exact_mod_cast Int.lcm_pos (ne_of_gt (sPNorm_positive A C hAC))
      (ne_of_gt (qNorm_positive B D hBD))
  by_cases hf : sPNorm A C%2=0
  · simp only [hf,ite_true] at hres
    have hr : L%4=2 := hres
    refine ⟨L/2,by omega,by omega,?_⟩
    have he : L=2*(L/2) := by omega
    have her : (L:ℝ)=2*((L/2:ℤ):ℝ) := by exact_mod_cast he
    simp only [V140.tMinimumCoefficient,hf,ite_true]
    change (L:ℝ)/2=((L/2:ℤ):ℝ)
    linarith
  · simp only [hf,ite_false] at hres
    refine ⟨L,hp,hres,?_⟩
    simp only [V140.tMinimumCoefficient,hf,ite_false]
    rfl

/-- The T coefficient is a positive odd integer without a half-lcm branch. -/
theorem t_minimum_coefficient_odd_integer (A C B D N d : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hbal : tPNorm A C*d^2=qNorm B D*N^2) :
    ∃ H : ℤ, 0<H ∧ H%2=1 ∧ (Int.lcm (tPNorm A C) (qNorm B D):ℝ)=(H:ℝ) := by
  refine ⟨Int.lcm (tPNorm A C) (qNorm B D),?_,
    t_unit_lcm_odd A C B D N d hAC hBD hN hd hcop hbal,rfl⟩
  exact_mod_cast Int.lcm_pos (ne_of_gt (tPNorm_positive A C hAC))
    (ne_of_gt (qNorm_positive B D hBD))

end DesertOctavian.V145
