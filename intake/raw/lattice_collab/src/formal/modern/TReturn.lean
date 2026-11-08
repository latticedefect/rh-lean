import TPrimitiveReturn
import TGluedMesh
import BoundaryReturn

namespace DesertOctavian.V140
open V135 V138 V134

noncomputable def tMeshInput (A C B D N d m n : ℤ) : VecR :=
  tPrimitiveIn A C B D (tMeshL (tPNorm A C) d m n) (tMeshK (tPNorm A C) N m n)

/-- The output retains the literal positive swap and conjugated Q direction. -/
noncomputable def tMeshOutput (A C B D N d m n : ℤ) : VecR :=
  tPrimitiveSwap A C B D ((N:ℝ)/d)
    (tMeshL (tPNorm A C) d m n) (tMeshK (tPNorm A C) N m n)

theorem t_primitive_swap_coordinates (A C B D N d : ℤ)
    (hN : N≠0) (hd : d≠0) (l k : ℝ) :
    (InOriginalLattice (tPrimitiveIn A C B D l k) ∧
      InOriginalLattice (tPrimitiveSwap A C B D ((N:ℝ)/d) l k)) ↔
      tReturnCoordinates A C B D N d l k := by
  have hNr : (N:ℝ)≠0 := by exact_mod_cast hN
  have hdr : (d:ℝ)≠0 := by exact_mod_cast hd
  have h1 : k/((N:ℝ)/d)=(d:ℝ)*k/N := by field_simp
  have h2 : ((N:ℝ)/d)*l=(N:ℝ)*l/d := by ring
  rw [tPrimitiveSwap_lattice_iff,h1,h2]
  rfl

/-- Complete ordered represented returns in the original lattice. All real
input pairs are covered; primitive labels remain signed and unreduced by ±. -/
theorem t_primitive_lattice_return_iff (A C B D N d : ℤ) (c : ℝ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hbal : tPNorm A C*d^2=tQNorm B D*N^2)
    (hu : c^2*(tPNorm A C:ℝ)*(tQNorm B D:ℝ)=1)
    (hr : (N:ℝ)/d=c*(tPNorm A C:ℝ)) (i j : VecR) (hi : i≠0) :
    ((∀ v, (normSq i)⁻¹ • star j (star i v)=
        c • star (tPrimitiveP A C) (star (tPrimitiveQ B D) v)) ∧
      InOriginalLattice i ∧ InOriginalLattice j) ↔
      ∃ m n : ℤ, i=tMeshInput A C B D N d m n ∧
        j=tMeshOutput A C B D N d m n := by
  have hr0 : (N:ℝ)/d≠0 := div_ne_zero (by exact_mod_cast hN)
    (by exact_mod_cast ne_of_gt hd)
  rw [t_primitive_represented_pair_iff A C B D c ((N:ℝ)/d) i j hu hr hr0 hi]
  constructor
  · rintro ⟨⟨l,k,rfl,rfl⟩,hli,hlj⟩
    have hc := (t_primitive_swap_coordinates A C B D N d hN (ne_of_gt hd) l k).mp ⟨hli,hlj⟩
    obtain ⟨m,n,rfl,rfl⟩ := (t_return_mesh_iff A C B D N d hAC hBD hN hd hcop hbal l k).mp hc
    exact ⟨m,n,rfl,rfl⟩
  · rintro ⟨m,n,rfl,rfl⟩
    refine ⟨⟨tMeshL (tPNorm A C) d m n,tMeshK (tPNorm A C) N m n,rfl,rfl⟩,?_⟩
    exact (t_primitive_swap_coordinates A C B D N d hN (ne_of_gt hd) _ _).mpr
      ((t_return_mesh_iff A C B D N d hAC hBD hN hd hcop hbal _ _).mpr ⟨m,n,rfl,rfl⟩)

theorem t_mesh_input_norm (A C B D N d m n : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hbal : tPNorm A C*d^2=tQNorm B D*N^2) :
    normSq (tMeshInput A C B D N d m n)=
      tMinimumCoefficient (tPNorm A C) (tQNorm B D)*((m:ℝ)^2+(n:ℝ)^2) := by
  rw [tMeshInput,tPrimitiveIn_norm]
  simpa only [mul_comm] using t_mesh_norm_eq _ _ N d m n
    (tPNorm_positive A C hAC) (tQNorm_positive B D hBD) hN hd hcop hbal

theorem t_mesh_output_norm (A C B D N d m n : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hbal : tPNorm A C*d^2=tQNorm B D*N^2) :
    normSq (tMeshOutput A C B D N d m n)=
      tMinimumCoefficient (tPNorm A C) (tQNorm B D)*((m:ℝ)^2+(n:ℝ)^2) := by
  have hNr : (N:ℝ)≠0 := by exact_mod_cast hN
  have hdr : (d:ℝ)≠0 := by exact_mod_cast ne_of_gt hd
  have hbalR : (tPNorm A C:ℝ)*(d:ℝ)^2=(tQNorm B D:ℝ)*(N:ℝ)^2 := by exact_mod_cast hbal
  have hr : ((N:ℝ)/d)^2*(tQNorm B D:ℝ)=(tPNorm A C:ℝ) := by
    field_simp
    nlinarith [hbalR]
  rw [tMeshOutput,tPrimitiveSwap_norm A C B D _ _ _ hr (div_ne_zero hNr hdr)]
  exact t_mesh_input_norm A C B D N d m n hAC hBD hN hd hcop hbal

/-- The parity-dependent coefficient is the intrinsic positive attained
minimum of the actual primitive operator over its entire lattice return set. -/
theorem t_primitive_return_minimum (A C B D N d : ℤ) (c : ℝ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hbal : tPNorm A C*d^2=tQNorm B D*N^2)
    (hu : c^2*(tPNorm A C:ℝ)*(tQNorm B D:ℝ)=1)
    (hr : (N:ℝ)/d=c*(tPNorm A C:ℝ)) :
    V139.IsReturnMinimum
      (fun v => c • star (tPrimitiveP A C) (star (tPrimitiveQ B D) v))
      (tMinimumCoefficient (tPNorm A C) (tQNorm B D)) := by
  have hpos := t_minimum_coefficient_pos _ _ (tPNorm_positive A C hAC) (tQNorm_positive B D hBD)
  refine ⟨hpos,?_,?_⟩
  · let i := tMeshInput A C B D N d 1 0
    let j := tMeshOutput A C B D N d 1 0
    have hn : normSq i=tMinimumCoefficient (tPNorm A C) (tQNorm B D) := by
      simpa [i] using t_mesh_input_norm A C B D N d 1 0 hAC hBD hN hd hcop hbal
    have hi : i≠0 := by
      intro hz
      rw [hz] at hn
      simp [normSq] at hn
      linarith
    obtain ⟨hrep,hli,hlj⟩ := (t_primitive_lattice_return_iff A C B D N d c
      hAC hBD hN hd hcop hbal hu hr i j hi).mpr ⟨1,0,rfl,rfl⟩
    exact ⟨i,j,hi,hli,hlj,hrep,hn⟩
  · intro i j hi hli hlj hrep
    obtain ⟨m,n,him,_⟩ := (t_primitive_lattice_return_iff A C B D N d c
      hAC hBD hN hd hcop hbal hu hr i j hi).mp ⟨hrep,hli,hlj⟩
    have hmn : m≠0 ∨ n≠0 := by
      by_contra hh
      push_neg at hh
      obtain ⟨rfl,rfl⟩ := hh
      simp [tMeshInput,tPrimitiveIn,tMeshL,tMeshK] at him
      exact hi him
    rw [him,t_mesh_input_norm A C B D N d m n hAC hBD hN hd hcop hbal]
    exact le_mul_of_one_le_right (le_of_lt hpos) (V139.integer_pair_sq_ge_one m n hmn)

/-- Every rational admitted actual t=0 boundary operator has this complete
original-lattice return law. Axes, ratio, parity and minimum are conclusions. -/
theorem t_actual_return_law (s u w : ℚ) (a : Fin 8 → ℚ)
    (hb : s^2=2*(u^2+w^2)) (hU : u^2+w^2≠0)
    (hs : ScalarSymmetric (normalizedConjugateOperator (quaternion s u 0 w) a))
    (ha : FieldUnit a) :
    ∃ A C B D N d : ℤ,
      Int.gcd A C=1 ∧ Int.gcd B D=1 ∧ Int.gcd N d=1 ∧ N≠0 ∧ 0<d ∧
      tPNorm A C*d^2=tQNorm B D*N^2 ∧
      (∀ i j : VecR, i≠0 →
        (((∀ v, (normSq i)⁻¹ • star j (star i v)=normalizedConjugateOperator
          (tRatCast (quaternion s u 0 w)) (tRatCast a) v) ∧
          InOriginalLattice i ∧ InOriginalLattice j) ↔
          ∃ m n : ℤ, i=tMeshInput A C B D N d m n ∧
            j=tMeshOutput A C B D N d m n)) ∧
      (∀ m n : ℤ,
        normSq (tMeshInput A C B D N d m n)=
          tMinimumCoefficient (tPNorm A C) (tQNorm B D)*((m:ℝ)^2+(n:ℝ)^2) ∧
        normSq (tMeshOutput A C B D N d m n)=
          tMinimumCoefficient (tPNorm A C) (tQNorm B D)*((m:ℝ)^2+(n:ℝ)^2)) ∧
      V139.IsReturnMinimum
        (normalizedConjugateOperator (tRatCast (quaternion s u 0 w)) (tRatCast a))
        (tMinimumCoefficient (tPNorm A C) (tQNorm B D)) := by
  obtain ⟨A,C,B,D,N,d,hAC,hBD,hcop,hN,hd,hbal,c,hunit,hr,hop⟩ :=
    t_actual_primitive_normalization s u w a hb hU hs ha
  have hcR : (c:ℝ)^2*(tPNorm A C:ℝ)*(tQNorm B D:ℝ)=1 := by exact_mod_cast hunit
  have hrR : (N:ℝ)/d=(c:ℝ)*(tPNorm A C:ℝ) := by exact_mod_cast hr
  refine ⟨A,C,B,D,N,d,hAC,hBD,hcop,hN,hd,hbal,?_,?_,?_⟩
  · intro i j hi
    simpa only [hop] using t_primitive_lattice_return_iff A C B D N d (c:ℝ)
      hAC hBD hN hd hcop hbal hcR hrR i j hi
  · intro m n
    exact ⟨t_mesh_input_norm A C B D N d m n hAC hBD hN hd hcop hbal,
      t_mesh_output_norm A C B D N d m n hAC hBD hN hd hcop hbal⟩
  · simpa only [V139.IsReturnMinimum,hop] using t_primitive_return_minimum
      A C B D N d (c:ℝ) hAC hBD hN hd hcop hbal hcR hrR

end DesertOctavian.V140
