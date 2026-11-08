import GenericLattice
import BoundaryReturn

namespace DesertOctavian.V141
open V134 V135 V137 V138

noncomputable def genericMeshInput (s u t w x y g : ℝ) (m n : ℤ) : VecR :=
  fullIn s u t w x y ((m:ℝ)/g) ((n:ℝ)/g)

noncomputable def genericMeshOutput (s u t w x y g : ℝ) (m n : ℤ) : VecR :=
  fullOut s u t w x y ((m:ℝ)/g) ((n:ℝ)/g)

/-- Exhaustive represented pairs on the original lattice for a supplied exact
mesh. The final actual-input theorem derives this mesh from rational input. -/
theorem generic_lattice_return_iff (s u t w x y g : ℝ)
    (hb : quaternion s u t w≠0) (hbal : s^2+t^2=2*(u^2+w^2))
    (hxy : (u^2+w^2)*(6*x^2+3*y^2)=1)
    (hm : ∀ l k : ℝ,
      (InOriginalLattice (fullIn s u t w x y l k) ∧
        InOriginalLattice (fullOut s u t w x y l k)) ↔
        ∃ m n : ℤ, l=(m:ℝ)/g ∧ k=(n:ℝ)/g)
    (i j : VecR) (hi : i≠0) :
    ((∀ v, (normSq i)⁻¹ • star j (star i v)=
      fullOperator (quaternion s u t w) u w x y v) ∧
      InOriginalLattice i ∧ InOriginalLattice j) ↔
      ∃ m n : ℤ, i=genericMeshInput s u t w x y g m n ∧
        j=genericMeshOutput s u t w x y g m n := by
  rw [full_represented_pair_iff s u t w x y i j hb hbal hxy hi]
  constructor
  · rintro ⟨⟨l,k,rfl,rfl⟩,hli,hlj⟩
    obtain ⟨m,n,rfl,rfl⟩ := (hm l k).mp ⟨hli,hlj⟩
    exact ⟨m,n,rfl,rfl⟩
  · rintro ⟨m,n,rfl,rfl⟩
    exact ⟨⟨(m:ℝ)/g,(n:ℝ)/g,rfl,rfl⟩,(hm _ _).mpr ⟨m,n,rfl,rfl⟩⟩

theorem generic_mesh_norms (s u t w x y g : ℝ) (m n : ℤ)
    (hbal : s^2+t^2=2*(u^2+w^2))
    (hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) :
    normSq (genericMeshInput s u t w x y g m n)=
      (2*(u^2+w^2)/g^2)*((m:ℝ)^2+(n:ℝ)^2) ∧
    normSq (genericMeshOutput s u t w x y g m n)=
      (2*(u^2+w^2)/g^2)*((m:ℝ)^2+(n:ℝ)^2) := by
  constructor
  · rw [genericMeshInput,full_input_norm _ _ _ _ _ _ _ _ hbal hxy]
    ring
  · rw [genericMeshOutput,full_output_norm _ _ _ _ _ _ _ _ hbal hxy]
    ring

/-- The square-grid coefficient is the attained minimum over all nonzero
actual represented original-lattice returns, not a sampled norm. -/
theorem generic_return_minimum (s u t w x y g : ℝ) (hg : g≠0)
    (hb : quaternion s u t w≠0) (hbal : s^2+t^2=2*(u^2+w^2))
    (hxy : (u^2+w^2)*(6*x^2+3*y^2)=1)
    (hm : ∀ l k : ℝ,
      (InOriginalLattice (fullIn s u t w x y l k) ∧
        InOriginalLattice (fullOut s u t w x y l k)) ↔
        ∃ m n : ℤ, l=(m:ℝ)/g ∧ k=(n:ℝ)/g) :
    V139.IsReturnMinimum (fullOperator (quaternion s u t w) u w x y)
      (2*(u^2+w^2)/g^2) := by
  have hpos : 0<2*(u^2+w^2)/g^2 :=
    div_pos (mul_pos (by norm_num) (full_balanced_U_pos s u t w hb hbal)) (sq_pos_of_ne_zero hg)
  refine ⟨hpos,?_,?_⟩
  · let i := genericMeshInput s u t w x y g 1 0
    let j := genericMeshOutput s u t w x y g 1 0
    have hn : normSq i=2*(u^2+w^2)/g^2 := by
      simpa [i] using (generic_mesh_norms s u t w x y g 1 0 hbal hxy).1
    have hi : i≠0 := by
      intro hz
      rw [hz] at hn
      simp [normSq] at hn
      linarith
    obtain ⟨hrep,hli,hlj⟩ := (generic_lattice_return_iff s u t w x y g hb hbal hxy hm i j hi).mpr
      ⟨1,0,rfl,rfl⟩
    exact ⟨i,j,hi,hli,hlj,hrep,hn⟩
  · intro i j hi hli hlj hrep
    obtain ⟨m,n,him,_⟩ := (generic_lattice_return_iff s u t w x y g hb hbal hxy hm i j hi).mp
      ⟨hrep,hli,hlj⟩
    have hmn : m≠0 ∨ n≠0 := by
      by_contra hh
      push_neg at hh
      obtain ⟨rfl,rfl⟩ := hh
      simp [genericMeshInput,fullIn,slice] at him
      apply hi
      rw [him]
      funext z
      fin_cases z <;> rfl
    rw [him,(generic_mesh_norms s u t w x y g m n hbal hxy).1]
    exact le_mul_of_one_le_right (le_of_lt hpos) (V139.integer_pair_sq_ge_one m n hmn)

/-- Both ordered output labels are unique; no quotient by sign is taken. -/
theorem generic_mesh_labels_unique (s u t w x y g : ℝ) (hg : g≠0) (hs : s≠0)
    (m n m' n' : ℤ)
    (hi : genericMeshInput s u t w x y g m n=genericMeshInput s u t w x y g m' n')
    (hj : genericMeshOutput s u t w x y g m n=genericMeshOutput s u t w x y g m' n') :
    m=m' ∧ n=n' := by
  have h0 := congrFun hi 0
  have h1 := congrFun hj 0
  simp only [genericMeshInput,genericMeshOutput,fullIn,fullOut,slice,Matrix.cons_val_zero] at h0 h1
  have hm : (m:ℝ)/g=(m':ℝ)/g := neg_inj.mp (mul_right_cancel₀ hs h0)
  have hn : (n:ℝ)/g=(n':ℝ)/g := neg_inj.mp (mul_right_cancel₀ hs h1)
  constructor
  · exact_mod_cast (div_left_inj' hg).mp hm
  · exact_mod_cast (div_left_inj' hg).mp hn

end DesertOctavian.V141
