import Operator
import ConicArithmetic

namespace DesertOctavian.V137
open V134 V135

/-- The actual real conic equation supplied by positive-denominator integer labels. -/
theorem rational_conic_unit (P Q D : ℤ) (hD : 0 < D)
    (hcon : 6*P^2+3*Q^2=D^2) : 6*(P/D : ℝ)^2+3*(Q/D : ℝ)^2=1 := by
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hD
  have hc : 6*(P : ℝ)^2+3*(Q : ℝ)^2=(D : ℝ)^2 := by exact_mod_cast hcon
  field_simp
  exact hc

/-- Primitivity supplies the nonzero actual outer vector; it is not an extra premise. -/
theorem primitive_ck_outer_ne_zero (s u t : ℤ) (hbal : s^2+t^2=2*u^2)
    (hst : Int.gcd s t=1) : quaternion (s:ℝ) u t 0 ≠ 0 := by
  have hs := (primitive_balance_odd s u t hbal hst).1
  intro hz
  have hsr := congrFun hz 0
  simp only [quaternion, Matrix.cons_val_zero, Pi.zero_apply] at hsr
  have hsz : s=0 := by exact_mod_cast hsr
  omega

/-- Exact exhaustion of the original-lattice pairs representing the actual c_K
operator. Both integer parameters and the forced ordered output are retained. -/
theorem primitive_ck_represented_lattice_iff (s u t P Q D : ℤ) (i j : VecR)
    (hbal : s^2+t^2=2*u^2) (hst : Int.gcd s t=1)
    (hcon : 6*P^2+3*Q^2=D^2) (hD : 0<D) (hi : i ≠ 0) :
    (InOriginalLattice i ∧ InOriginalLattice j ∧
      ∀ v, (normSq i)⁻¹ • star j (star i v) =
        ckOperator (quaternion (s:ℝ) u t 0) (P/D) (Q/D) v) ↔
      ∃ m n : ℤ,
        i=ckIn (s:ℝ) u t (P/D) (Q/D)
          (conicMesh D u P Q*m) (conicMesh D u P Q*n) ∧
        j=ckOut (s:ℝ) u t (P/D) (Q/D)
          (conicMesh D u P Q*m) (conicMesh D u P Q*n) := by
  have hb := primitive_ck_outer_ne_zero s u t hbal hst
  have hbr : (s:ℝ)^2+(t:ℝ)^2=2*(u:ℝ)^2 := by exact_mod_cast hbal
  have hc := rational_conic_unit P Q D hD hcon
  constructor
  · rintro ⟨hiL,hjL,hr⟩
    obtain ⟨l,k,hil,hjk⟩ := (ck_represented_pair_iff _ _ _ _ _ i j hb hbr hc hi).mp hr
    rw [hil] at hiL
    rw [hjk] at hjL
    obtain ⟨m,n,hm,hn⟩ := (primitive_ck_pair_lattice_iff s u t P Q D l k hbal hst hD).mp
      ⟨hiL,hjL⟩
    exact ⟨m,n,by simpa only [hm,hn] using hil,by simpa only [hm,hn] using hjk⟩
  · rintro ⟨m,n,rfl,rfl⟩
    have hL := (primitive_ck_pair_lattice_iff s u t P Q D
      (conicMesh D u P Q*m) (conicMesh D u P Q*n) hbal hst hD).mpr ⟨m,n,rfl,rfl⟩
    exact ⟨hL.1,hL.2,ck_swap_operator _ _ _ _ _ _ _ hb hbr hc hi⟩

/-- The physical input norm at every integer point of the exact return mesh. -/
theorem ck_mesh_input_norm (s u t P Q D m n : ℤ)
    (hbal : s^2+t^2=2*u^2) (hcon : 6*P^2+3*Q^2=D^2) (hD : 0<D) :
    normSq (ckIn (s:ℝ) u t (P/D) (Q/D)
      (conicMesh D u P Q*m) (conicMesh D u P Q*n)) =
        2*(u:ℝ)^2*(conicMesh D u P Q)^2*((m:ℝ)^2+(n:ℝ)^2) := by
  have hb : (s:ℝ)^2+(t:ℝ)^2=2*(u:ℝ)^2 := by exact_mod_cast hbal
  rw [ck_input_norm _ _ _ _ _ _ _ hb (rational_conic_unit P Q D hD hcon)]
  ring

/-- The same exact physical norm for the forced output, preserving the pair. -/
theorem ck_mesh_output_norm (s u t P Q D m n : ℤ)
    (hbal : s^2+t^2=2*u^2) (hcon : 6*P^2+3*Q^2=D^2) (hD : 0<D) :
    normSq (ckOut (s:ℝ) u t (P/D) (Q/D)
      (conicMesh D u P Q*m) (conicMesh D u P Q*n)) =
        2*(u:ℝ)^2*(conicMesh D u P Q)^2*((m:ℝ)^2+(n:ℝ)^2) := by
  have hb : (s:ℝ)^2+(t:ℝ)^2=2*(u:ℝ)^2 := by exact_mod_cast hbal
  rw [ck_output_norm _ _ _ _ _ _ _ hb (rational_conic_unit P Q D hD hcon)]
  ring

noncomputable def ckMinimumNorm (D u P Q : ℤ) : ℝ :=
  2*(u:ℝ)^2*(conicMesh D u P Q)^2

theorem ckMinimumNorm_pos (s u t P Q D : ℤ)
    (hbal : s^2+t^2=2*u^2) (hst : Int.gcd s t=1) (hD : 0<D) :
    0 < ckMinimumNorm D u P Q := by
  have hb : (s:ℝ)^2+(t:ℝ)^2=2*(u:ℝ)^2 := by exact_mod_cast hbal
  have hu := ck_balanced_u_ne_zero _ _ _ (primitive_ck_outer_ne_zero s u t hbal hst) hb
  have hm := conicMesh_pos D u P Q hD
  unfold ckMinimumNorm
  positivity

private theorem integer_pair_sq_one (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    1 ≤ (m:ℝ)^2+(n:ℝ)^2 := by
  have hz : (1:ℤ) ≤ m^2+n^2 := by
    rcases hmn with hm | hn
    · have hp : 0 < m^2 := sq_pos_of_ne_zero hm
      nlinarith [sq_nonneg n]
    · have hp : 0 < n^2 := sq_pos_of_ne_zero hn
      nlinarith [sq_nonneg m]
  exact_mod_cast hz

/-- The zero integer pair is exactly the zero physical input. -/
theorem ck_mesh_input_ne_zero_iff (s u t P Q D m n : ℤ)
    (hbal : s^2+t^2=2*u^2) (hst : Int.gcd s t=1)
    (hcon : 6*P^2+3*Q^2=D^2) (hD : 0<D) :
    ckIn (s:ℝ) u t (P/D) (Q/D)
      (conicMesh D u P Q*m) (conicMesh D u P Q*n) ≠ 0 ↔ m ≠ 0 ∨ n ≠ 0 := by
  constructor
  · intro hi
    by_contra hn
    push_neg at hn
    rcases hn with ⟨rfl,rfl⟩
    apply hi
    ext a
    fin_cases a <;> simp [ckIn,slice]
  · intro hmn hi
    have hp := ckMinimumNorm_pos s u t P Q D hbal hst hD
    have hs := integer_pair_sq_one m n hmn
    have hz := (normSq_eq_zero_iff _).mpr hi
    rw [ck_mesh_input_norm s u t P Q D m n hbal hcon hD] at hz
    change ckMinimumNorm D u P Q * ((m:ℝ)^2+(n:ℝ)^2)=0 at hz
    nlinarith

/-- A lower bound over every nonzero actual represented original-lattice pair. -/
theorem ck_return_norm_lower_bound (s u t P Q D : ℤ) (i j : VecR)
    (hbal : s^2+t^2=2*u^2) (hst : Int.gcd s t=1)
    (hcon : 6*P^2+3*Q^2=D^2) (hD : 0<D)
    (hi : i ≠ 0) (hiL : InOriginalLattice i) (hjL : InOriginalLattice j)
    (hr : ∀ v, (normSq i)⁻¹ • star j (star i v) =
      ckOperator (quaternion (s:ℝ) u t 0) (P/D) (Q/D) v) :
    ckMinimumNorm D u P Q ≤ normSq i := by
  obtain ⟨m,n,rfl,rfl⟩ :=
    (primitive_ck_represented_lattice_iff s u t P Q D i j hbal hst hcon hD hi).mp
      ⟨hiL,hjL,hr⟩
  have hmn := (ck_mesh_input_ne_zero_iff s u t P Q D m n hbal hst hcon hD).mp hi
  have hs := integer_pair_sq_one m n hmn
  have hp := ckMinimumNorm_pos s u t P Q D hbal hst hD
  rw [ck_mesh_input_norm s u t P Q D m n hbal hcon hD]
  change ckMinimumNorm D u P Q ≤ ckMinimumNorm D u P Q * ((m:ℝ)^2+(n:ℝ)^2)
  nlinarith

/-- The least positive physical norm is attained, simultaneously for the actual
input and forced output, and bounds every nonzero represented lattice pair. -/
theorem ck_attained_least_return_norm (s u t P Q D : ℤ)
    (hbal : s^2+t^2=2*u^2) (hst : Int.gcd s t=1)
    (hcon : 6*P^2+3*Q^2=D^2) (hD : 0<D) :
    0 < ckMinimumNorm D u P Q ∧
    (∃ i j : VecR, i ≠ 0 ∧ j ≠ 0 ∧ InOriginalLattice i ∧ InOriginalLattice j ∧
      (∀ v, (normSq i)⁻¹ • star j (star i v) =
        ckOperator (quaternion (s:ℝ) u t 0) (P/D) (Q/D) v) ∧
      normSq i=ckMinimumNorm D u P Q ∧ normSq j=ckMinimumNorm D u P Q) ∧
    (∀ i j : VecR, i ≠ 0 → InOriginalLattice i → InOriginalLattice j →
      (∀ v, (normSq i)⁻¹ • star j (star i v) =
        ckOperator (quaternion (s:ℝ) u t 0) (P/D) (Q/D) v) →
      ckMinimumNorm D u P Q ≤ normSq i) := by
  have hp := ckMinimumNorm_pos s u t P Q D hbal hst hD
  refine ⟨hp,?_,?_⟩
  · let i := ckIn (s:ℝ) u t (P/D) (Q/D)
      (conicMesh D u P Q*(1:ℤ)) (conicMesh D u P Q*(0:ℤ))
    let j := ckOut (s:ℝ) u t (P/D) (Q/D)
      (conicMesh D u P Q*(1:ℤ)) (conicMesh D u P Q*(0:ℤ))
    have hi : i ≠ 0 := (ck_mesh_input_ne_zero_iff s u t P Q D 1 0 hbal hst hcon hD).mpr
      (Or.inl (by norm_num))
    have hni : normSq i=ckMinimumNorm D u P Q := by
      dsimp [i]
      rw [ck_mesh_input_norm s u t P Q D 1 0 hbal hcon hD]
      simp only [Int.cast_one,Int.cast_zero,one_pow,zero_pow (by decide : 2 ≠ 0),
        add_zero,mul_one,ckMinimumNorm]
    have hnj : normSq j=ckMinimumNorm D u P Q := by
      dsimp [j]
      rw [ck_mesh_output_norm s u t P Q D 1 0 hbal hcon hD]
      simp only [Int.cast_one,Int.cast_zero,one_pow,zero_pow (by decide : 2 ≠ 0),
        add_zero,mul_one,ckMinimumNorm]
    have hj : j ≠ 0 := by
      intro hz
      have hn := (normSq_eq_zero_iff j).mpr hz
      rw [hnj] at hn
      linarith
    have hh := (primitive_ck_represented_lattice_iff s u t P Q D i j hbal hst hcon hD hi).mpr
      ⟨1,0,rfl,rfl⟩
    exact ⟨i,j,hi,hj,hh.1,hh.2.1,hh.2.2,hni,hnj⟩
  · intro i j hi hiL hjL hr
    exact ck_return_norm_lower_bound s u t P Q D i j hbal hst hcon hD hi hiL hjL hr

/-- Negating the conic Q label changes the attained least norm by exactly nine,
with the two alternatives retaining which orientation has the larger minimum. -/
theorem opposite_ck_minimum_ratio (s u t P Q D : ℤ)
    (hbal : s^2+t^2=2*u^2) (hst : Int.gcd s t=1)
    (hcon : 6*P^2+3*Q^2=D^2) (hPQ : Int.gcd P Q=1) (hD : 0<D) :
    0 < ckMinimumNorm D u P Q ∧ 0 < ckMinimumNorm D u P (-Q) ∧
      (ckMinimumNorm D u P Q=9*ckMinimumNorm D u P (-Q) ∨
        ckMinimumNorm D u P (-Q)=9*ckMinimumNorm D u P Q) := by
  refine ⟨ckMinimumNorm_pos s u t P Q D hbal hst hD,
    ckMinimumNorm_pos s u t P (-Q) D hbal hst hD,?_⟩
  rcases opposite_conic_mesh_ratio s u t P Q D hbal hst hcon hPQ with h | h
  · left
    unfold ckMinimumNorm
    rw [h]
    ring
  · right
    unfold ckMinimumNorm
    rw [h]
    ring

end DesertOctavian.V137
