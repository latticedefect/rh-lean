import TNormalization

namespace DesertOctavian.V140
open V133 V134 V135 V137 V138 V139

noncomputable def tPrimitiveIn (A C B D : ℤ) (l k : ℝ) : VecR :=
  l • tPrimitiveP A C + k • tPrimitiveQ B D

/-- The plus sign and the conjugated Q factor are literal output data. -/
noncomputable def tPrimitiveSwap (A C B D : ℤ) (r l k : ℝ) : VecR :=
  (k/r) • tPrimitiveP A C + (r*l) • octConj (tPrimitiveQ B D)

theorem tPrimitiveIn_norm (A C B D : ℤ) (l k : ℝ) :
    normSq (tPrimitiveIn A C B D l k) =
      l^2*(tPNorm A C : ℝ)+k^2*(tQNorm B D : ℝ) :=
  t_primitive_plane_norm A C B D l k

/-- Complete represented pairs for the primitive operator, without a plane-input premise. -/
theorem t_primitive_represented_pair_iff (A C B D : ℤ) (c r : ℝ) (i j : VecR)
    (hu : c^2*(tPNorm A C : ℝ)*(tQNorm B D : ℝ)=1)
    (hr : r=c*(tPNorm A C : ℝ)) (hr0 : r ≠ 0) (hi : i ≠ 0) :
    (∀ v, (normSq i)⁻¹ • star j (star i v) =
      c • star (tPrimitiveP A C) (star (tPrimitiveQ B D) v)) ↔
      ∃ l k : ℝ, i=tPrimitiveIn A C B D l k ∧ j=tPrimitiveSwap A C B D r l k := by
  have hP : tP ((A:ℝ)/3) ((C:ℝ)-2*(A:ℝ)/3) = tPrimitiveP A C := rfl
  have hQ : tQ (B:ℝ) (D:ℝ) = tPrimitiveQ B D := rfl
  have hh : 2*c/2=c := by ring
  have hu' : (2*c/2)^2*normSq (tP ((A:ℝ)/3) ((C:ℝ)-2*(A:ℝ)/3))*
      normSq (tQ (B:ℝ) (D:ℝ))=1 := by
    simpa only [hh,hP,hQ,tPrimitiveP_norm,tPrimitiveQ_norm] using hu
  have hIn (l k : ℝ) : tIn ((A:ℝ)/3) ((C:ℝ)-2*(A:ℝ)/3)
      (B:ℝ) (D:ℝ) l k=tPrimitiveIn A C B D l k := rfl
  have hOut (l k : ℝ) : tOut (2*c) ((A:ℝ)/3) ((C:ℝ)-2*(A:ℝ)/3)
      (B:ℝ) (D:ℝ) l k=tPrimitiveSwap A C B D r l k := by
    have hcoef : c*(k*(tQNorm B D : ℝ))=k/r := by
      apply (eq_div_iff hr0).mpr
      rw [hr]
      linear_combination k*hu
    have hcoef' : c*(l*(tPNorm A C : ℝ))=r*l := by rw [hr]; ring
    rw [tOut,hh,hP,hQ,tPrimitiveP_norm,tPrimitiveQ_norm,
      smul_add,smul_smul,smul_smul,hcoef,hcoef']
    rfl
  have hp := t_represented_pair_iff (2*c) ((A:ℝ)/3) ((C:ℝ)-2*(A:ℝ)/3)
    (B:ℝ) (D:ℝ) i j hu' hi
  simpa only [tOperator_apply,hh,hP,hQ,hIn,hOut] using hp

/-- The output norm uses the original physical norm despite the Q reflection. -/
theorem tPrimitiveSwap_norm (A C B D : ℤ) (r l k : ℝ)
    (hr : r^2*(tQNorm B D : ℝ)=(tPNorm A C : ℝ)) (hr0 : r ≠ 0) :
    normSq (tPrimitiveSwap A C B D r l k) = normSq (tPrimitiveIn A C B D l k) := by
  have hout : normSq (tPrimitiveSwap A C B D r l k) =
      (k/r)^2*(tPNorm A C:ℝ)+(r*l)^2*(tQNorm B D:ℝ) := by
    simp only [tPrimitiveSwap,tPrimitiveP,tPrimitiveQ,tSlice,normSq,octConj,tPNorm,tQNorm,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val]
    push_cast
    ring
  rw [hout,tPrimitiveIn_norm,← hr]
  field_simp
  ring

/-- Reflection of the last coordinate identifies output membership with the
original input lattice at the positive reciprocal-swap coordinates. -/
theorem tPrimitiveSwap_lattice_iff (A C B D : ℤ) (r l k : ℝ) :
    InOriginalLattice (tPrimitiveSwap A C B D r l k) ↔
      InOriginalLattice (tPrimitiveIn A C B D (k/r) (r*l)) := by
  have hout : tPrimitiveSwap A C B D r l k =
      tSlice (r*l*B) ((k/r)*A/3) ((k/r)*C-2*((k/r)*A)/3) (-(r*l*D)) := by
    funext n
    fin_cases n <;> simp [tPrimitiveSwap,tPrimitiveP,tPrimitiveQ,tSlice,octConj] <;> ring
  have hin : tPrimitiveIn A C B D (k/r) (r*l) =
      tSlice (r*l*B) ((k/r)*A/3) ((k/r)*C-2*((k/r)*A)/3) (r*l*D) := by
    funext n
    fin_cases n <;> simp [tPrimitiveIn,tPrimitiveP,tPrimitiveQ,tSlice] <;> ring
  rw [hout,hin,t_slice_reflection_lattice_iff]

/-- Primitive normalization and complete represented-pair coverage begin with
an arbitrary actual rational multiplier, retaining the reduced signed ratio. -/
theorem t_actual_primitive_represented_pairs (s u w : ℚ) (a : Fin 8 → ℚ)
    (hb : s^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0)
    (hs : ScalarSymmetric (normalizedConjugateOperator (quaternion s u 0 w) a))
    (ha : FieldUnit a) :
    ∃ A C B D N d : ℤ,
      Int.gcd A C=1 ∧ Int.gcd B D=1 ∧ Int.gcd N d=1 ∧ N≠0 ∧ 0<d ∧
      tPNorm A C*d^2=tQNorm B D*N^2 ∧ ∃ c : ℚ,
      c^2*(tPNorm A C:ℚ)*(tQNorm B D:ℚ)=1 ∧
      (N:ℚ)/d=c*(tPNorm A C:ℚ) ∧
      ∀ i j : VecR, i≠0 →
        ((∀ v, (normSq i)⁻¹ • star j (star i v) = normalizedConjugateOperator
          (tRatCast (quaternion s u 0 w)) (tRatCast a) v) ↔
          ∃ l k : ℝ, i=tPrimitiveIn A C B D l k ∧
            j=tPrimitiveSwap A C B D ((N:ℝ)/d) l k) := by
  obtain ⟨A,C,B,D,N,d,hAC,hBD,hNd,hN,hd,hbal,c,hc,hr,hop⟩ :=
    t_actual_primitive_normalization s u w a hb hU hs ha
  refine ⟨A,C,B,D,N,d,hAC,hBD,hNd,hN,hd,hbal,c,hc,hr,?_⟩
  intro i j hi
  have hc' : (c:ℝ)^2*(tPNorm A C:ℝ)*(tQNorm B D:ℝ)=1 := by exact_mod_cast hc
  have hr' : (N:ℝ)/d=(c:ℝ)*(tPNorm A C:ℝ) := by exact_mod_cast hr
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  simp_rw [hop]
  exact t_primitive_represented_pair_iff A C B D (c:ℝ) ((N:ℝ)/d) i j
    hc' hr' (div_ne_zero hN' hd') hi

end DesertOctavian.V140
