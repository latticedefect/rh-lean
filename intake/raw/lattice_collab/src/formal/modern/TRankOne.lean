import TPlane

namespace DesertOctavian.V140
open V133 V134 V137 V138 V139

section Field
variable {K : Type*} [Field K] [CharZero K]

/-- The exact boundary cross equation is equivalent to factor labels over the
same coefficient field. No real or rational nonzero pivot is omitted. -/
theorem t_boundary_labels_iff (x y z k : K) :
    2*k*x+y*z=0 ↔ ∃ p0 p1 q0 q1 : K,
      y=p0*q0 ∧ k=3*p0*q1 ∧ x= -p1*q0/2 ∧ z=3*p1*q1 := by
  have hd : 2*k*x+y*z=0 ↔ y*(z/3)=(k/3)*(-2*x) := by
    constructor <;> intro hh
    · linear_combination (1/3:K)*hh
    · linear_combination (3:K)*hh
  rw [hd,matrix_rank_one_iff]
  constructor
  · rintro ⟨p0,p1,q0,q1,hy,hk,hx,hz⟩
    refine ⟨p0,p1,q0,q1,hy,?_,?_,?_⟩
    · linear_combination 3*hk
    · linear_combination (-1/2:K)*hx
    · linear_combination 3*hz
  · rintro ⟨p0,p1,q0,q1,hy,hk,hx,hz⟩
    refine ⟨p0,p1,q0,q1,hy,?_,?_,?_⟩
    · linear_combination (1/3:K)*hk
    · linear_combination (-2:K)*hx
    · linear_combination (1/3:K)*hz

/-- Arbitrary full boundary field units admit same-field factor labels. -/
theorem t_boundary_unit_factorization (u w x y z k : K)
    (hU : u^2+w^2 ≠ 0) (ha : FieldUnit (boundaryT u w x y z k)) :
    ∃ p0 p1 q0 q1 : K,
      boundaryT u w x y z k = tMultiplier u w p0 p1 q0 q1 ∧
      (u^2+w^2)*normSq (tP p0 p1)*normSq (tQ q0 q1)=2 := by
  obtain ⟨_,hc⟩ := (boundaryT_field_unit_iff u w x y z k hU).mp ha
  obtain ⟨p0,p1,q0,q1,hy,hk,hx,hz⟩ := (t_boundary_labels_iff x y z k).mp hc
  have he : boundaryT u w x y z k = tMultiplier u w p0 p1 q0 q1 := by
    simp only [tMultiplier,hz,hk,hy,hx]
  exact ⟨p0,p1,q0,q1,he,(tMultiplier_unit_iff u w p0 p1 q0 q1 hU).mp (he ▸ ha)⟩

/-- Coverage starts from the actual weighted scalar-adjoint kernel and full
field unit, rather than assuming a rank-one parametrization. -/
theorem t_actual_factorization (s u w : K) (a : Fin 8 → K)
    (hb : s^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0)
    (hs : ScalarSymmetric (normalizedConjugateOperator (quaternion s u 0 w) a))
    (ha : FieldUnit a) :
    ∃ p0 p1 q0 q1 : K, a = tMultiplier u w p0 p1 q0 q1 ∧
      (s/2)^2*normSq (tP p0 p1)*normSq (tQ q0 q1)=1 := by
  have hb' : s^2+(0:K)^2=2*(u^2+w^2) := by simpa using hb
  have ht : s ≠ 0 := by
    intro ht
    have he : (2:K)*(u^2+w^2)=0 := by simpa [ht] using hb.symm
    exact hU ((mul_eq_zero.mp he).resolve_left (by norm_num))
  have hc := (actual_scalar_iff_constraints s u 0 w a hb' hU).mp hs
  obtain ⟨x,y,z,k,rfl⟩ := (t_zero_kernel_iff s u w a ht hU).mp hc
  obtain ⟨p0,p1,q0,q1,he,hu⟩ := t_boundary_unit_factorization u w x y z k hU ha
  exact ⟨p0,p1,q0,q1,he,t_unit_norm_product s u w p0 p1 q0 q1 hb hu⟩

/-- Unit normalization rules out either zero factor, without excluding any
individual zero coordinate label. -/
theorem t_factors_nonzero (s p0 p1 q0 q1 : K)
    (hu : (s/2)^2*normSq (tP p0 p1)*normSq (tQ q0 q1)=1) :
    (p0 ≠ 0 ∨ p1 ≠ 0) ∧ (q0 ≠ 0 ∨ q1 ≠ 0) := by
  constructor
  · by_contra hh
    push_neg at hh
    rcases hh with ⟨rfl,rfl⟩
    simp [tP_norm] at hu
  · by_contra hh
    push_neg at hh
    rcases hh with ⟨rfl,rfl⟩
    simp [tQ_norm] at hu

/-- Rational rescaling changes neither the multiplier nor its represented
input/output pair, after the corresponding coefficient change. -/
theorem t_rescaling (c s u w p0 p1 q0 q1 l k : K) (hc : c ≠ 0) :
    tMultiplier u w (c*p0) (c*p1) (q0/c) (q1/c) = tMultiplier u w p0 p1 q0 q1 ∧
    tIn (c*p0) (c*p1) (q0/c) (q1/c) (l/c) (c*k) = tIn p0 p1 q0 q1 l k ∧
    tOut s (c*p0) (c*p1) (q0/c) (q1/c) (l/c) (c*k) = tOut s p0 p1 q0 q1 l k := by
  constructor
  · unfold tMultiplier
    congr 1 <;> field_simp
  constructor
  · funext n
    fin_cases n <;> simp [tIn,tP,tQ] <;> field_simp
  · funext n
    fin_cases n <;> simp only [tOut,tP,tQ,octConj,normSq,Pi.smul_apply,Pi.add_apply,
      smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
      Fin.reduceFinMk,Fin.isValue,mul_zero]
      <;> field_simp <;> ring

end Field

/-- Complete real pair theorem for every actual boundary kernel field unit. -/
theorem t_actual_represented_pairs (s u w : ℝ) (a : VecR)
    (hb : s^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0)
    (hs : ScalarSymmetric (normalizedConjugateOperator (quaternion s u 0 w) a))
    (ha : FieldUnit a) :
    ∃ p0 p1 q0 q1 : ℝ, a = tMultiplier u w p0 p1 q0 q1 ∧
      (s/2)^2*normSq (tP p0 p1)*normSq (tQ q0 q1)=1 ∧
      ∀ i j : VecR, i ≠ 0 →
        ((∀ v, (normSq i)⁻¹ • star j (star i v) =
          normalizedConjugateOperator (quaternion s u 0 w) a v) ↔
          ∃ l k : ℝ, i = tIn p0 p1 q0 q1 l k ∧ j = tOut s p0 p1 q0 q1 l k) := by
  obtain ⟨p0,p1,q0,q1,he,hu⟩ := t_actual_factorization s u w a hb hU hs ha
  refine ⟨p0,p1,q0,q1,he,hu,?_⟩
  rw [he] at ha ⊢
  intro i j hi
  exact t_boundary_represented_pair_iff s u w p0 p1 q0 q1 i j hb hU ha hi


/-- Coordinatewise rational embedding; physical lattice scaling remains external. -/
def tRatCast (v : Fin 8 → ℚ) : VecR := fun n => (v n : ℝ)

theorem tRatCast_injective : Function.Injective tRatCast := by
  intro a b hh
  funext n
  exact Rat.cast_injective (congrFun hh n)

theorem tRatCast_in (p0 p1 q0 q1 l k : ℚ) :
    tRatCast (tIn p0 p1 q0 q1 l k) =
      tIn (p0:ℝ) (p1:ℝ) (q0:ℝ) (q1:ℝ) (l:ℝ) (k:ℝ) := by
  funext n
  fin_cases n <;> simp [tRatCast,tIn,tP,tQ]

theorem tRatCast_out (s p0 p1 q0 q1 l k : ℚ) :
    tRatCast (tOut s p0 p1 q0 q1 l k) =
      tOut (s:ℝ) (p0:ℝ) (p1:ℝ) (q0:ℝ) (q1:ℝ) (l:ℝ) (k:ℝ) := by
  funext n
  fin_cases n <;> simp [tRatCast,tOut,tP,tQ,octConj,normSq]

/-- Every real coefficient of a rational vector in this disjoint rational
plane is rational. Each factor uses its first available nonzero coordinate. -/
theorem t_rational_coefficients (p0 p1 q0 q1 : ℚ) (i : Fin 8 → ℚ) (l k : ℝ)
    (hp : p0 ≠ 0 ∨ p1 ≠ 0) (hq : q0 ≠ 0 ∨ q1 ≠ 0)
    (hi : tRatCast i = tIn (p0:ℝ) (p1:ℝ) (q0:ℝ) (q1:ℝ) l k) :
    ∃ lr kr : ℚ, l=(lr:ℝ) ∧ k=(kr:ℝ) := by
  have hl : ∃ lr : ℚ, l=(lr:ℝ) := by
    rcases hp with hp | hp
    · refine ⟨i 3/p0,?_⟩
      have hp' : (p0:ℝ) ≠ 0 := by exact_mod_cast hp
      push_cast
      apply (eq_div_iff hp').mpr
      simpa [tRatCast,tIn,tP,tQ] using (congrFun hi 3).symm
    · refine ⟨i 6/p1,?_⟩
      have hp' : (p1:ℝ) ≠ 0 := by exact_mod_cast hp
      push_cast
      apply (eq_div_iff hp').mpr
      simpa [tRatCast,tIn,tP,tQ] using (congrFun hi 6).symm
  have hk : ∃ kr : ℚ, k=(kr:ℝ) := by
    rcases hq with hq | hq
    · refine ⟨i 0/q0,?_⟩
      have hq' : (q0:ℝ) ≠ 0 := by exact_mod_cast hq
      push_cast
      apply (eq_div_iff hq').mpr
      simpa [tRatCast,tIn,tP,tQ] using (congrFun hi 0).symm
    · refine ⟨i 7/q1,?_⟩
      have hq' : (q1:ℝ) ≠ 0 := by exact_mod_cast hq
      push_cast
      apply (eq_div_iff hq').mpr
      simpa [tRatCast,tIn,tP,tQ] using (congrFun hi 7).symm
  obtain ⟨lr,hlr⟩ := hl
  obtain ⟨kr,hkr⟩ := hk
  exact ⟨lr,kr,hlr,hkr⟩

/-- Rational represented inputs and outputs have rational plane labels;
real Gram completeness introduces no hidden irrational coefficient. -/
theorem t_rational_represented_pair_iff (s p0 p1 q0 q1 : ℚ) (i j : Fin 8 → ℚ)
    (hu : (s/2)^2*normSq (tP p0 p1)*normSq (tQ q0 q1)=1)
    (hi : tRatCast i ≠ 0) :
    (∀ v, (normSq (tRatCast i))⁻¹ • star (tRatCast j) (star (tRatCast i) v) =
      tOperator (s:ℝ) (p0:ℝ) (p1:ℝ) (q0:ℝ) (q1:ℝ) v) ↔
      ∃ l k : ℚ, i = tIn p0 p1 q0 q1 l k ∧ j = tOut s p0 p1 q0 q1 l k := by
  have hu' : ((s:ℝ)/2)^2*normSq (tP (p0:ℝ) (p1:ℝ))*
      normSq (tQ (q0:ℝ) (q1:ℝ))=1 := by
    rw [tP_norm,tQ_norm] at hu ⊢
    exact_mod_cast hu
  rw [t_represented_pair_iff _ _ _ _ _ _ _ hu' hi]
  constructor
  · rintro ⟨l,k,hi',hj'⟩
    obtain ⟨hp,hq⟩ := t_factors_nonzero s p0 p1 q0 q1 hu
    obtain ⟨lr,kr,rfl,rfl⟩ := t_rational_coefficients p0 p1 q0 q1 i l k hp hq hi'
    exact ⟨lr,kr,tRatCast_injective (hi'.trans (tRatCast_in _ _ _ _ _ _).symm),
      tRatCast_injective (hj'.trans (tRatCast_out _ _ _ _ _ _ _).symm)⟩
  · rintro ⟨l,k,rfl,rfl⟩
    exact ⟨(l:ℝ),(k:ℝ),tRatCast_in _ _ _ _ _ _,tRatCast_out _ _ _ _ _ _ _⟩

end DesertOctavian.V140
