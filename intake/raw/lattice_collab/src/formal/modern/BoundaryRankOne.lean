import BoundaryPlane

namespace DesertOctavian.V139
open V133 V134 V137 V138

section Field
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Complete 2-by-2 rank-at-most-one factorization, including the zero matrix.
The four nonzero branches select entries 00,01,10,11 in that order. -/
theorem matrix_rank_one_iff (a b c d : K) :
    a*d=b*c ↔ ∃ p0 p1 q0 q1 : K,
      a=p0*q0 ∧ b=p0*q1 ∧ c=p1*q0 ∧ d=p1*q1 := by
  constructor
  · intro h
    by_cases ha : a=0
    · subst a
      by_cases hb : b=0
      · subst b
        by_cases hc : c=0
        · subst c
          by_cases hd : d=0
          · subst d; exact ⟨0,0,0,0,by simp⟩
          · exact ⟨0,d,0,1,by simp⟩
        · refine ⟨0,c,1,d/c,by simp,by simp,by simp,?_⟩
          field_simp
      · have hc : c=0 := (mul_eq_zero.mp (by simpa using h.symm)).resolve_left hb
        subst c
        exact ⟨b,d,0,1,by simp⟩
    · refine ⟨a,c,1,b/a,?_,?_,?_,?_⟩
      · simp
      · field_simp
      · simp
      · field_simp
        linear_combination h
  · rintro ⟨p0,p1,q0,q1,rfl,rfl,rfl,rfl⟩; ring

/-- The exact boundary cross equation is equivalent to factor labels over the
same coefficient field. No real or rational nonzero pivot is omitted. -/
theorem boundary_labels_iff (x y z k : K) :
    k*y+x*z=0 ↔ ∃ p0 p1 q0 q1 : K,
      z=3*p0*q0 ∧ k=(3/2)*p0*q1 ∧ y=p1*q0 ∧ x= -p1*q1/2 := by
  have hd : k*y+x*z=0 ↔ (z/3)*(-2*x)=(2*k/3)*y := by
    constructor <;> intro hh
    · linear_combination (-2/3:K)*hh
    · linear_combination (-3/2:K)*hh
  rw [hd,matrix_rank_one_iff]
  constructor
  · rintro ⟨p0,p1,q0,q1,hz,hk,hy,hx⟩
    refine ⟨p0,p1,q0,q1,?_,?_,hy,?_⟩
    · linear_combination 3*hz
    · linear_combination (3/2:K)*hk
    · linear_combination (-1/2:K)*hx
  · rintro ⟨p0,p1,q0,q1,hz,hk,hy,hx⟩
    refine ⟨p0,p1,q0,q1,?_,?_,hy,?_⟩
    · linear_combination (1/3:K)*hz
    · linear_combination (2/3:K)*hk
    · linear_combination (-2:K)*hx

/-- Arbitrary full boundary field units admit same-field factor labels. -/
theorem boundary_unit_factorization (u w x y z k : K)
    (hU : u^2+w^2 ≠ 0) (ha : FieldUnit (boundaryS u w x y z k)) :
    ∃ p0 p1 q0 q1 : K,
      boundaryS u w x y z k = planeMultiplier u w p0 p1 q0 q1 ∧
      (u^2+w^2)*normSq (planeP p0 p1)*normSq (planeQ q0 q1)=2 := by
  obtain ⟨_,hc⟩ := (boundaryS_field_unit_iff u w x y z k hU).mp ha
  obtain ⟨p0,p1,q0,q1,hz,hk,hy,hx⟩ := (boundary_labels_iff x y z k).mp hc
  have he : boundaryS u w x y z k = planeMultiplier u w p0 p1 q0 q1 := by
    simp only [planeMultiplier,hz,hk,hy,hx]
  exact ⟨p0,p1,q0,q1,he,(planeMultiplier_unit_iff u w p0 p1 q0 q1 hU).mp (he ▸ ha)⟩

/-- Coverage starts from the actual weighted scalar-adjoint kernel and full
field unit, rather than assuming a rank-one parametrization. -/
theorem actual_boundary_factorization (u t w : K) (a : Fin 8 → K)
    (hb : t^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0)
    (hs : ScalarSymmetric (normalizedConjugateOperator (quaternion 0 u t w) a))
    (ha : FieldUnit a) :
    ∃ p0 p1 q0 q1 : K, a = planeMultiplier u w p0 p1 q0 q1 ∧
      (t/2)^2*normSq (planeP p0 p1)*normSq (planeQ q0 q1)=1 := by
  have hb' : (0:K)^2+t^2=2*(u^2+w^2) := by simpa using hb
  have ht : t ≠ 0 := by
    intro ht
    have he : (2:K)*(u^2+w^2)=0 := by simpa [ht] using hb.symm
    exact hU ((mul_eq_zero.mp he).resolve_left (by norm_num))
  have hc := (actual_scalar_iff_constraints 0 u t w a hb' hU).mp hs
  obtain ⟨x,y,z,k,rfl⟩ := (s_zero_kernel_iff u t w a ht hU).mp hc
  obtain ⟨p0,p1,q0,q1,he,hu⟩ := boundary_unit_factorization u w x y z k hU ha
  exact ⟨p0,p1,q0,q1,he,plane_unit_norm_product u t w p0 p1 q0 q1 hb hu⟩

/-- Unit normalization rules out either zero factor, without excluding any
individual zero coordinate label. -/
theorem plane_factors_nonzero (t p0 p1 q0 q1 : K)
    (hu : (t/2)^2*normSq (planeP p0 p1)*normSq (planeQ q0 q1)=1) :
    (p0 ≠ 0 ∨ p1 ≠ 0) ∧ (q0 ≠ 0 ∨ q1 ≠ 0) := by
  constructor
  · by_contra hh
    push_neg at hh
    rcases hh with ⟨rfl,rfl⟩
    simp [planeP_norm] at hu
  · by_contra hh
    push_neg at hh
    rcases hh with ⟨rfl,rfl⟩
    simp [planeQ_norm] at hu

/-- Rational rescaling changes neither the multiplier nor its represented
input/output pair, after the corresponding coefficient change. -/
theorem plane_rescaling (c t u w p0 p1 q0 q1 l k : K) (hc : c ≠ 0) :
    planeMultiplier u w (c*p0) (c*p1) (q0/c) (q1/c) = planeMultiplier u w p0 p1 q0 q1 ∧
    planeIn (c*p0) (c*p1) (q0/c) (q1/c) (l/c) (c*k) = planeIn p0 p1 q0 q1 l k ∧
    planeOut t (c*p0) (c*p1) (q0/c) (q1/c) (l/c) (c*k) = planeOut t p0 p1 q0 q1 l k := by
  constructor
  · unfold planeMultiplier
    congr 1 <;> field_simp
  constructor
  · funext n
    fin_cases n <;> simp [planeIn,planeP,planeQ] <;> field_simp
  · funext n
    fin_cases n <;> simp only [planeOut,planeP,planeQ,normSq,Pi.smul_apply,Pi.sub_apply,
      smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
      Fin.reduceFinMk,Fin.isValue,mul_zero]
      <;> field_simp <;> ring

end Field

/-- Complete real pair theorem for every actual boundary kernel field unit. -/
theorem actual_boundary_represented_pairs (u t w : ℝ) (a : VecR)
    (hb : t^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0)
    (hs : ScalarSymmetric (normalizedConjugateOperator (quaternion 0 u t w) a))
    (ha : FieldUnit a) :
    ∃ p0 p1 q0 q1 : ℝ, a = planeMultiplier u w p0 p1 q0 q1 ∧
      (t/2)^2*normSq (planeP p0 p1)*normSq (planeQ q0 q1)=1 ∧
      ∀ i j : VecR, i ≠ 0 →
        ((∀ v, (normSq i)⁻¹ • star j (star i v) =
          normalizedConjugateOperator (quaternion 0 u t w) a v) ↔
          ∃ l k : ℝ, i = planeIn p0 p1 q0 q1 l k ∧ j = planeOut t p0 p1 q0 q1 l k) := by
  obtain ⟨p0,p1,q0,q1,he,hu⟩ := actual_boundary_factorization u t w a hb hU hs ha
  refine ⟨p0,p1,q0,q1,he,hu,?_⟩
  rw [he] at ha ⊢
  intro i j hi
  exact boundary_represented_pair_iff u t w p0 p1 q0 q1 i j hb hU ha hi


/-- Coordinatewise rational embedding; physical lattice scaling remains external. -/
def planeRatCast (v : Fin 8 → ℚ) : VecR := fun n => (v n : ℝ)

theorem planeRatCast_injective : Function.Injective planeRatCast := by
  intro a b hh
  funext n
  exact Rat.cast_injective (congrFun hh n)

theorem planeRatCast_in (p0 p1 q0 q1 l k : ℚ) :
    planeRatCast (planeIn p0 p1 q0 q1 l k) =
      planeIn (p0:ℝ) (p1:ℝ) (q0:ℝ) (q1:ℝ) (l:ℝ) (k:ℝ) := by
  funext n
  fin_cases n <;> simp [planeRatCast,planeIn,planeP,planeQ]

theorem planeRatCast_out (t p0 p1 q0 q1 l k : ℚ) :
    planeRatCast (planeOut t p0 p1 q0 q1 l k) =
      planeOut (t:ℝ) (p0:ℝ) (p1:ℝ) (q0:ℝ) (q1:ℝ) (l:ℝ) (k:ℝ) := by
  funext n
  fin_cases n <;> simp [planeRatCast,planeOut,planeP,planeQ,normSq]

/-- Every real coefficient of a rational vector in this disjoint rational
plane is rational. Each factor uses its first available nonzero coordinate. -/
theorem rational_plane_coefficients (p0 p1 q0 q1 : ℚ) (i : Fin 8 → ℚ) (l k : ℝ)
    (hp : p0 ≠ 0 ∨ p1 ≠ 0) (hq : q0 ≠ 0 ∨ q1 ≠ 0)
    (hi : planeRatCast i = planeIn (p0:ℝ) (p1:ℝ) (q0:ℝ) (q1:ℝ) l k) :
    ∃ lr kr : ℚ, l=(lr:ℝ) ∧ k=(kr:ℝ) := by
  have hl : ∃ lr : ℚ, l=(lr:ℝ) := by
    rcases hp with hp | hp
    · refine ⟨i 2/p0,?_⟩
      have hp' : (p0:ℝ) ≠ 0 := by exact_mod_cast hp
      push_cast
      apply (eq_div_iff hp').mpr
      simpa [planeRatCast,planeIn,planeP,planeQ] using (congrFun hi 2).symm
    · refine ⟨i 4/p1,?_⟩
      have hp' : (p1:ℝ) ≠ 0 := by exact_mod_cast hp
      push_cast
      apply (eq_div_iff hp').mpr
      simpa [planeRatCast,planeIn,planeP,planeQ] using (congrFun hi 4).symm
  have hk : ∃ kr : ℚ, k=(kr:ℝ) := by
    rcases hq with hq | hq
    · refine ⟨i 3/q0,?_⟩
      have hq' : (q0:ℝ) ≠ 0 := by exact_mod_cast hq
      push_cast
      apply (eq_div_iff hq').mpr
      simpa [planeRatCast,planeIn,planeP,planeQ] using (congrFun hi 3).symm
    · refine ⟨i 6/q1,?_⟩
      have hq' : (q1:ℝ) ≠ 0 := by exact_mod_cast hq
      push_cast
      apply (eq_div_iff hq').mpr
      simpa [planeRatCast,planeIn,planeP,planeQ] using (congrFun hi 6).symm
  obtain ⟨lr,hlr⟩ := hl
  obtain ⟨kr,hkr⟩ := hk
  exact ⟨lr,kr,hlr,hkr⟩

/-- Rational represented inputs and outputs have rational plane labels;
real Gram completeness introduces no hidden irrational coefficient. -/
theorem rational_represented_pair_iff (t p0 p1 q0 q1 : ℚ) (i j : Fin 8 → ℚ)
    (hu : (t/2)^2*normSq (planeP p0 p1)*normSq (planeQ q0 q1)=1)
    (hi : planeRatCast i ≠ 0) :
    (∀ v, (normSq (planeRatCast i))⁻¹ • star (planeRatCast j) (star (planeRatCast i) v) =
      planeOperator (t:ℝ) (p0:ℝ) (p1:ℝ) (q0:ℝ) (q1:ℝ) v) ↔
      ∃ l k : ℚ, i = planeIn p0 p1 q0 q1 l k ∧ j = planeOut t p0 p1 q0 q1 l k := by
  have hu' : ((t:ℝ)/2)^2*normSq (planeP (p0:ℝ) (p1:ℝ))*
      normSq (planeQ (q0:ℝ) (q1:ℝ))=1 := by
    rw [planeP_norm,planeQ_norm] at hu ⊢
    exact_mod_cast hu
  rw [plane_represented_pair_iff _ _ _ _ _ _ _ hu' hi]
  constructor
  · rintro ⟨l,k,hi',hj'⟩
    obtain ⟨hp,hq⟩ := plane_factors_nonzero t p0 p1 q0 q1 hu
    obtain ⟨lr,kr,rfl,rfl⟩ := rational_plane_coefficients p0 p1 q0 q1 i l k hp hq hi'
    exact ⟨lr,kr,planeRatCast_injective (hi'.trans (planeRatCast_in _ _ _ _ _ _).symm),
      planeRatCast_injective (hj'.trans (planeRatCast_out _ _ _ _ _ _ _).symm)⟩
  · rintro ⟨l,k,rfl,rfl⟩
    exact ⟨(l:ℝ),(k:ℝ),planeRatCast_in _ _ _ _ _ _,planeRatCast_out _ _ _ _ _ _ _⟩

end DesertOctavian.V139
