-- VENDORED from intake/raw/plans_2026-10-31/ricci/CMOrders.lean@39fc6d6 (namespace RH.Thesis.Ricci.CMOrders; lines 136-569, its private FLTPortCopy copy of the FLT definitions left out): the module laid out at Gate A as Plans.Oct31.CMOrders, minus the
-- declarations frozen in ['Def_RH_Thesis_Ricci_CMOrders'], namespaces {'CFSG': 'RH.CFSG'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit17. Do not edit; regenerate.
import Vendor.Oct31.FLTQuat
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Definitions.Def_QuaternionAlgebra_Order
import Definitions.Def_QuaternionAlgebra_ReducedNorm
import Definitions.Def_RH_Thesis_Ricci_CMOrders
import Definitions.Def_Submodule_FiniteAdeleBox

namespace RH.Thesis.Ricci.CMOrders

open scoped Quaternion
open _root_.QuaternionAlgebra

/-! ## (A) `j = 0`, `p = 3m + 2` -/
















theorem e0_eq_one (m : ℤ) : e0 m = 1 := by ext <;> simp [e0]

/-- The general product in `O₀`, as an explicit `ℤ`-combination of the basis. -/
theorem mul_formula0 (m a b c d A B C D : ℤ) :
    (a • e0 m + b • e1 m + c • e2 m + d • e3 m) * (A • e0 m + B • e1 m + C • e2 m + D • e3 m) =
      (-3*m*c*C - m*d*C - 2*m*c*D - m*d*D + a*A - b*B - c*B - d*B + b*C - 2*c*C - 2*c*D - d*D) • e0 m
      + (-m*d*C + m*c*D + b*A + a*B + b*B + 2*c*B + d*B - 2*b*C - 2*d*C - b*D + 2*c*D) • e1 m
      + (c*A + 2*c*B + d*B + a*C - b*C - d*C - b*D + c*D) • e2 m
      + (d*A - 3*c*B - d*B + 3*b*C + 2*d*C + a*D + 2*b*D - 2*c*D) • e3 m := by
  ext <;> simp [e0, e1, e2, e3] <;> push_cast <;> ring

theorem memO0_one (m : ℤ) : memO0 (1 : BA m) := ⟨1, 0, 0, 0, by ext <;> simp [e0, e1, e2, e3]⟩

theorem memO0_zero_vendored (m : ℤ) : memO0 (0 : BA m) := ⟨0, 0, 0, 0, by simp⟩

theorem memO0_add_vendored {m : ℤ} {x y : BA m} (hx : memO0 x) (hy : memO0 y) : memO0 (x + y) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨A, B, C, D, rfl⟩ := hy
  exact ⟨a + A, b + B, c + C, d + D, by simp only [add_smul]; abel⟩

theorem memO0_neg {m : ℤ} {x : BA m} (hx : memO0 x) : memO0 (-x) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  exact ⟨-a, -b, -c, -d, by simp only [neg_smul, neg_add]⟩

theorem memO0_sub {m : ℤ} {x y : BA m} (hx : memO0 x) (hy : memO0 y) : memO0 (x - y) := by
  rw [sub_eq_add_neg]; exact memO0_add_vendored hx (memO0_neg hy)

theorem memO0_mul {m : ℤ} {x y : BA m} (hx : memO0 x) (hy : memO0 y) : memO0 (x * y) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨A, B, C, D, rfl⟩ := hy
  rw [mul_formula0]
  exact ⟨_, _, _, _, rfl⟩

theorem memO0_e0_vendored (m : ℤ) : memO0 (e0 m) := ⟨1, 0, 0, 0, by simp⟩
theorem memO0_e1_vendored (m : ℤ) : memO0 (e1 m) := ⟨0, 1, 0, 0, by simp⟩
theorem memO0_e2_vendored (m : ℤ) : memO0 (e2 m) := ⟨0, 0, 1, 0, by simp⟩
theorem memO0_e3_vendored (m : ℤ) : memO0 (e3 m) := ⟨0, 0, 0, 1, by simp⟩


/-! ### `Λ₀ = span_ℤ {e₀, e₁, e₂, e₃}` and `IsOrder Λ₀` -/




theorem mem_Lam0_vendored {m : ℤ} {x : BA m} : x ∈ Lam0 m ↔ memO0 x := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun x _ => memO0 x) ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl | rfl | rfl)
      exacts [memO0_e0_vendored m, memO0_e1_vendored m, memO0_e2_vendored m, memO0_e3_vendored m]
    · exact memO0_zero_vendored m
    · intro x y _ _ hx hy; exact memO0_add_vendored hx hy
    · intro c x _ hx
      obtain ⟨a, b, c', d, rfl⟩ := hx
      exact ⟨c * a, c * b, c * c', c * d, by simp only [smul_add, smul_smul]⟩
  · rintro ⟨a, b, c, d, rfl⟩
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem e0_mem_Lam0 (m : ℤ) : e0 m ∈ Lam0 m := mem_Lam0_vendored.2 (memO0_e0_vendored m)
theorem e1_mem_Lam0 (m : ℤ) : e1 m ∈ Lam0 m := mem_Lam0_vendored.2 (memO0_e1_vendored m)
theorem e2_mem_Lam0 (m : ℤ) : e2 m ∈ Lam0 m := mem_Lam0_vendored.2 (memO0_e2_vendored m)
theorem e3_mem_Lam0 (m : ℤ) : e3 m ∈ Lam0 m := mem_Lam0_vendored.2 (memO0_e3_vendored m)

/-- Every rational quaternion is a `ℚ`-combination of `e₀ … e₃`. -/
theorem eq_rat_comb0 (m : ℤ) (x : BA m) :
    x = (x.re - (2 * x.imI - 2 * x.imK + 2 * x.imJ) / 2) • e0 m + (2 * x.imI - 2 * x.imK + 2 * x.imJ) • e1 m
      + (2 * x.imJ) • e2 m + (3 * (x.imK - x.imJ)) • e3 m := by
  ext <;> simp [e0, e1, e2, e3] <;> ring

theorem isOrder_Lam0_vendored (m : ℤ) : IsOrder (Lam0 m) where
  one_mem := mem_Lam0_vendored.2 (memO0_one m)
  mul_mem := fun _ _ hx hy => mem_Lam0_vendored.2 (memO0_mul (mem_Lam0_vendored.1 hx) (mem_Lam0_vendored.1 hy))
  spanTop := by
    rw [eq_top_iff]
    intro x _
    rw [eq_rat_comb0 m x]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (e0_mem_Lam0 m)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (e1_mem_Lam0 m))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (e2_mem_Lam0 m))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (e3_mem_Lam0 m)))
  fg := Submodule.fg_span (Set.toFinite _)

/-! ### Units: `ω = (−1 + i)/2 = e₁ − 1`, `t = −1`, `n = 1` -/

def omega0 (m : ℤ) : BA m := ⟨-1 / 2, 1 / 2, 0, 0⟩

theorem omega0_eq (m : ℤ) : omega0 m = e1 m - e0 m := by ext <;> simp [omega0, e0, e1] <;> norm_num

theorem omega0_mem (m : ℤ) : memO0 (omega0 m) :=
  ⟨-1, 1, 0, 0, by ext <;> simp [omega0, e0, e1] <;> norm_num⟩

theorem omega0_mem_Lam0 (m : ℤ) : omega0 m ∈ Lam0 m := mem_Lam0_vendored.2 (omega0_mem m)

/-- `ω² + ω + 1 = 0`. -/
theorem omega0_quad (m : ℤ) : omega0 m * omega0 m + omega0 m + 1 = 0 := by
  ext <;> simp [omega0] <;> norm_num

theorem omega0_cube (m : ℤ) : omega0 m * omega0 m * omega0 m = 1 := by
  ext <;> simp [omega0] <;> norm_num

theorem omega0_ne_one (m : ℤ) : omega0 m ≠ 1 := by
  intro h
  have := congrArg QuaternionAlgebra.re h
  simp [omega0] at this
  norm_num at this

theorem nrd_omega0 (m : ℤ) : nrd (omega0 m) = 1 := by
  simp [nrd, omega0] <;> norm_num

theorem trd_omega0 (m : ℤ) : trd (omega0 m) = -1 := by
  simp [trd, omega0] <;> norm_num

theorem omega0_isQuadraticDatum (m : ℤ) : IsQuadraticDatum (-1) 1 (omega0 m) := by
  unfold IsQuadraticDatum
  ext <;> simp [omega0] <;> norm_num

/-- `ω` as an embedding datum of `Λ₀` with `t = −1`, `n = 1`. -/
def omega0Datum (m : ℤ) : EmbeddingDatum (Lam0 m) (-1) 1 :=
  ⟨omega0 m, omega0_mem_Lam0 m, omega0_isQuadraticDatum m⟩

theorem omega0_isUnitOf (m : ℤ) : IsUnitOf (Lam0 m) (omega0 m) :=
  ⟨omega0_mem_Lam0 m,
   omega0 m * omega0 m,
   mem_Lam0_vendored.2 (memO0_mul (omega0_mem m) (omega0_mem m)),
   by rw [← mul_assoc]; exact omega0_cube m,
   omega0_cube m⟩

/-- The conjugate `ω̄ = −e₁` is again a unit of `Λ₀` with `t = −1`, `n = 1`. -/
def omega0Bar (m : ℤ) : BA m := ⟨-1 / 2, -1 / 2, 0, 0⟩

theorem star_omega0 (m : ℤ) : star (omega0 m) = omega0Bar m := by
  ext <;> simp [omega0, omega0Bar] <;> norm_num

theorem omega0Bar_mem_Lam0 (m : ℤ) : omega0Bar m ∈ Lam0 m :=
  mem_Lam0_vendored.2 ⟨0, -1, 0, 0, by ext <;> simp [omega0Bar, e0, e1] <;> norm_num⟩

theorem omega0Bar_isQuadraticDatum (m : ℤ) : IsQuadraticDatum (-1) 1 (omega0Bar m) := by
  unfold IsQuadraticDatum
  ext <;> simp [omega0Bar] <;> norm_num

def omega0BarDatum (m : ℤ) : EmbeddingDatum (Lam0 m) (-1) 1 :=
  ⟨omega0Bar m, omega0Bar_mem_Lam0 m, omega0Bar_isQuadraticDatum m⟩

/-! ### The flip element `j` (reduced norm `p = 3m + 2`) -/




/-- `j = −e₀ + 2 e₁ + 2 e₂ − 3 e₃`. -/
theorem jA_eq_vendored (m : ℤ) : jA m = (-1 : ℤ) • e0 m + (2 : ℤ) • e1 m + (2 : ℤ) • e2 m + (-3 : ℤ) • e3 m := by
  ext <;> simp [jA, e0, e1, e2, e3] <;> norm_num

theorem jA_mem_vendored (m : ℤ) : memO0 (jA m) := ⟨-1, 2, 2, -3, jA_eq_vendored m⟩

theorem jA_mem_Lam0_vendored (m : ℤ) : jA m ∈ Lam0 m := mem_Lam0_vendored.2 (jA_mem_vendored m)

theorem nrd_jA (m : ℤ) : nrd (jA m) = 3 * (m : ℚ) + 2 := by
  simp [nrd, jA]

theorem trd_jA (m : ℤ) : trd (jA m) = 0 := by
  simp [trd, jA]

theorem jA_isQuadraticDatum (m : ℤ) : IsQuadraticDatum 0 (3 * m + 2) (jA m) := by
  unfold IsQuadraticDatum
  ext <;> simp [jA]

/-- `j` as an embedding datum of `Λ₀` with `t = 0`, `n = p = 3m + 2`. -/
def jADatum (m : ℤ) : EmbeddingDatum (Lam0 m) 0 (3 * m + 2) :=
  ⟨jA m, jA_mem_Lam0_vendored m, jA_isQuadraticDatum m⟩

/-- `j ω = ω̄ j`. -/
theorem jA_conj (m : ℤ) : jA m * omega0 m = star (omega0 m) * jA m := by
  ext <;> simp [jA, omega0] <;> ring

theorem jA_conj' (m : ℤ) : jA m * (omega0Datum m).1 = (omega0BarDatum m).1 * jA m := by
  show jA m * omega0 m = omega0Bar m * jA m
  rw [← star_omega0]; exact jA_conj m

/-! ### Integrality of the basis (reduced trace and norm in `ℤ`) -/

theorem integral_e0 (m : ℤ) : ∃ t n : ℤ, trd (e0 m) = t ∧ nrd (e0 m) = n :=
  ⟨2, 1, by simp [trd, e0], by simp [nrd, e0]⟩

theorem integral_e1 (m : ℤ) : ∃ t n : ℤ, trd (e1 m) = t ∧ nrd (e1 m) = n :=
  ⟨1, 1, by simp [trd, e1], by simp [nrd, e1]; norm_num⟩

theorem integral_e2 (m : ℤ) : ∃ t n : ℤ, trd (e2 m) = t ∧ nrd (e2 m) = n :=
  ⟨0, 3 * m + 2, by simp [trd, e2], by simp [nrd, e2]; ring⟩

theorem integral_e3 (m : ℤ) : ∃ t n : ℤ, trd (e3 m) = t ∧ nrd (e3 m) = n :=
  ⟨0, m + 1, by simp [trd, e3], by simp [nrd, e3]; ring⟩

/-! ## (B) `j = 1728`, `p = 4m + 3` -/
















theorem f0_eq_one (m : ℤ) : f0 m = 1 := by ext <;> simp [f0]

/-- The general product in `O₁`, as an explicit `ℤ`-combination of the basis. -/
theorem mul_formula1 (m a b c d A B C D : ℤ) :
    (a • f0 m + b • f1 m + c • f2 m + d • f3 m) * (A • f0 m + B • f1 m + C • f2 m + D • f3 m) =
      (-m*c*C - m*d*D + a*A - b*B - d*B - c*C - d*D) • f0 m
      + (-m*d*C + m*c*D + b*A + a*B + c*B - d*C + c*D) • f1 m
      + (c*A + d*B + a*C + c*C - b*D) • f2 m
      + (d*A - c*B + b*C + d*C + a*D) • f3 m := by
  ext <;> simp [f0, f1, f2, f3] <;> push_cast <;> ring

theorem memO1_one (m : ℤ) : memO1 (1 : BB m) := ⟨1, 0, 0, 0, by ext <;> simp [f0, f1, f2, f3]⟩

theorem memO1_zero_vendored (m : ℤ) : memO1 (0 : BB m) := ⟨0, 0, 0, 0, by simp⟩

theorem memO1_add_vendored {m : ℤ} {x y : BB m} (hx : memO1 x) (hy : memO1 y) : memO1 (x + y) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨A, B, C, D, rfl⟩ := hy
  exact ⟨a + A, b + B, c + C, d + D, by simp only [add_smul]; abel⟩

theorem memO1_neg {m : ℤ} {x : BB m} (hx : memO1 x) : memO1 (-x) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  exact ⟨-a, -b, -c, -d, by simp only [neg_smul, neg_add]⟩

theorem memO1_sub {m : ℤ} {x y : BB m} (hx : memO1 x) (hy : memO1 y) : memO1 (x - y) := by
  rw [sub_eq_add_neg]; exact memO1_add_vendored hx (memO1_neg hy)

theorem memO1_mul {m : ℤ} {x y : BB m} (hx : memO1 x) (hy : memO1 y) : memO1 (x * y) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨A, B, C, D, rfl⟩ := hy
  rw [mul_formula1]
  exact ⟨_, _, _, _, rfl⟩

theorem memO1_f0_vendored (m : ℤ) : memO1 (f0 m) := ⟨1, 0, 0, 0, by simp⟩
theorem memO1_f1_vendored (m : ℤ) : memO1 (f1 m) := ⟨0, 1, 0, 0, by simp⟩
theorem memO1_f2_vendored (m : ℤ) : memO1 (f2 m) := ⟨0, 0, 1, 0, by simp⟩
theorem memO1_f3_vendored (m : ℤ) : memO1 (f3 m) := ⟨0, 0, 0, 1, by simp⟩


/-! ### `Λ₁ = span_ℤ {f₀, f₁, f₂, f₃}` and `IsOrder Λ₁` -/




theorem mem_Lam1_vendored {m : ℤ} {x : BB m} : x ∈ Lam1 m ↔ memO1 x := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun x _ => memO1 x) ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl | rfl | rfl)
      exacts [memO1_f0_vendored m, memO1_f1_vendored m, memO1_f2_vendored m, memO1_f3_vendored m]
    · exact memO1_zero_vendored m
    · intro x y _ _ hx hy; exact memO1_add_vendored hx hy
    · intro c x _ hx
      obtain ⟨a, b, c', d, rfl⟩ := hx
      exact ⟨c * a, c * b, c * c', c * d, by simp only [smul_add, smul_smul]⟩
  · rintro ⟨a, b, c, d, rfl⟩
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem f0_mem_Lam1 (m : ℤ) : f0 m ∈ Lam1 m := mem_Lam1_vendored.2 (memO1_f0_vendored m)
theorem f1_mem_Lam1 (m : ℤ) : f1 m ∈ Lam1 m := mem_Lam1_vendored.2 (memO1_f1_vendored m)
theorem f2_mem_Lam1 (m : ℤ) : f2 m ∈ Lam1 m := mem_Lam1_vendored.2 (memO1_f2_vendored m)
theorem f3_mem_Lam1 (m : ℤ) : f3 m ∈ Lam1 m := mem_Lam1_vendored.2 (memO1_f3_vendored m)

/-- Every rational quaternion is a `ℚ`-combination of `f₀ … f₃`. -/
theorem eq_rat_comb1 (m : ℤ) (x : BB m) :
    x = (x.re - x.imJ) • f0 m + (x.imI - x.imK) • f1 m + (2 * x.imJ) • f2 m + (2 * x.imK) • f3 m := by
  ext <;> simp [f0, f1, f2, f3] <;> ring

theorem isOrder_Lam1_vendored (m : ℤ) : IsOrder (Lam1 m) where
  one_mem := mem_Lam1_vendored.2 (memO1_one m)
  mul_mem := fun _ _ hx hy => mem_Lam1_vendored.2 (memO1_mul (mem_Lam1_vendored.1 hx) (mem_Lam1_vendored.1 hy))
  spanTop := by
    rw [eq_top_iff]
    intro x _
    rw [eq_rat_comb1 m x]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (f0_mem_Lam1 m)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (f1_mem_Lam1 m))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (f2_mem_Lam1 m))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (f3_mem_Lam1 m)))
  fg := Submodule.fg_span (Set.toFinite _)

/-! ### Units: `i`, `t = 0`, `n = 1` -/

def iB (m : ℤ) : BB m := ⟨0, 1, 0, 0⟩

theorem iB_eq (m : ℤ) : iB m = f1 m := rfl

theorem iB_mem (m : ℤ) : memO1 (iB m) := memO1_f1_vendored m

theorem iB_mem_Lam1 (m : ℤ) : iB m ∈ Lam1 m := f1_mem_Lam1 m

theorem iB_sq (m : ℤ) : iB m * iB m = -1 := by
  ext <;> simp [iB]

theorem nrd_iB (m : ℤ) : nrd (iB m) = 1 := by
  simp [nrd, iB]

theorem trd_iB (m : ℤ) : trd (iB m) = 0 := by
  simp [trd, iB]

theorem iB_isQuadraticDatum (m : ℤ) : IsQuadraticDatum 0 1 (iB m) := by
  unfold IsQuadraticDatum
  ext <;> simp [iB]

/-- `i` as an embedding datum of `Λ₁` with `t = 0`, `n = 1`. -/
def iBDatum (m : ℤ) : EmbeddingDatum (Lam1 m) 0 1 :=
  ⟨iB m, iB_mem_Lam1 m, iB_isQuadraticDatum m⟩

theorem iB_isUnitOf (m : ℤ) : IsUnitOf (Lam1 m) (iB m) :=
  ⟨iB_mem_Lam1 m, -iB m, neg_mem (iB_mem_Lam1 m),
   by rw [mul_neg, iB_sq]; simp, by rw [neg_mul, iB_sq]; simp⟩

/-! ### The flip element `j = 2 f₂ − 1` (reduced norm `p = 4m + 3`) -/




theorem jB_eq (m : ℤ) : jB m = (2 : BB m) * f2 m - 1 := by
  ext <;> simp [jB, f2] <;> norm_num

/-- `j = −f₀ + 2 f₂`. -/
theorem jB_eq' (m : ℤ) : jB m = (-1 : ℤ) • f0 m + (0 : ℤ) • f1 m + (2 : ℤ) • f2 m + (0 : ℤ) • f3 m := by
  ext <;> simp [jB, f0, f1, f2, f3] <;> norm_num

theorem jB_mem_vendored (m : ℤ) : memO1 (jB m) := ⟨-1, 0, 2, 0, jB_eq' m⟩

theorem jB_mem_Lam1_vendored (m : ℤ) : jB m ∈ Lam1 m := mem_Lam1_vendored.2 (jB_mem_vendored m)

theorem nrd_jB (m : ℤ) : nrd (jB m) = 4 * (m : ℚ) + 3 := by
  simp [nrd, jB]

theorem trd_jB (m : ℤ) : trd (jB m) = 0 := by
  simp [trd, jB]

theorem jB_isQuadraticDatum (m : ℤ) : IsQuadraticDatum 0 (4 * m + 3) (jB m) := by
  unfold IsQuadraticDatum
  ext <;> simp [jB]

/-- `j` as an embedding datum of `Λ₁` with `t = 0`, `n = p = 4m + 3`. -/
def jBDatum (m : ℤ) : EmbeddingDatum (Lam1 m) 0 (4 * m + 3) :=
  ⟨jB m, jB_mem_Lam1_vendored m, jB_isQuadraticDatum m⟩

/-- `j i = −(i j) = ī j`. -/
theorem jB_conj (m : ℤ) : jB m * iB m = -(iB m * jB m) ∧ -(iB m * jB m) = star (iB m) * jB m := by
  constructor <;> ext <;> simp [jB, iB]

theorem jB_conj' (m : ℤ) : jB m * iB m = star (iB m) * jB m :=
  (jB_conj m).1.trans (jB_conj m).2

/-! ### Integrality of the basis -/

theorem integral_f0 (m : ℤ) : ∃ t n : ℤ, trd (f0 m) = t ∧ nrd (f0 m) = n :=
  ⟨2, 1, by simp [trd, f0], by simp [nrd, f0]⟩

theorem integral_f1 (m : ℤ) : ∃ t n : ℤ, trd (f1 m) = t ∧ nrd (f1 m) = n :=
  ⟨0, 1, by simp [trd, f1], by simp [nrd, f1]⟩

theorem integral_f2 (m : ℤ) : ∃ t n : ℤ, trd (f2 m) = t ∧ nrd (f2 m) = n :=
  ⟨1, m + 1, by simp [trd, f2], by simp [nrd, f2]; ring⟩

theorem integral_f3 (m : ℤ) : ∃ t n : ℤ, trd (f3 m) = t ∧ nrd (f3 m) = n :=
  ⟨0, m + 1, by simp [trd, f3], by simp [nrd, f3]; ring⟩


/-! ## The flip element normalises the order (the class is fixed by the level involution)
`j` has reduced norm `p` and `j Λ = Λ j`: the two-sided ideal `P = Λ j` of norm `p` (the level's Atkin–Lehner ideal)
sends the order's own class to itself, `Λ · P = j Λ`, a principal ideal. Conjugation by `j` acts on the basis as an
explicit integral involution `σ`. -/

/-- `σ` on `Λ₀`: conjugation by `j` (`e₁ ↦ e₀ − e₁`, `e₂ ↦ −e₀ + 2e₁ + e₂ − 3e₃`, `e₃ ↦ −e₃`). -/
def sigma0 (m : ℤ) (a b c d : ℤ) : BA m :=
  (a + b - c : ℤ) • e0 m + (-b + 2 * c : ℤ) • e1 m + (c : ℤ) • e2 m + (-3 * c - d : ℤ) • e3 m

theorem jA_mul_comb (m a b c d : ℤ) :
    jA m * ((a : ℤ) • e0 m + (b : ℤ) • e1 m + (c : ℤ) • e2 m + (d : ℤ) • e3 m) = sigma0 m a b c d * jA m := by
  ext <;> simp [jA, sigma0, e0, e1, e2, e3] <;> ring

theorem comb_mul_jA (m a b c d : ℤ) :
    ((a : ℤ) • e0 m + (b : ℤ) • e1 m + (c : ℤ) • e2 m + (d : ℤ) • e3 m) * jA m = jA m * sigma0 m a b c d := by
  ext <;> simp [jA, sigma0, e0, e1, e2, e3] <;> ring

/-- **`j Λ₀ ⊆ Λ₀ j` and `Λ₀ j ⊆ j Λ₀`**: the flip element normalises the hexagonal order. -/
theorem jA_normalizes_vendored (m : ℤ) :
    (∀ x : BA m, memO0 x → ∃ y, memO0 y ∧ jA m * x = y * jA m) ∧
    (∀ x : BA m, memO0 x → ∃ y, memO0 y ∧ x * jA m = jA m * y) := by
  refine ⟨fun x ⟨a, b, c, d, hx⟩ => ⟨sigma0 m a b c d, ⟨_, _, _, _, rfl⟩, by rw [hx, jA_mul_comb]⟩,
    fun x ⟨a, b, c, d, hx⟩ => ⟨sigma0 m a b c d, ⟨_, _, _, _, rfl⟩, by rw [hx, comb_mul_jA]⟩⟩

/-- `σ` on `Λ₁`: conjugation by `j` (`f₁ ↦ −f₁`, `f₂ ↦ f₂`, `f₃ ↦ −f₃`). -/
def sigma1 (m : ℤ) (a b c d : ℤ) : BB m :=
  (a : ℤ) • f0 m + (-b : ℤ) • f1 m + (c : ℤ) • f2 m + (-d : ℤ) • f3 m

theorem jB_mul_comb (m a b c d : ℤ) :
    jB m * ((a : ℤ) • f0 m + (b : ℤ) • f1 m + (c : ℤ) • f2 m + (d : ℤ) • f3 m) = sigma1 m a b c d * jB m := by
  ext <;> simp [jB, sigma1, f0, f1, f2, f3] <;> ring

theorem comb_mul_jB (m a b c d : ℤ) :
    ((a : ℤ) • f0 m + (b : ℤ) • f1 m + (c : ℤ) • f2 m + (d : ℤ) • f3 m) * jB m = jB m * sigma1 m a b c d := by
  ext <;> simp [jB, sigma1, f0, f1, f2, f3] <;> ring

/-- **The flip element normalises the square order.** -/
theorem jB_normalizes_vendored (m : ℤ) :
    (∀ x : BB m, memO1 x → ∃ y, memO1 y ∧ jB m * x = y * jB m) ∧
    (∀ x : BB m, memO1 x → ∃ y, memO1 y ∧ x * jB m = jB m * y) := by
  refine ⟨fun x ⟨a, b, c, d, hx⟩ => ⟨sigma1 m a b c d, ⟨_, _, _, _, rfl⟩, by rw [hx, jB_mul_comb]⟩,
    fun x ⟨a, b, c, d, hx⟩ => ⟨sigma1 m a b c d, ⟨_, _, _, _, rfl⟩, by rw [hx, comb_mul_jB]⟩⟩

end RH.Thesis.Ricci.CMOrders
