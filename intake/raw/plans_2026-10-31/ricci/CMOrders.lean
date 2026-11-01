import Mathlib

/-!
# The two CM maximal orders, by hand (2026-10-31; intake, not built)

Definitions (`IsOrder`, `IsUnitOf`, `IsQuadraticDatum`, `EmbeddingDatum`, `nrd`, `trd`) are copied from
anthropics/fermats-last-theorem @ 6e837e753555 (Apache-2.0).

Mathlib has quaternion algebras `QuaternionAlgebra R c₁ c₂ c₃` (`i² = c₁ + c₂ i`, `j² = c₃`, `k = i j`) but no orders.
Here are the two explicit orders at the CM vertices of the supersingular isogeny graph `B₂(p)`, over `ℚ`, `c₂ = 0`.
Coordinates are `(re, imI, imJ, imK) = (1, i, j, k)`; `p` is written as `3m+2` resp. `4m+3` with `m : ℤ`, so every
identity is a polynomial identity in `m` (no congruence hypothesis is needed; definiteness `p > 0` is not used).

* (A) `j = 0`, `p ≡ 2 (3)`: algebra `(−3, −p)`, `O₀ = ℤ⟨e₀ = 1, e₁ = (1+i)/2, e₂ = (j+k)/2, e₃ = (i+k)/3⟩`.
* (B) `j = 1728`, `p ≡ 3 (4)`: algebra `(−1, −p)`, `O₁ = ℤ⟨f₀ = 1, f₁ = i, f₂ = (1+j)/2, f₃ = (i+k)/2⟩`.

Proved for each: the general product `(Σ aᵢeᵢ)(Σ a'ᵢeᵢ)` is an explicit `ℤ`-combination (coefficients polynomial in `m`),
hence closure under `*`, `+`, `-`, `1`; the CM unit (`ω = e₁ − 1`, resp. `i`) lies in the order with its minimal
polynomial and reduced norm 1; the flip element `j` (reduced norm `p`) lies in the order and conjugates the unit to its
conjugate, `j ω = ω̄ j`; and the four basis elements have integral reduced trace and norm.
`nrd`/`trd` are the reduced norm and trace of the upstream FLT repository (Mathlib's `normSq` is only for the Hamilton quaternions);
the orders are `Λ₀ Λ₁ : Submodule ℤ ℍ[ℚ, a, b]` with `IsOrder`, the units/flip elements are `IsQuadraticDatum` / `EmbeddingDatum`.
Checked with `lake env lean` at the pin (Lean v4.33.1, Mathlib 0df444a3). Axioms: see the comment at the end.
-/

/-! ## Verbatim copy of the upstream definitions
Source: anthropics/fermats-last-theorem @ 6e837e753555 (Apache-2.0), `Definitions/Def_QuaternionAlgebra_ReducedNorm.lean`
and `Definitions/Def_QuaternionAlgebra_Order.lean` (Lean v4.33.1). Copied unchanged except for the enclosing namespace
`RH.Thesis.Ricci.FLTPortCopy` and one added line, `open _root_.QuaternionAlgebra` (needed because the copy's own
`QuaternionAlgebra` namespace would otherwise hide Mathlib's `star_mk`, `mk_mul_mk`, …). -/

namespace RH.Thesis.Ricci.FLTPortCopy

set_option autoImplicit false
open scoped Quaternion
open _root_.QuaternionAlgebra

namespace QuaternionAlgebra

section ReducedNorm

variable {R : Type*} [CommRing R] {a b : R}

def nrd (x : ℍ[R, a, b]) : R :=
  x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2

def trd (x : ℍ[R, a, b]) : R := 2 * x.re

@[simp] theorem nrd_mk (x₀ x₁ x₂ x₃ : R) :
    nrd (⟨x₀, x₁, x₂, x₃⟩ : ℍ[R, a, b]) = x₀ ^ 2 - a * x₁ ^ 2 - b * x₂ ^ 2 + a * b * x₃ ^ 2 := rfl

@[simp] theorem trd_mk (x₀ x₁ x₂ x₃ : R) :
    trd (⟨x₀, x₁, x₂, x₃⟩ : ℍ[R, a, b]) = 2 * x₀ := rfl

@[simp] theorem nrd_zero : nrd (0 : ℍ[R, a, b]) = 0 := by simp [nrd]
@[simp] theorem nrd_one : nrd (1 : ℍ[R, a, b]) = 1 := by simp [nrd]
@[simp] theorem nrd_neg (x : ℍ[R, a, b]) : nrd (-x) = nrd x := by simp [nrd]
@[simp] theorem nrd_star (x : ℍ[R, a, b]) : nrd (star x) = nrd x := by
  obtain ⟨x₀, x₁, x₂, x₃⟩ := x; simp only [star_mk, nrd_mk]; ring
@[simp] theorem nrd_coe (r : R) : nrd ((r : R) : ℍ[R, a, b]) = r ^ 2 := by simp [nrd]

theorem mul_star_eq_coe_nrd (x : ℍ[R, a, b]) : x * star x = ((nrd x : R) : ℍ[R, a, b]) := by
  obtain ⟨x₀, x₁, x₂, x₃⟩ := x
  ext <;> simp only [star_mk, mk_mul_mk, nrd_mk, re_coe, imI_coe, imJ_coe, imK_coe] <;> ring

theorem star_mul_eq_coe_nrd (x : ℍ[R, a, b]) : star x * x = ((nrd x : R) : ℍ[R, a, b]) := by
  obtain ⟨x₀, x₁, x₂, x₃⟩ := x
  ext <;> simp only [star_mk, mk_mul_mk, nrd_mk, re_coe, imI_coe, imJ_coe, imK_coe] <;> ring

theorem add_star_eq_coe_trd (x : ℍ[R, a, b]) : x + star x = ((trd x : R) : ℍ[R, a, b]) := by
  obtain ⟨x₀, x₁, x₂, x₃⟩ := x
  ext <;> simp only [star_mk, mk_add_mk, trd_mk, re_coe, imI_coe, imJ_coe, imK_coe] <;> ring

end ReducedNorm

end QuaternionAlgebra

namespace QuaternionAlgebra

open scoped Quaternion

variable {a b : ℚ}

structure IsOrder (Λ : Submodule ℤ ℍ[ℚ, a, b]) : Prop where

  one_mem : (1 : ℍ[ℚ, a, b]) ∈ Λ

  mul_mem : ∀ ⦃x y : ℍ[ℚ, a, b]⦄, x ∈ Λ → y ∈ Λ → x * y ∈ Λ

  spanTop : Submodule.span ℚ (Λ : Set ℍ[ℚ, a, b]) = ⊤

  fg : Λ.FG

def IsUnitOf (Λ : Submodule ℤ ℍ[ℚ, a, b]) (u : ℍ[ℚ, a, b]) : Prop :=
  u ∈ Λ ∧ ∃ v ∈ Λ, u * v = 1 ∧ v * u = 1

def IsQuadraticDatum (t n : ℤ) (α : ℍ[ℚ, a, b]) : Prop :=
  α * α - (t : ℚ) • α + (n : ℚ) • (1 : ℍ[ℚ, a, b]) = 0

def EmbeddingDatum (Λ : Submodule ℤ ℍ[ℚ, a, b]) (t n : ℤ) : Type :=
  {α : ℍ[ℚ, a, b] // α ∈ Λ ∧ IsQuadraticDatum t n α}

def IsOptimalDatum (Λ : Submodule ℤ ℍ[ℚ, a, b]) (α : ℍ[ℚ, a, b]) : Prop :=
  ∀ x ∈ Λ, (∃ c d : ℚ, x = c • (1 : ℍ[ℚ, a, b]) + d • α) →
    ∃ p q : ℤ, x = (p : ℚ) • (1 : ℍ[ℚ, a, b]) + (q : ℚ) • α

def UnitConj {Λ : Submodule ℤ ℍ[ℚ, a, b]} {t n : ℤ} (d d' : EmbeddingDatum Λ t n) : Prop :=
  ∃ u : ℍ[ℚ, a, b], IsUnitOf Λ u ∧ d'.1 * u = u * d.1

def HasEmbeddingConductor (Λ : Submodule ℤ ℍ[ℚ, a, b]) (α : ℍ[ℚ, a, b]) (f : ℕ) : Prop :=
  (∀ x ∈ Λ, (∃ c e : ℚ, x = c • (1 : ℍ[ℚ, a, b]) + e • α) →
      ∃ p q : ℤ, (f : ℚ) • x = (p : ℚ) • (1 : ℍ[ℚ, a, b]) + (q : ℚ) • α) ∧
    (∀ g : ℕ, 0 < g → g < f →
      ¬ (∀ x ∈ Λ, (∃ c e : ℚ, x = c • (1 : ℍ[ℚ, a, b]) + e • α) →
        ∃ p q : ℤ, (g : ℚ) • x = (p : ℚ) • (1 : ℍ[ℚ, a, b]) + (q : ℚ) • α))

abbrev EmbeddingDatum.HasConductor {Λ : Submodule ℤ ℍ[ℚ, a, b]} {t n : ℤ}
    (d : EmbeddingDatum Λ t n) (f : ℕ) : Prop :=
  HasEmbeddingConductor Λ d.1 f

def EmbeddingClassSet (Λ : Submodule ℤ ℍ[ℚ, a, b]) (t n : ℤ) : Type :=
  Quot (UnitConj (Λ := Λ) (t := t) (n := n))

noncomputable def condEmbeddingCount (Λ : Submodule ℤ ℍ[ℚ, a, b]) (t n : ℤ) (f : ℕ) : ℕ :=
  Nat.card {c : EmbeddingClassSet Λ t n //
    ∃ d : EmbeddingDatum Λ t n, Quot.mk _ d = c ∧ d.HasConductor f}

theorem isQuadraticDatum_iff {t n : ℤ} {α : ℍ[ℚ, a, b]} :
    IsQuadraticDatum t n α ↔ α * α - (t : ℚ) • α + (n : ℚ) • (1 : ℍ[ℚ, a, b]) = 0 :=
  Iff.rfl

end QuaternionAlgebra

end RH.Thesis.Ricci.FLTPortCopy

namespace RH.Thesis.Ricci.CMOrders

open _root_.QuaternionAlgebra RH.Thesis.Ricci.FLTPortCopy.QuaternionAlgebra

/-! ## (A) `j = 0`, `p = 3m + 2` -/

/-- The algebra `(−3, −p)_ℚ` with `p = 3m + 2`. -/
abbrev BA (m : ℤ) := QuaternionAlgebra ℚ (-3) 0 (-(3 * (m : ℚ) + 2))

def e0 (m : ℤ) : BA m := ⟨1, 0, 0, 0⟩
def e1 (m : ℤ) : BA m := ⟨1 / 2, 1 / 2, 0, 0⟩
def e2 (m : ℤ) : BA m := ⟨0, 0, 1 / 2, 1 / 2⟩
def e3 (m : ℤ) : BA m := ⟨0, 1 / 3, 0, 1 / 3⟩

/-- Membership in `O₀`: the `ℤ`-span of `e₀ e₁ e₂ e₃`. -/
def memO0 {m : ℤ} (x : BA m) : Prop :=
  ∃ a b c d : ℤ, x = a • e0 m + b • e1 m + c • e2 m + d • e3 m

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

theorem memO0_zero (m : ℤ) : memO0 (0 : BA m) := ⟨0, 0, 0, 0, by simp⟩

theorem memO0_add {m : ℤ} {x y : BA m} (hx : memO0 x) (hy : memO0 y) : memO0 (x + y) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨A, B, C, D, rfl⟩ := hy
  exact ⟨a + A, b + B, c + C, d + D, by simp only [add_smul]; abel⟩

theorem memO0_neg {m : ℤ} {x : BA m} (hx : memO0 x) : memO0 (-x) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  exact ⟨-a, -b, -c, -d, by simp only [neg_smul, neg_add]⟩

theorem memO0_sub {m : ℤ} {x y : BA m} (hx : memO0 x) (hy : memO0 y) : memO0 (x - y) := by
  rw [sub_eq_add_neg]; exact memO0_add hx (memO0_neg hy)

theorem memO0_mul {m : ℤ} {x y : BA m} (hx : memO0 x) (hy : memO0 y) : memO0 (x * y) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨A, B, C, D, rfl⟩ := hy
  rw [mul_formula0]
  exact ⟨_, _, _, _, rfl⟩

theorem memO0_e0 (m : ℤ) : memO0 (e0 m) := ⟨1, 0, 0, 0, by simp⟩
theorem memO0_e1 (m : ℤ) : memO0 (e1 m) := ⟨0, 1, 0, 0, by simp⟩
theorem memO0_e2 (m : ℤ) : memO0 (e2 m) := ⟨0, 0, 1, 0, by simp⟩
theorem memO0_e3 (m : ℤ) : memO0 (e3 m) := ⟨0, 0, 0, 1, by simp⟩


/-! ### `Λ₀ = span_ℤ {e₀, e₁, e₂, e₃}` and `IsOrder Λ₀` -/

def Lam0 (m : ℤ) : Submodule ℤ (BA m) := Submodule.span ℤ {e0 m, e1 m, e2 m, e3 m}

theorem mem_Lam0 {m : ℤ} {x : BA m} : x ∈ Lam0 m ↔ memO0 x := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun x _ => memO0 x) ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl | rfl | rfl)
      exacts [memO0_e0 m, memO0_e1 m, memO0_e2 m, memO0_e3 m]
    · exact memO0_zero m
    · intro x y _ _ hx hy; exact memO0_add hx hy
    · intro c x _ hx
      obtain ⟨a, b, c', d, rfl⟩ := hx
      exact ⟨c * a, c * b, c * c', c * d, by simp only [smul_add, smul_smul]⟩
  · rintro ⟨a, b, c, d, rfl⟩
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem e0_mem_Lam0 (m : ℤ) : e0 m ∈ Lam0 m := mem_Lam0.2 (memO0_e0 m)
theorem e1_mem_Lam0 (m : ℤ) : e1 m ∈ Lam0 m := mem_Lam0.2 (memO0_e1 m)
theorem e2_mem_Lam0 (m : ℤ) : e2 m ∈ Lam0 m := mem_Lam0.2 (memO0_e2 m)
theorem e3_mem_Lam0 (m : ℤ) : e3 m ∈ Lam0 m := mem_Lam0.2 (memO0_e3 m)

/-- Every rational quaternion is a `ℚ`-combination of `e₀ … e₃`. -/
theorem eq_rat_comb0 (m : ℤ) (x : BA m) :
    x = (x.re - (2 * x.imI - 2 * x.imK + 2 * x.imJ) / 2) • e0 m + (2 * x.imI - 2 * x.imK + 2 * x.imJ) • e1 m
      + (2 * x.imJ) • e2 m + (3 * (x.imK - x.imJ)) • e3 m := by
  ext <;> simp [e0, e1, e2, e3] <;> ring

theorem isOrder_Lam0 (m : ℤ) : IsOrder (Lam0 m) where
  one_mem := mem_Lam0.2 (memO0_one m)
  mul_mem := fun _ _ hx hy => mem_Lam0.2 (memO0_mul (mem_Lam0.1 hx) (mem_Lam0.1 hy))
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

theorem omega0_mem_Lam0 (m : ℤ) : omega0 m ∈ Lam0 m := mem_Lam0.2 (omega0_mem m)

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
   mem_Lam0.2 (memO0_mul (omega0_mem m) (omega0_mem m)),
   by rw [← mul_assoc]; exact omega0_cube m,
   omega0_cube m⟩

/-- The conjugate `ω̄ = −e₁` is again a unit of `Λ₀` with `t = −1`, `n = 1`. -/
def omega0Bar (m : ℤ) : BA m := ⟨-1 / 2, -1 / 2, 0, 0⟩

theorem star_omega0 (m : ℤ) : star (omega0 m) = omega0Bar m := by
  ext <;> simp [omega0, omega0Bar] <;> norm_num

theorem omega0Bar_mem_Lam0 (m : ℤ) : omega0Bar m ∈ Lam0 m :=
  mem_Lam0.2 ⟨0, -1, 0, 0, by ext <;> simp [omega0Bar, e0, e1] <;> norm_num⟩

theorem omega0Bar_isQuadraticDatum (m : ℤ) : IsQuadraticDatum (-1) 1 (omega0Bar m) := by
  unfold IsQuadraticDatum
  ext <;> simp [omega0Bar] <;> norm_num

def omega0BarDatum (m : ℤ) : EmbeddingDatum (Lam0 m) (-1) 1 :=
  ⟨omega0Bar m, omega0Bar_mem_Lam0 m, omega0Bar_isQuadraticDatum m⟩

/-! ### The flip element `j` (reduced norm `p = 3m + 2`) -/

def jA (m : ℤ) : BA m := ⟨0, 0, 1, 0⟩

/-- `j = −e₀ + 2 e₁ + 2 e₂ − 3 e₃`. -/
theorem jA_eq (m : ℤ) : jA m = (-1 : ℤ) • e0 m + (2 : ℤ) • e1 m + (2 : ℤ) • e2 m + (-3 : ℤ) • e3 m := by
  ext <;> simp [jA, e0, e1, e2, e3] <;> norm_num

theorem jA_mem (m : ℤ) : memO0 (jA m) := ⟨-1, 2, 2, -3, jA_eq m⟩

theorem jA_mem_Lam0 (m : ℤ) : jA m ∈ Lam0 m := mem_Lam0.2 (jA_mem m)

theorem nrd_jA (m : ℤ) : nrd (jA m) = 3 * (m : ℚ) + 2 := by
  simp [nrd, jA]

theorem trd_jA (m : ℤ) : trd (jA m) = 0 := by
  simp [trd, jA]

theorem jA_isQuadraticDatum (m : ℤ) : IsQuadraticDatum 0 (3 * m + 2) (jA m) := by
  unfold IsQuadraticDatum
  ext <;> simp [jA]

/-- `j` as an embedding datum of `Λ₀` with `t = 0`, `n = p = 3m + 2`. -/
def jADatum (m : ℤ) : EmbeddingDatum (Lam0 m) 0 (3 * m + 2) :=
  ⟨jA m, jA_mem_Lam0 m, jA_isQuadraticDatum m⟩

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

/-- The algebra `(−1, −p)_ℚ` with `p = 4m + 3`. -/
abbrev BB (m : ℤ) := QuaternionAlgebra ℚ (-1) 0 (-(4 * (m : ℚ) + 3))

def f0 (m : ℤ) : BB m := ⟨1, 0, 0, 0⟩
def f1 (m : ℤ) : BB m := ⟨0, 1, 0, 0⟩
def f2 (m : ℤ) : BB m := ⟨1 / 2, 0, 1 / 2, 0⟩
def f3 (m : ℤ) : BB m := ⟨0, 1 / 2, 0, 1 / 2⟩

/-- Membership in `O₁`: the `ℤ`-span of `f₀ f₁ f₂ f₃`. -/
def memO1 {m : ℤ} (x : BB m) : Prop :=
  ∃ a b c d : ℤ, x = a • f0 m + b • f1 m + c • f2 m + d • f3 m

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

theorem memO1_zero (m : ℤ) : memO1 (0 : BB m) := ⟨0, 0, 0, 0, by simp⟩

theorem memO1_add {m : ℤ} {x y : BB m} (hx : memO1 x) (hy : memO1 y) : memO1 (x + y) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨A, B, C, D, rfl⟩ := hy
  exact ⟨a + A, b + B, c + C, d + D, by simp only [add_smul]; abel⟩

theorem memO1_neg {m : ℤ} {x : BB m} (hx : memO1 x) : memO1 (-x) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  exact ⟨-a, -b, -c, -d, by simp only [neg_smul, neg_add]⟩

theorem memO1_sub {m : ℤ} {x y : BB m} (hx : memO1 x) (hy : memO1 y) : memO1 (x - y) := by
  rw [sub_eq_add_neg]; exact memO1_add hx (memO1_neg hy)

theorem memO1_mul {m : ℤ} {x y : BB m} (hx : memO1 x) (hy : memO1 y) : memO1 (x * y) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨A, B, C, D, rfl⟩ := hy
  rw [mul_formula1]
  exact ⟨_, _, _, _, rfl⟩

theorem memO1_f0 (m : ℤ) : memO1 (f0 m) := ⟨1, 0, 0, 0, by simp⟩
theorem memO1_f1 (m : ℤ) : memO1 (f1 m) := ⟨0, 1, 0, 0, by simp⟩
theorem memO1_f2 (m : ℤ) : memO1 (f2 m) := ⟨0, 0, 1, 0, by simp⟩
theorem memO1_f3 (m : ℤ) : memO1 (f3 m) := ⟨0, 0, 0, 1, by simp⟩


/-! ### `Λ₁ = span_ℤ {f₀, f₁, f₂, f₃}` and `IsOrder Λ₁` -/

def Lam1 (m : ℤ) : Submodule ℤ (BB m) := Submodule.span ℤ {f0 m, f1 m, f2 m, f3 m}

theorem mem_Lam1 {m : ℤ} {x : BB m} : x ∈ Lam1 m ↔ memO1 x := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun x _ => memO1 x) ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl | rfl | rfl)
      exacts [memO1_f0 m, memO1_f1 m, memO1_f2 m, memO1_f3 m]
    · exact memO1_zero m
    · intro x y _ _ hx hy; exact memO1_add hx hy
    · intro c x _ hx
      obtain ⟨a, b, c', d, rfl⟩ := hx
      exact ⟨c * a, c * b, c * c', c * d, by simp only [smul_add, smul_smul]⟩
  · rintro ⟨a, b, c, d, rfl⟩
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem f0_mem_Lam1 (m : ℤ) : f0 m ∈ Lam1 m := mem_Lam1.2 (memO1_f0 m)
theorem f1_mem_Lam1 (m : ℤ) : f1 m ∈ Lam1 m := mem_Lam1.2 (memO1_f1 m)
theorem f2_mem_Lam1 (m : ℤ) : f2 m ∈ Lam1 m := mem_Lam1.2 (memO1_f2 m)
theorem f3_mem_Lam1 (m : ℤ) : f3 m ∈ Lam1 m := mem_Lam1.2 (memO1_f3 m)

/-- Every rational quaternion is a `ℚ`-combination of `f₀ … f₃`. -/
theorem eq_rat_comb1 (m : ℤ) (x : BB m) :
    x = (x.re - x.imJ) • f0 m + (x.imI - x.imK) • f1 m + (2 * x.imJ) • f2 m + (2 * x.imK) • f3 m := by
  ext <;> simp [f0, f1, f2, f3] <;> ring

theorem isOrder_Lam1 (m : ℤ) : IsOrder (Lam1 m) where
  one_mem := mem_Lam1.2 (memO1_one m)
  mul_mem := fun _ _ hx hy => mem_Lam1.2 (memO1_mul (mem_Lam1.1 hx) (mem_Lam1.1 hy))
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

theorem iB_mem (m : ℤ) : memO1 (iB m) := memO1_f1 m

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

def jB (m : ℤ) : BB m := ⟨0, 0, 1, 0⟩

theorem jB_eq (m : ℤ) : jB m = (2 : BB m) * f2 m - 1 := by
  ext <;> simp [jB, f2] <;> norm_num

/-- `j = −f₀ + 2 f₂`. -/
theorem jB_eq' (m : ℤ) : jB m = (-1 : ℤ) • f0 m + (0 : ℤ) • f1 m + (2 : ℤ) • f2 m + (0 : ℤ) • f3 m := by
  ext <;> simp [jB, f0, f1, f2, f3] <;> norm_num

theorem jB_mem (m : ℤ) : memO1 (jB m) := ⟨-1, 0, 2, 0, jB_eq' m⟩

theorem jB_mem_Lam1 (m : ℤ) : jB m ∈ Lam1 m := mem_Lam1.2 (jB_mem m)

theorem nrd_jB (m : ℤ) : nrd (jB m) = 4 * (m : ℚ) + 3 := by
  simp [nrd, jB]

theorem trd_jB (m : ℤ) : trd (jB m) = 0 := by
  simp [trd, jB]

theorem jB_isQuadraticDatum (m : ℤ) : IsQuadraticDatum 0 (4 * m + 3) (jB m) := by
  unfold IsQuadraticDatum
  ext <;> simp [jB]

/-- `j` as an embedding datum of `Λ₁` with `t = 0`, `n = p = 4m + 3`. -/
def jBDatum (m : ℤ) : EmbeddingDatum (Lam1 m) 0 (4 * m + 3) :=
  ⟨jB m, jB_mem_Lam1 m, jB_isQuadraticDatum m⟩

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
theorem jA_normalizes (m : ℤ) :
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
theorem jB_normalizes (m : ℤ) :
    (∀ x : BB m, memO1 x → ∃ y, memO1 y ∧ jB m * x = y * jB m) ∧
    (∀ x : BB m, memO1 x → ∃ y, memO1 y ∧ x * jB m = jB m * y) := by
  refine ⟨fun x ⟨a, b, c, d, hx⟩ => ⟨sigma1 m a b c d, ⟨_, _, _, _, rfl⟩, by rw [hx, jB_mul_comb]⟩,
    fun x ⟨a, b, c, d, hx⟩ => ⟨sigma1 m a b c d, ⟨_, _, _, _, rfl⟩, by rw [hx, comb_mul_jB]⟩⟩

end RH.Thesis.Ricci.CMOrders

/-
Axiom check, run with the lines below uncommented (each prints [propext, Classical.choice, Quot.sound] or a subset; no sorryAx):
#print axioms RH.Thesis.Ricci.CMOrders.e0_eq_one
#print axioms RH.Thesis.Ricci.CMOrders.mul_formula0
#print axioms RH.Thesis.Ricci.CMOrders.memO0_one
#print axioms RH.Thesis.Ricci.CMOrders.memO0_zero
#print axioms RH.Thesis.Ricci.CMOrders.memO0_add
#print axioms RH.Thesis.Ricci.CMOrders.memO0_neg
#print axioms RH.Thesis.Ricci.CMOrders.memO0_sub
#print axioms RH.Thesis.Ricci.CMOrders.memO0_mul
#print axioms RH.Thesis.Ricci.CMOrders.memO0_e0
#print axioms RH.Thesis.Ricci.CMOrders.memO0_e1
#print axioms RH.Thesis.Ricci.CMOrders.memO0_e2
#print axioms RH.Thesis.Ricci.CMOrders.memO0_e3
#print axioms RH.Thesis.Ricci.CMOrders.mem_Lam0
#print axioms RH.Thesis.Ricci.CMOrders.e0_mem_Lam0
#print axioms RH.Thesis.Ricci.CMOrders.e1_mem_Lam0
#print axioms RH.Thesis.Ricci.CMOrders.e2_mem_Lam0
#print axioms RH.Thesis.Ricci.CMOrders.e3_mem_Lam0
#print axioms RH.Thesis.Ricci.CMOrders.eq_rat_comb0
#print axioms RH.Thesis.Ricci.CMOrders.isOrder_Lam0
#print axioms RH.Thesis.Ricci.CMOrders.omega0_eq
#print axioms RH.Thesis.Ricci.CMOrders.omega0_mem
#print axioms RH.Thesis.Ricci.CMOrders.omega0_mem_Lam0
#print axioms RH.Thesis.Ricci.CMOrders.omega0_quad
#print axioms RH.Thesis.Ricci.CMOrders.omega0_cube
#print axioms RH.Thesis.Ricci.CMOrders.omega0_ne_one
#print axioms RH.Thesis.Ricci.CMOrders.nrd_omega0
#print axioms RH.Thesis.Ricci.CMOrders.trd_omega0
#print axioms RH.Thesis.Ricci.CMOrders.omega0_isQuadraticDatum
#print axioms RH.Thesis.Ricci.CMOrders.omega0_isUnitOf
#print axioms RH.Thesis.Ricci.CMOrders.star_omega0
#print axioms RH.Thesis.Ricci.CMOrders.omega0Bar_mem_Lam0
#print axioms RH.Thesis.Ricci.CMOrders.omega0Bar_isQuadraticDatum
#print axioms RH.Thesis.Ricci.CMOrders.jA_eq
#print axioms RH.Thesis.Ricci.CMOrders.jA_mem
#print axioms RH.Thesis.Ricci.CMOrders.jA_mem_Lam0
#print axioms RH.Thesis.Ricci.CMOrders.nrd_jA
#print axioms RH.Thesis.Ricci.CMOrders.trd_jA
#print axioms RH.Thesis.Ricci.CMOrders.jA_isQuadraticDatum
#print axioms RH.Thesis.Ricci.CMOrders.jA_conj
#print axioms RH.Thesis.Ricci.CMOrders.jA_conj
#print axioms RH.Thesis.Ricci.CMOrders.integral_e0
#print axioms RH.Thesis.Ricci.CMOrders.integral_e1
#print axioms RH.Thesis.Ricci.CMOrders.integral_e2
#print axioms RH.Thesis.Ricci.CMOrders.integral_e3
#print axioms RH.Thesis.Ricci.CMOrders.f0_eq_one
#print axioms RH.Thesis.Ricci.CMOrders.mul_formula1
#print axioms RH.Thesis.Ricci.CMOrders.memO1_one
#print axioms RH.Thesis.Ricci.CMOrders.memO1_zero
#print axioms RH.Thesis.Ricci.CMOrders.memO1_add
#print axioms RH.Thesis.Ricci.CMOrders.memO1_neg
#print axioms RH.Thesis.Ricci.CMOrders.memO1_sub
#print axioms RH.Thesis.Ricci.CMOrders.memO1_mul
#print axioms RH.Thesis.Ricci.CMOrders.memO1_f0
#print axioms RH.Thesis.Ricci.CMOrders.memO1_f1
#print axioms RH.Thesis.Ricci.CMOrders.memO1_f2
#print axioms RH.Thesis.Ricci.CMOrders.memO1_f3
#print axioms RH.Thesis.Ricci.CMOrders.mem_Lam1
#print axioms RH.Thesis.Ricci.CMOrders.f0_mem_Lam1
#print axioms RH.Thesis.Ricci.CMOrders.f1_mem_Lam1
#print axioms RH.Thesis.Ricci.CMOrders.f2_mem_Lam1
#print axioms RH.Thesis.Ricci.CMOrders.f3_mem_Lam1
#print axioms RH.Thesis.Ricci.CMOrders.eq_rat_comb1
#print axioms RH.Thesis.Ricci.CMOrders.isOrder_Lam1
#print axioms RH.Thesis.Ricci.CMOrders.iB_eq
#print axioms RH.Thesis.Ricci.CMOrders.iB_mem
#print axioms RH.Thesis.Ricci.CMOrders.iB_mem_Lam1
#print axioms RH.Thesis.Ricci.CMOrders.iB_sq
#print axioms RH.Thesis.Ricci.CMOrders.nrd_iB
#print axioms RH.Thesis.Ricci.CMOrders.trd_iB
#print axioms RH.Thesis.Ricci.CMOrders.iB_isQuadraticDatum
#print axioms RH.Thesis.Ricci.CMOrders.iB_isUnitOf
#print axioms RH.Thesis.Ricci.CMOrders.jB_eq
#print axioms RH.Thesis.Ricci.CMOrders.jB_eq
#print axioms RH.Thesis.Ricci.CMOrders.jB_mem
#print axioms RH.Thesis.Ricci.CMOrders.jB_mem_Lam1
#print axioms RH.Thesis.Ricci.CMOrders.nrd_jB
#print axioms RH.Thesis.Ricci.CMOrders.trd_jB
#print axioms RH.Thesis.Ricci.CMOrders.jB_isQuadraticDatum
#print axioms RH.Thesis.Ricci.CMOrders.jB_conj
#print axioms RH.Thesis.Ricci.CMOrders.jB_conj
#print axioms RH.Thesis.Ricci.CMOrders.integral_f0
#print axioms RH.Thesis.Ricci.CMOrders.integral_f1
#print axioms RH.Thesis.Ricci.CMOrders.integral_f2
#print axioms RH.Thesis.Ricci.CMOrders.integral_f3
#print axioms RH.Thesis.Ricci.FLTPortCopy.QuaternionAlgebra.mul_star_eq_coe_nrd
#print axioms RH.Thesis.Ricci.FLTPortCopy.QuaternionAlgebra.star_mul_eq_coe_nrd
#print axioms RH.Thesis.Ricci.FLTPortCopy.QuaternionAlgebra.add_star_eq_coe_trd
#print axioms RH.Thesis.Ricci.FLTPortCopy.QuaternionAlgebra.isQuadraticDatum_iff
#print axioms RH.Thesis.Ricci.CMOrders.jA_conj'
#print axioms RH.Thesis.Ricci.CMOrders.jB_conj'
#print axioms RH.Thesis.Ricci.CMOrders.jA_normalizes  -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Thesis.Ricci.CMOrders.jB_normalizes  -- [propext, Classical.choice, Quot.sound]
-/
