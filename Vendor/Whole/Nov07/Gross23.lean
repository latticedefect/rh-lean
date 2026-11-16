-- VENDORED from intake/raw/plans_2026-11-07/fold_rungs/Gross23.lean@a1524942 (whole file, sealed as it is; source sha256 c3f9b067dbd4779aaa7b72caa0b7afca93066d8b2a328a79841e6d6713940670): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Vendor.Nov06.MaximalLam1

/-!
# The three Gross lattices at the Leech prime 23

At `p = 23` the Brandt module has three vertices, `j = 0, 1728, 19`, all `𝔽₂₃`-rational. The orders of the first two
are the sealed `Lam0 7` and `Lam1 5` (their maximality and Gross lattices are in `MaximalLam0.lean` and
`GrossLattice.lean`). This file adds the third:

* `O19 = ℤ⟨1, (1 + j)/2, (i + 5k)/4, 2k⟩ ⊂ ℍ[ℚ, −1, −23]` is an order (`isOrder_O19`, from its multiplication table
  `mul_formula19`) and a maximal order (`isMaximalOrder_O19`: integral traces and norm force the coordinates, with `−1` not
  a square mod 23). It is the right order of the two norm-2 left ideals of `Lam1 5` other than the loop, the row
  `[0, 1, 2]` of `B₂(23)`.
* Its Gross lattice is `{(c/2) i + b j + (5c/2 + 4d) k}` with norm `144c² + 460cd + 368d² + 23b²`. After a unimodular
  change of variables this is `Q19 = 8x² − 4xy + 12y² + 23z² = 4(2x² − xy + 3y²) + 23z²`, with successive minima
  `8, 12, 23`.
* The `j = 1728` Gross form at 23 is `Q1728 = 4(x² + xy + 6y²) + 23z²`. So the `j = 1728` and `j = 19` Gross lattices
  are each `4 ×` a binary form of discriminant `−23`, plus `⟨23⟩`. These binary forms are the principal class and
  the class `(2, ±1, 3)` of `ℚ(√−23)`, which has class number 3.
* `θ₍₁,₁,₆₎ − θ₍₂,₋₁,₃₎ = 2 η(z) η(23z)` holds coefficient by coefficient to `q⁶⁰` (`eta_identity`). `η(z)η(23z)` is the
  eta product of the `M₂₄` cycle shape `1·23`.
* The photon line: with `r₀, r₁₇₂₈, r₁₉` the numbers of Gross vectors of norm `D` (the `j = 0` form is
  `Q0 = 3b² + 4bd + 92c² + 92cd + 32d²`), `2 (2r₀ + 3r₁₇₂₈ + 6r₁₉)(D) = (1 − (−D/23)) · 12 H(D)` for `1 ≤ D ≤ 80`
  (`photon_classNumber`), with masses `2, 3, 6` and `H` the Hurwitz class number.
* The golden line: the left eigenvector `(λ + 1, −λ − 2, 1)` of `B₂(23)` for `λ² + λ − 1 = 0` combines the three theta
  series into coefficients `c(D) = α(D) + β(D) λ`, `α = r₀ − 2r₁₇₂₈ + r₁₉`, `β = r₀ − r₁₇₂₈` (`golden_coeffs`).

Classically (Gross 1987, Waldspurger; not in Lean): the photon combination is the weight-`3/2` Eisenstein series, and
`c(D)²` is proportional to the central value `L(f, χ₋D, 1)` of the golden newform of level 23.
-/

set_option autoImplicit false

open scoped Quaternion
open QuaternionAlgebra Polynomial RH.Thesis.Ricci.CMOrders Matrix

namespace RH.Gross23

/-! ## The order `O19` -/

/-- `ℍ[ℚ, −1, −23]`, as the sealed `BB 5`. -/
abbrev B23 := BB 5

def g0 : B23 := ⟨1, 0, 0, 0⟩
def g1 : B23 := ⟨1 / 2, 0, 1 / 2, 0⟩
def g2 : B23 := ⟨0, 1 / 4, 0, 5 / 4⟩
def g3 : B23 := ⟨0, 0, 0, 2⟩

/-- Membership in `O19`: an integer combination of `g0, g1, g2, g3`. -/
def memO19 (x : B23) : Prop := ∃ a b c d : ℤ, x = a • g0 + b • g1 + c • g2 + d • g3

/-- `O19 = ℤ⟨1, (1 + j)/2, (i + 5k)/4, 2k⟩`. -/
def O19 : Submodule ℤ B23 := Submodule.span ℤ {g0, g1, g2, g3}

/-- **The multiplication table of `O19`.**
Proof path: closure of `O19` under multiplication, so `O19` is an order. -/
theorem mul_formula19 (a b c d A B C D : ℤ) :
    (a • g0 + b • g1 + c • g2 + d • g3) * (A • g0 + B • g1 + C • g2 + D • g3) =
      (a * A - 6 * b * B - 36 * c * C - 57 * c * D - 58 * d * C - 92 * d * D) • g0
      + (a * B + b * A + b * B - c * D + d * C) • g1
      + (a * C + 58 * b * C + 92 * b * D + c * A - 57 * c * B - 92 * d * B) • g2
      + (a * D - 36 * b * C - 57 * b * D + 36 * c * B + d * A + 58 * d * B) • g3 := by
  ext <;> simp [g0, g1, g2, g3] <;> ring

theorem memO19_mul {x y : B23} (hx : memO19 x) (hy : memO19 y) : memO19 (x * y) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨A, B, C, D, rfl⟩ := hy
  rw [mul_formula19]
  exact ⟨_, _, _, _, rfl⟩

theorem mem_O19 {x : B23} : x ∈ O19 ↔ memO19 x := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun x _ => memO19 x) ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl | rfl | rfl)
      exacts [⟨1, 0, 0, 0, by simp⟩, ⟨0, 1, 0, 0, by simp⟩, ⟨0, 0, 1, 0, by simp⟩, ⟨0, 0, 0, 1, by simp⟩]
    · exact ⟨0, 0, 0, 0, by simp⟩
    · rintro x y - - ⟨a, b, c, d, rfl⟩ ⟨A, B, C, D, rfl⟩
      exact ⟨a + A, b + B, c + C, d + D, by simp only [add_smul]; abel⟩
    · rintro k x - ⟨a, b, c, d, rfl⟩
      exact ⟨k * a, k * b, k * c, k * d, by simp only [smul_add, smul_smul]⟩
  · rintro ⟨a, b, c, d, rfl⟩
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem eq_rat_comb19 (x : B23) :
    x = (x.re - x.imJ) • g0 + (2 * x.imJ) • g1 + (4 * x.imI) • g2 + ((x.imK - 5 * x.imI) / 2) • g3 := by
  ext <;> simp [g0, g1, g2, g3] <;> ring

/-- **`O19` is an order of `ℍ[ℚ, −1, −23]`.**
Proof path: the endomorphism ring of the `j = 19` vertex at the Leech prime. -/
theorem isOrder_O19 : IsOrder O19 where
  one_mem := mem_O19.2 ⟨1, 0, 0, 0, by ext <;> simp [g0, g1, g2, g3]⟩
  mul_mem := fun _ _ hx hy => mem_O19.2 (memO19_mul (mem_O19.1 hx) (mem_O19.1 hy))
  spanTop := by
    rw [eq_top_iff]
    intro x _
    rw [eq_rat_comb19 x]
    have h0 : g0 ∈ O19 := Submodule.subset_span (by simp)
    have h1 : g1 ∈ O19 := Submodule.subset_span (by simp)
    have h2 : g2 ∈ O19 := Submodule.subset_span (by simp)
    have h3 : g3 ∈ O19 := Submodule.subset_span (by simp)
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span h0))
      (Submodule.smul_mem _ _ (Submodule.subset_span h1)))
      (Submodule.smul_mem _ _ (Submodule.subset_span h2)))
      (Submodule.smul_mem _ _ (Submodule.subset_span h3))
  fg := Submodule.fg_span (Set.toFinite _)

theorem parity4_23 : ∀ a b : ZMod 4, a ^ 2 + 3 * b ^ 2 = 0 → (a - b = 0 ∨ a - b = 2) := by decide

/-- **The arithmetic of maximality at 23.** Rationals with integral `2q₀`, `q₀ − 23q₂`, `(q₁ + 115q₃)/2`, `92q₃` and
`q₀² + q₁² + 23q₂² + 23q₃²` are the coordinates of a point of `O19`.
Proof path: pins an element of an order above `O19` inside `O19`. -/
theorem coords_of_integral19 (q0 q1 q2 q3 : ℚ)
    (h0 : ∃ t : ℤ, 2 * q0 = t) (h1 : ∃ t : ℤ, q0 - 23 * q2 = t)
    (h2 : ∃ t : ℤ, q1 + 115 * q3 = 2 * t) (h3 : ∃ t : ℤ, 92 * q3 = t)
    (hn : ∃ n : ℤ, q0 ^ 2 + q1 ^ 2 + 23 * q2 ^ 2 + 23 * q3 ^ 2 = n) :
    ∃ a b c d : ℤ, q0 = a + b / 2 ∧ q1 = c / 4 ∧ q2 = b / 2 ∧ q3 = 5 * c / 4 + 2 * d := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  obtain ⟨t0, ht0⟩ := h0; obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2; obtain ⟨t3, ht3⟩ := h3
  obtain ⟨N, hN⟩ := hn
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = t0 - 2 * t1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = 8 * t2 - 5 * t3 := ⟨_, rfl⟩
  have hq2 : 46 * q2 = s := by rw [hs]; push_cast; linarith
  have hq1 : 4 * q1 = u := by rw [hu]; push_cast; linarith
  have hE : 92 * t0 ^ 2 + 23 * u ^ 2 + 4 * s ^ 2 + t3 ^ 2 = 368 * N := by
    have : ((92 * t0 ^ 2 + 23 * u ^ 2 + 4 * s ^ 2 + t3 ^ 2 : ℤ) : ℚ) = ((368 * N : ℤ) : ℚ) := by
      push_cast
      rw [← ht0, ← hq1, ← hq2, ← ht3, ← hN]
      ring
    exact_mod_cast this
  obtain ⟨⟨k, hk⟩, ⟨τ, hτ⟩⟩ := RH.MaximalLam1.dvd_of_sq_add_sq_vendored 23 (by norm_num) (2 * s) t3
    ⟨16 * N - 4 * t0 ^ 2 - u ^ 2, by push_cast; linear_combination hE⟩
  push_cast at hk hτ
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤ, s = 23 * σ := ⟨s / 23, by omega⟩
  have E2 : 4 * t0 ^ 2 + u ^ 2 + 92 * σ ^ 2 + 23 * τ ^ 2 = 16 * N := by
    have h' : (23 : ℤ) * (4 * t0 ^ 2 + u ^ 2 + 92 * σ ^ 2 + 23 * τ ^ 2) = 23 * (16 * N) := by
      rw [hσ, hτ] at hE; linear_combination hE
    exact mul_left_cancel₀ (by norm_num) h'
  have hu' : u = 8 * t2 - 115 * τ := by rw [hu, hτ]; ring
  have E3 : t0 ^ 2 + 23 * σ ^ 2 = 4 * (N - 4 * t2 ^ 2 + 115 * t2 * τ - 828 * τ ^ 2) := by
    have h' : (4 : ℤ) * (t0 ^ 2 + 23 * σ ^ 2) = 4 * (4 * (N - 4 * t2 ^ 2 + 115 * t2 * τ - 828 * τ ^ 2)) := by
      rw [hu'] at E2; linear_combination E2
    exact mul_left_cancel₀ (by norm_num) h'
  have Z : (t0 : ZMod 4) ^ 2 + 3 * (σ : ZMod 4) ^ 2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 4) E3; push_cast at this
    rw [show (4 : ZMod 4) = 0 by decide, zero_mul, show (23 : ZMod 4) = 3 by decide] at this
    exact this
  obtain ⟨g, hg⟩ := RH.MaximalLam1.two_dvd_of_zmod4_vendored (x := t0 - σ) (by push_cast; exact parity4_23 _ _ Z)
  refine ⟨g, σ, 8 * t2 - 115 * τ, 72 * τ - 5 * t2, ?_, ?_, ?_, ?_⟩
  · have e : (t0 : ℚ) = 2 * g + σ := by exact_mod_cast (by linarith : t0 = 2 * g + σ)
    linarith
  · have e : (u : ℚ) = 8 * t2 - 115 * τ := by exact_mod_cast hu'
    push_cast; linarith
  · have e : (s : ℚ) = 23 * σ := by exact_mod_cast hσ
    linarith
  · have e : (t3 : ℚ) = 23 * τ := by exact_mod_cast hτ
    push_cast; linarith

/-- **`O19` is a maximal order of `ℍ[ℚ, −1, −23]`.**
Proof path: the third vertex of the Brandt module at the Leech prime, whose Gross lattice completes the three. -/
theorem isMaximalOrder_O19 : IsMaximalOrder O19 := by
  refine ⟨isOrder_O19, fun Λ hΛ hle => le_antisymm (fun x hx => ?_) hle⟩
  have hf : ∀ z ∈ ({g0, g1, g2, g3} : Set B23), z ∈ Λ := fun z hz => hle (Submodule.subset_span hz)
  have hint : ∀ y ∈ Λ, (∃ n : ℤ, 2 * y.re = n) ∧ ∃ n : ℤ, RH.MaximalLam1.nrd 5 y = n := fun y hy =>
    RH.MaximalLam1.trd_nrd_int_vendored 5 y (RH.MaximalLam1.isIntegral_of_isOrder_vendored hΛ hy)
  obtain ⟨⟨t0, ht0⟩, ⟨n, hn⟩⟩ := hint x hx
  obtain ⟨⟨t1, ht1⟩, -⟩ := hint _ (hΛ.mul_mem hx (hf g1 (by simp)))
  obtain ⟨⟨t2, ht2⟩, -⟩ := hint _ (hΛ.mul_mem hx (hf g2 (by simp)))
  obtain ⟨⟨t3, ht3⟩, -⟩ := hint _ (hΛ.mul_mem hx (hf g3 (by simp)))
  simp [g1, g2, g3] at ht1 ht2 ht3
  simp [RH.MaximalLam1.nrd] at hn
  norm_num at ht1 ht2 ht3 hn
  obtain ⟨a, b, c, d, h0, h1, h2, h3⟩ := coords_of_integral19 x.re x.imI x.imJ x.imK ⟨t0, ht0⟩
    ⟨t1, by linear_combination ht1⟩ ⟨-t2, by push_cast; linear_combination (-2 : ℚ) * ht2⟩
    ⟨-t3, by push_cast; linear_combination -ht3⟩ ⟨n, by linear_combination hn⟩
  rw [mem_O19]
  exact ⟨a, b, c, d, by ext <;> simp [g0, g1, g2, g3, h0, h1, h2, h3] <;> ring⟩

/-! ## The Gross lattice of `O19` -/

/-- The Gross map `x ↦ 2x − Tr x`, in coordinates. -/
def gross (x : B23) : B23 := ⟨0, 2 * x.imI, 2 * x.imJ, 2 * x.imK⟩

/-- The Gross vector `(c/2) i + b j + (5c/2 + 4d) k`. -/
def grossVec19 (b c d : ℤ) : B23 := ⟨0, c / 2, b, 5 * c / 2 + 4 * d⟩

/-- **The Gross lattice of `O19` is `{(c/2) i + b j + (5c/2 + 4d) k : b, c, d ∈ ℤ}`.**
Proof path: the per-vertex lattice at the `j = 19` vertex. -/
theorem mem_grossLattice19_iff (y : B23) :
    (∃ x ∈ O19, gross x = y) ↔ ∃ b c d : ℤ, y = grossVec19 b c d := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, b, c, d, rfl⟩ := mem_O19.1 hx
    refine ⟨b, c, d, ?_⟩
    ext <;> simp [gross, grossVec19, g0, g1, g2, g3] <;> ring
  · rintro ⟨b, c, d, rfl⟩
    refine ⟨b • g1 + c • g2 + d • g3, mem_O19.2 ⟨0, b, c, d, by simp⟩, ?_⟩
    ext <;> simp [gross, grossVec19, g1, g2, g3] <;> ring

/-- **The norm on the Gross lattice of `O19` is `144c² + 460cd + 368d² + 23b²`.**
Proof path: the ternary form of the `j = 19` vertex. -/
theorem nrd_grossVec19 (b c d : ℤ) :
    RH.MaximalLam1.nrd 5 (grossVec19 b c d) = ((144 * c ^ 2 + 460 * c * d + 368 * d ^ 2 + 23 * b ^ 2 : ℤ) : ℚ) := by
  simp [RH.MaximalLam1.nrd, grossVec19]
  ring

/-- The reduced `j = 19` Gross form `8x² − 4xy + 12y² + 23z²`. -/
def Q19 (x y z : ℤ) : ℤ := 8 * x ^ 2 - 4 * x * y + 12 * y ^ 2 + 23 * z ^ 2

/-- **The unimodular change `(c, d) = (−3x − 5y, 2x + 3y)` takes the `O19` Gross norm to `Q19`.**
Proof path: the reduced form of the `j = 19` Gross lattice. -/
theorem grossVec19_reduce (x y z : ℤ) :
    144 * (-3 * x - 5 * y) ^ 2 + 460 * (-3 * x - 5 * y) * (2 * x + 3 * y) + 368 * (2 * x + 3 * y) ^ 2 + 23 * z ^ 2 =
      Q19 x y z ∧ (!![-3, -5; 2, 3] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  refine ⟨by unfold Q19; ring, by simp [Matrix.det_fin_two]⟩

/-- The `j = 1728` Gross form at 23 (the Gross norm of `Lam1 5`, `(2b + d)² + 23(c² + d²)`, with `y = d`, `z = c`). -/
def Q1728 (x y z : ℤ) : ℤ := 4 * (x ^ 2 + x * y + 6 * y ^ 2) + 23 * z ^ 2

/-- The `j = 0` Gross form at 23 (the Gross norm of `Lam0 7`). -/
def Q0 (b c d : ℤ) : ℤ := 3 * b ^ 2 + 4 * b * d + 92 * c ^ 2 + 92 * c * d + 32 * d ^ 2

/-- **The `j = 1728` and `j = 19` Gross forms are `4 ×` a binary form of discriminant `−23`, plus `23z²`.**
`Q1728 = 4(x² + xy + 6y²) + 23z²` comes from `(2b + d)² + 23(c² + d²)`, and `Q19 = 4(2x² − xy + 3y²) + 23z²`.
Proof path: the two Gross lattices carry the class group of `ℚ(√−23)`. -/
theorem gross_split (b c d x y z : ℤ) :
    (2 * b + d) ^ 2 + 23 * (c ^ 2 + d ^ 2) = Q1728 b d c ∧ Q19 x y z = 4 * (2 * x ^ 2 - x * y + 3 * y ^ 2) + 23 * z ^ 2 := by
  constructor
  · unfold Q1728; ring
  · unfold Q19; ring

theorem one_le_sq {x : ℤ} (hx : x ≠ 0) : 1 ≤ x ^ 2 := by
  have := sq_pos_of_ne_zero hx; omega

/-- **Successive minima `8, 12, 23` of the `j = 19` Gross lattice.** Every nonzero vector has `Q19 ≥ 8`, every vector
off the line `(x, 0, 0)` has `Q19 ≥ 12`, every vector with `z ≠ 0` has `Q19 ≥ 23`; attained at `(1,0,0)`, `(0,1,0)`,
`(0,0,1)`.
Proof path: at the `j = 19` vertex, `D₁ = 8`, `D₂ = 12`, `D₃ = p`. -/
theorem Q19_minima :
    (∀ x y z : ℤ, (x, y, z) ≠ (0, 0, 0) → 8 ≤ Q19 x y z) ∧
      (∀ x y z : ℤ, (y, z) ≠ (0, 0) → 12 ≤ Q19 x y z) ∧
      (∀ x y z : ℤ, z ≠ 0 → 23 ≤ Q19 x y z) ∧
      Q19 1 0 0 = 8 ∧ Q19 0 1 0 = 12 ∧ Q19 0 0 1 = 23 := by
  have key : ∀ x y z : ℤ, 2 * Q19 x y z = (4 * x - y) ^ 2 + 23 * y ^ 2 + 46 * z ^ 2 := by
    intro x y z; unfold Q19; ring
  have hz : ∀ x y z : ℤ, z ≠ 0 → 23 ≤ Q19 x y z := by
    intro x y z h
    have := key x y z
    nlinarith [one_le_sq h, sq_nonneg (4 * x - y), sq_nonneg y]
  have hy : ∀ x y z : ℤ, (y, z) ≠ (0, 0) → 12 ≤ Q19 x y z := by
    intro x y z h
    by_cases h' : z = 0
    · subst h'
      have hy0 : y ≠ 0 := by rintro rfl; exact h rfl
      have := key x y 0
      have : 23 ≤ 2 * Q19 x y 0 := by nlinarith [one_le_sq hy0, sq_nonneg (4 * x - y)]
      omega
    · linarith [hz x y z h']
  refine ⟨?_, hy, hz, by decide, by decide, by decide⟩
  intro x y z h
  by_cases h' : (y, z) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    have hx : x ≠ 0 := by rintro rfl; exact h rfl
    unfold Q19; nlinarith [one_le_sq hx]
  · linarith [hy x y z h']

/-! ## Theta coefficients -/

/-- The number of `(x, y, z)` in the box `[−R₁, R₁] × [−R₂, R₂] × [−R₃, R₃]` with `Q = D`. -/
def boxCount (Q : ℤ → ℤ → ℤ → ℤ) (R₁ R₂ R₃ : ℕ) (D : ℤ) : ℕ :=
  ((Finset.range (2 * R₁ + 1) ×ˢ Finset.range (2 * R₂ + 1) ×ˢ Finset.range (2 * R₃ + 1)).filter
    (fun v => Q ((v.1 : ℤ) - R₁) ((v.2.1 : ℤ) - R₂) ((v.2.2 : ℤ) - R₃) = D)).card

/-- `r₁₇₂₈(D)`, `r₁₉(D)`, `r₀(D)`: the numbers of Gross vectors of norm `D` at the three vertices (box counts). -/
def r1728 (D : ℤ) : ℕ := boxCount Q1728 4 1 1 D
def r19 (D : ℤ) : ℕ := boxCount Q19 3 2 1 D
def r0 (D : ℤ) : ℕ := boxCount Q0 7 1 3 D

theorem abs_le_of_sq_le {x n : ℤ} (h : x ^ 2 ≤ (n + 1) ^ 2 - 1) (hn : 0 ≤ n) : -n ≤ x ∧ x ≤ n := by
  constructor <;> nlinarith [sq_nonneg (x + n + 1), sq_nonneg (x - n - 1)]

/-- **The boxes contain every Gross vector of norm at most 80**, so `r1728`, `r19`, `r0` count all of them.
Proof path: the theta coefficients below are the full lattice counts. -/
theorem boxes_complete :
    (∀ x y z : ℤ, Q1728 x y z ≤ 80 → (-4 ≤ x ∧ x ≤ 4) ∧ (-1 ≤ y ∧ y ≤ 1) ∧ (-1 ≤ z ∧ z ≤ 1)) ∧
      (∀ x y z : ℤ, Q19 x y z ≤ 80 → (-3 ≤ x ∧ x ≤ 3) ∧ (-2 ≤ y ∧ y ≤ 2) ∧ (-1 ≤ z ∧ z ≤ 1)) ∧
      (∀ b c d : ℤ, Q0 b c d ≤ 80 → (-7 ≤ b ∧ b ≤ 7) ∧ (-1 ≤ c ∧ c ≤ 1) ∧ (-3 ≤ d ∧ d ≤ 3)) := by
  refine ⟨fun x y z h => ?_, fun x y z h => ?_, fun b c d h => ?_⟩
  · have e : Q1728 x y z = (2 * x + y) ^ 2 + 23 * y ^ 2 + 23 * z ^ 2 := by unfold Q1728; ring
    rw [e] at h
    have hy := abs_le_of_sq_le (x := y) (n := 1) (by nlinarith [sq_nonneg (2 * x + y), sq_nonneg z]) (by norm_num)
    have hz := abs_le_of_sq_le (x := z) (n := 1) (by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]) (by norm_num)
    have hxy := abs_le_of_sq_le (x := 2 * x + y) (n := 8) (by nlinarith [sq_nonneg y, sq_nonneg z]) (by norm_num)
    refine ⟨⟨by omega, by omega⟩, hy, hz⟩
  · have e : 2 * Q19 x y z = (4 * x - y) ^ 2 + 23 * y ^ 2 + 46 * z ^ 2 := by unfold Q19; ring
    have hy := abs_le_of_sq_le (x := y) (n := 2) (by nlinarith [sq_nonneg (4 * x - y), sq_nonneg z]) (by norm_num)
    have hz := abs_le_of_sq_le (x := z) (n := 1) (by nlinarith [sq_nonneg (4 * x - y), sq_nonneg y]) (by norm_num)
    have hxy := abs_le_of_sq_le (x := 4 * x - y) (n := 12) (by nlinarith [sq_nonneg y, sq_nonneg z]) (by norm_num)
    refine ⟨⟨by omega, by omega⟩, hy, hz⟩
  · have e : 3 * Q0 b c d = (3 * b + 2 * d) ^ 2 + 69 * c ^ 2 + 23 * (3 * c + 2 * d) ^ 2 := by unfold Q0; ring
    have hc := abs_le_of_sq_le (x := c) (n := 1)
      (by nlinarith [sq_nonneg (3 * b + 2 * d), sq_nonneg (3 * c + 2 * d)]) (by norm_num)
    have hcd := abs_le_of_sq_le (x := 3 * c + 2 * d) (n := 3)
      (by nlinarith [sq_nonneg (3 * b + 2 * d), sq_nonneg c]) (by norm_num)
    have hbd := abs_le_of_sq_le (x := 3 * b + 2 * d) (n := 15)
      (by nlinarith [sq_nonneg c, sq_nonneg (3 * c + 2 * d)]) (by norm_num)
    refine ⟨⟨by omega, by omega⟩, hc, ⟨by omega, by omega⟩⟩

/-! ## The photon line: class numbers -/

/-- `12 H(D)`, twelve times the Hurwitz class number: reduced forms `(a, b, c)` of discriminant `−D` (`−a < b ≤ a ≤ c`,
`b ≥ 0` if `a = c`), weighted `12`, or `6` for `a(x² + y²)`, or `4` for `a(x² + xy + y²)`. -/
def hurwitz12 (D : ℕ) : ℕ :=
  ∑ a ∈ Finset.Icc 1 (Nat.sqrt D), ∑ j ∈ Finset.range (2 * a), let b : ℤ := (j : ℤ) - a + 1
    if (4 * (a : ℤ)) ∣ b ^ 2 + D ∧ (a : ℤ) ≤ (b ^ 2 + D) / (4 * a) ∧ ((a : ℤ) = (b ^ 2 + D) / (4 * a) → 0 ≤ b) then
      (if b = 0 ∧ (a : ℤ) = (b ^ 2 + D) / (4 * a) then 6
        else if b = a ∧ (a : ℤ) = (b ^ 2 + D) / (4 * a) then 4 else 12)
    else 0

/-- `(−D/23)`: `0` if `23 ∣ D`, `1` if `−D` is a nonzero square mod 23, `−1` otherwise. -/
def chi23 (D : ℕ) : ℤ :=
  if (D : ZMod 23) = 0 then 0 else if ∃ r : ZMod 23, r * r = -(D : ZMod 23) then 1 else -1

/-- **The photon line at 23 is the class number.** For `1 ≤ D ≤ 80`,
`2 (2 r₀(D) + 3 r₁₇₂₈(D) + 6 r₁₉(D)) = (1 − (−D/23)) · 12 H(D)`: the mass-weighted count of Gross vectors of norm `D`
is the Hurwitz class number, with the local factor at 23.
Proof path: the photon's weight-`3/2` lift, read off the three Gross lattices, is the class-number series. -/
theorem photon_classNumber :
    ∀ D ∈ Finset.Icc (1 : ℕ) 80, 2 * (2 * (r0 D : ℤ) + 3 * r1728 D + 6 * r19 D) = (1 - chi23 D) * hurwitz12 D := by
  decide +kernel

/-- **No Gross vector at 23 has norm `D` when `−D` is a nonzero square mod 23**, for `1 ≤ D ≤ 80`.
Proof path: a vertex sees the discriminant `−D` only when 23 does not split in `ℚ(√−D)`. -/
theorem split_empty :
    ∀ D ∈ Finset.Icc (1 : ℕ) 80, chi23 D = 1 → r0 D = 0 ∧ r1728 D = 0 ∧ r19 D = 0 := by
  decide +kernel

/-! ## The golden line -/

/-- The golden coefficients `c(D) = α(D) + β(D) λ` of the combination `(λ + 1) θ₀ − (λ + 2) θ₁₇₂₈ + θ₁₉`:
`α = r₀ − 2r₁₇₂₈ + r₁₉`, `β = r₀ − r₁₇₂₈`. -/
def goldenAlpha (D : ℤ) : ℤ := r0 D - 2 * r1728 D + r19 D
def goldenBeta (D : ℤ) : ℤ := r0 D - r1728 D

/-- **`(λ + 1, −λ − 2, 1)` is a left eigenvector of `B₂(23)` (rows `j = 0, 1728, 19`) for `λ² + λ − 1 = 0`.**
Proof path: the golden combination of the three Gross theta series is the Hecke-equivariant one. -/
theorem golden_left_eigen (lam : ℝ) (h : lam ^ 2 + lam - 1 = 0) :
    Matrix.vecMul ![lam + 1, -lam - 2, 1] (!![0, 0, 3; 0, 1, 2; 1, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) =
      lam • ![lam + 1, -lam - 2, 1] := by
  ext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;>
    first | linear_combination h | linear_combination -h | linear_combination 0 * h

/-- **The golden coefficients at 23 for `D ≤ 40`** (`D = 0, …, 40`).
Proof path: the compressed twisted central values of the golden pair, read off the three Gross lattices. -/
theorem golden_coeffs :
    (List.range 41).map (fun D => (goldenAlpha D, goldenBeta D)) =
      [(0, 0), (0, 0), (0, 0), (2, 2), (-4, -2), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (4, 2),
        (0, 0), (0, 0), (0, 0), (-2, -2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-2, -2), (-6, -4),
        (0, 0), (0, 0), (-6, -2), (0, 0), (0, 0), (0, 0), (10, 6), (0, 2), (0, 0), (0, 0), (4, 0), (4, 4), (0, 0),
        (0, 0), (2, 2), (0, 0)] := by
  decide +kernel

/-! ## The eta identity -/

/-- The number of `(x, y)` in `[−R₁, R₁] × [−R₂, R₂]` with `Q = n`. -/
def boxCount2 (Q : ℤ → ℤ → ℤ) (R₁ R₂ : ℕ) (n : ℤ) : ℕ :=
  ((Finset.range (2 * R₁ + 1) ×ˢ Finset.range (2 * R₂ + 1)).filter
    (fun v => Q ((v.1 : ℤ) - R₁) ((v.2 : ℤ) - R₂) = n)).card

/-- `θ₍₁,₁,₆₎` and `θ₍₂,₋₁,₃₎` coefficients up to `q⁶⁰` (box counts). -/
def theta116 (n : ℤ) : ℕ := boxCount2 (fun x y => x ^ 2 + x * y + 6 * y ^ 2) 9 3 n
def theta213 (n : ℤ) : ℕ := boxCount2 (fun x y => 2 * x ^ 2 - x * y + 3 * y ^ 2) 6 4 n

/-- **The binary boxes contain every vector of norm at most 60.**
Proof path: the binary theta coefficients below are the full lattice counts. -/
theorem boxes2_complete :
    (∀ x y : ℤ, x ^ 2 + x * y + 6 * y ^ 2 ≤ 60 → (-9 ≤ x ∧ x ≤ 9) ∧ (-3 ≤ y ∧ y ≤ 3)) ∧
      (∀ x y : ℤ, 2 * x ^ 2 - x * y + 3 * y ^ 2 ≤ 60 → (-6 ≤ x ∧ x ≤ 6) ∧ (-4 ≤ y ∧ y ≤ 4)) := by
  refine ⟨fun x y h => ?_, fun x y h => ?_⟩
  · have hy := abs_le_of_sq_le (x := y) (n := 3) (by nlinarith [sq_nonneg (2 * x + y)]) (by norm_num)
    have hxy := abs_le_of_sq_le (x := 2 * x + y) (n := 15) (by nlinarith [sq_nonneg y]) (by norm_num)
    exact ⟨⟨by omega, by omega⟩, hy⟩
  · have hy := abs_le_of_sq_le (x := y) (n := 4) (by nlinarith [sq_nonneg (4 * x - y)]) (by norm_num)
    have hxy := abs_le_of_sq_le (x := 4 * x - y) (n := 21) (by nlinarith [sq_nonneg y]) (by norm_num)
    exact ⟨⟨by omega, by omega⟩, hy⟩

/-- Multiply a truncated `q`-series (a list of coefficients) by `1 − q^k`. -/
def mulOneSub (k : ℕ) (l : List ℤ) : List ℤ :=
  (List.range l.length).map (fun e => l.getD e 0 - if k ≤ e then l.getD (e - k) 0 else 0)

/-- The coefficients of `η(z) η(23z) = q ∏ (1 − qⁿ)(1 − q²³ⁿ)` up to `q^M`. -/
def etaEta23 (M : ℕ) : List ℤ :=
  (List.range M).foldl (fun l n => mulOneSub (23 * (n + 1)) (mulOneSub (n + 1) l))
    ((List.range (M + 1)).map (fun e => if e = 1 then 1 else 0))

/-- **`θ₍₁,₁,₆₎ − θ₍₂,₋₁,₃₎ = 2 η(z) η(23z)` to `q⁶⁰`.** The difference of the theta series of the two classes of
binary forms of discriminant `−23` is twice the eta product of the `M₂₄` cycle shape `1·23`, coefficient by coefficient
for `n ≤ 60`.
Proof path: the Leech prime's eta product is the difference of the binary parts of the `j = 1728` and `j = 19` Gross
lattices. -/
theorem eta_identity :
    (List.range 61).map (fun n => (theta116 n : ℤ) - theta213 n) = (etaEta23 60).map (2 * ·) := by
  decide +kernel

end RH.Gross23
