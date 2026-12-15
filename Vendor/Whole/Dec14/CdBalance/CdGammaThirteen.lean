import Vendor.Whole.Dec14.CdBalance.CdGammaTwo

/-!
# The global `γ` at `q' = 13`: Pizer's order in `(−2, −13)`

`13 ≡ 5 (mod 8)` is in neither of the record's families (`Lam1` needs `p ≡ 3 (mod 4)`, `Lam0` needs `p ≡ 2 (mod 3)`). The
algebra is `B13 = ℍ[ℚ, −2, −13]` and the order is Pizer's `O13 = ℤ⟨(1 + j + k)/2, (i + 2j + k)/4, j, k⟩`:

* **an order** (`isOrder_O13`): products of the basis have integer coordinates (`mul_formula13`), `1 = 2g₀ − g₂ − g₃`,
  and `O13` spans `B13`;
* **maximal** (`isMaximalOrder_O13`): an element `x` of an order containing `O13` has integral `trd(x g₀)`, `trd(x g₁)`,
  `trd(x j) = −26 x₂`, `trd(x k) = −52 x₃` and `nrd x`. The traces put `x` in the trace dual of `O13`; the norm gives
  `13 ∣ 2X₂² + X₃²` for `X₂ = 26 x₂`, `X₃ = 52 x₃`, and `−2` is not a square mod `13` (`dvd13_of_two_sq_add_sq`), so `13`
  divides both and `x ∈ O13` (`coords13_of_integral`);
* **`γ = j`** (`j13_smul_O13`): `nrd j = 13`, and in coordinates `nrd h = 10a² + 5b² + 13(…)`, so `13 ∣ nrd h` forces
  `13 ∣ a`, `13 ∣ b`, and then `j⁻¹h ∈ O13` (`j13_mul_witness`);
* **`γ` exists at `13`** (`gamma_thirteen`), in the form of `gamma_two`, `gamma_three`, `gamma_five`, `gamma_seven`.
-/

set_option autoImplicit false

noncomputable section

open scoped Quaternion Pointwise
open QuaternionAlgebra

namespace RH.CdBalance

section Thirteen

/-- The definite algebra `ℍ[ℚ, −2, −13]`: `i² = −2`, `j² = −13`, `k = ij`. -/
abbrev B13 := ℍ[ℚ, -2, -13]

/-- `(1 + j + k)/2`. -/
def g13_0 : B13 := ⟨1 / 2, 0, 1 / 2, 1 / 2⟩

/-- `(i + 2j + k)/4`. -/
def g13_1 : B13 := ⟨0, 1 / 4, 1 / 2, 1 / 4⟩

/-- `j`. -/
def g13_2 : B13 := ⟨0, 0, 1, 0⟩

/-- `k`. -/
def g13_3 : B13 := ⟨0, 0, 0, 1⟩

/-- Pizer's order `O13 = ℤ⟨(1 + j + k)/2, (i + 2j + k)/4, j, k⟩` in `(−2, −13)`. -/
def O13 : Submodule ℤ B13 := Submodule.span ℤ {g13_0, g13_1, g13_2, g13_3}

/-- `x` has integer coordinates in the basis `g₀, g₁, g₂, g₃`. -/
def memO13 (x : B13) : Prop := ∃ a b c d : ℤ, x = a • g13_0 + b • g13_1 + c • g13_2 + d • g13_3

/-- The products of the basis of `O13` have integer coordinates: the product of two integer combinations, in coordinates. -/
theorem mul_formula13 (a b c d A B C D : ℤ) :
    (a • g13_0 + b • g13_1 + c • g13_2 + d • g13_3) * (A • g13_0 + B • g13_1 + C • g13_2 + D • g13_3) =
      (-19*a*A - 13*a*B - 13*a*C - 26*a*D - 13*b*A - 10*b*B - 13*b*C - 13*b*D - 13*c*A - 13*c*B - 26*c*C
        - 26*d*A - 13*d*B - 52*d*D) • g13_0
      + (-6*a*B - 26*a*C + 26*a*D + 7*b*A - 13*b*C + 26*b*D + 26*c*A + 13*c*B + 52*c*D - 26*d*A - 26*d*B
        - 52*d*C) • g13_1
      + (10*a*A + 10*a*B + 20*a*C + 3*b*A + 5*b*B + 13*b*C - 7*b*D - 6*c*A + 13*c*C - 26*c*D + 26*d*A + 20*d*B
        + 26*d*C + 26*d*D) • g13_2
      + (10*a*A + 8*a*B + 13*a*C + 7*a*D + 5*b*A + 5*b*B + 10*b*C + 3*c*B + 13*c*C - 13*c*D + 20*d*A + 13*d*B
        + 13*d*C + 26*d*D) • g13_3 := by
  ext <;> simp [g13_0, g13_1, g13_2, g13_3] <;> ring

theorem memO13_zero : memO13 0 := ⟨0, 0, 0, 0, by simp⟩

theorem memO13_add {x y : B13} (hx : memO13 x) (hy : memO13 y) : memO13 (x + y) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨A, B, C, D, rfl⟩ := hy
  exact ⟨a + A, b + B, c + C, d + D, by simp only [add_smul]; abel⟩

theorem memO13_mul {x y : B13} (hx : memO13 x) (hy : memO13 y) : memO13 (x * y) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨A, B, C, D, rfl⟩ := hy
  rw [mul_formula13]
  exact ⟨_, _, _, _, rfl⟩

theorem mem_O13 {x : B13} : x ∈ O13 ↔ memO13 x := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun x _ => memO13 x) ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl | rfl | rfl)
      exacts [⟨1, 0, 0, 0, by simp⟩, ⟨0, 1, 0, 0, by simp⟩, ⟨0, 0, 1, 0, by simp⟩, ⟨0, 0, 0, 1, by simp⟩]
    · exact memO13_zero
    · intro x y _ _ hx hy; exact memO13_add hx hy
    · intro n x _ hx
      obtain ⟨a, b, c', d, rfl⟩ := hx
      exact ⟨n * a, n * b, n * c', n * d, by simp only [smul_add, smul_smul]⟩
  · rintro ⟨a, b, c, d, rfl⟩
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem g13_0_mem : g13_0 ∈ O13 := Submodule.subset_span (by simp)
theorem g13_1_mem : g13_1 ∈ O13 := Submodule.subset_span (by simp)
theorem g13_2_mem : g13_2 ∈ O13 := Submodule.subset_span (by simp)
theorem g13_3_mem : g13_3 ∈ O13 := Submodule.subset_span (by simp)

/-- Every element of `B13` is a `ℚ`-combination of `g₀ … g₃`. -/
theorem eq_rat_comb13 (x : B13) :
    x = (2 * x.re) • g13_0 + (4 * x.imI) • g13_1 + (x.imJ - x.re - 2 * x.imI) • g13_2 +
      (x.imK - x.re - x.imI) • g13_3 := by
  ext <;> simp [g13_0, g13_1, g13_2, g13_3] <;> ring

/-- **`O13` is an order** of `(−2, −13)`. -/
theorem isOrder_O13 : IsOrder O13 where
  one_mem := mem_O13.2 ⟨2, 0, -1, -1, by ext <;> simp [g13_0, g13_1, g13_2, g13_3]⟩
  mul_mem := fun _ _ hx hy => mem_O13.2 (memO13_mul (mem_O13.1 hx) (mem_O13.1 hy))
  spanTop := by
    rw [eq_top_iff]
    intro x _
    rw [eq_rat_comb13 x]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span g13_0_mem))
      (Submodule.smul_mem _ _ (Submodule.subset_span g13_1_mem)))
      (Submodule.smul_mem _ _ (Submodule.subset_span g13_2_mem)))
      (Submodule.smul_mem _ _ (Submodule.subset_span g13_3_mem))
  fg := Submodule.fg_span (Set.toFinite _)

/-- **`−2` is not a square mod `13`**: `13 ∣ 2u² + w²` forces `13 ∣ u` and `13 ∣ w`. -/
theorem dvd13_of_two_sq_add_sq (u w : ℤ) (h : (13 : ℤ) ∣ 2 * u ^ 2 + w ^ 2) : (13 : ℤ) ∣ u ∧ (13 : ℤ) ∣ w := by
  have key : ∀ x y : ZMod 13, 2 * x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  have hz : 2 * (u : ZMod 13) ^ 2 + (w : ZMod 13) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr (by exact_mod_cast h)
    push_cast at this; exact this
  obtain ⟨hu, hw⟩ := key _ _ hz
  exact ⟨by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp hu,
    by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp hw⟩

/-- **The arithmetic of maximality at `13`.** Rationals `x₀, x₁, x₂, x₃` with integral `x₀ − 13x₂ − 26x₃`,
`x₁ + 13x₂ + 13x₃`, `26x₂`, `52x₃` and `x₀² + 2x₁² + 13x₂² + 26x₃²` are the coordinates of a point of `O13`:
`x₀ = a/2`, `x₁ = b/4`, `x₂ = a/2 + b/2 + c`, `x₃ = a/2 + b/4 + d` for integers `a, b, c, d`. -/
theorem coords13_of_integral (x0 x1 x2 x3 : ℚ) (u0 u1 X2 X3 N : ℤ)
    (hu0 : x0 - 13 * x2 - 26 * x3 = u0) (hu1 : x1 + 13 * x2 + 13 * x3 = u1)
    (hX2 : 26 * x2 = X2) (hX3 : 52 * x3 = X3)
    (hN : x0 ^ 2 + 2 * x1 ^ 2 + 13 * x2 ^ 2 + 26 * x3 ^ 2 = N) :
    ∃ a b c d : ℤ, x0 = a / 2 ∧ x1 = b / 4 ∧ x2 = a / 2 + b / 2 + c ∧ x3 = a / 2 + b / 4 + d := by
  have hE : 26 * (2 * u0 + X2 + X3) ^ 2 + 13 * (4 * u1 - 2 * X2 - X3) ^ 2 + 2 * X2 ^ 2 + X3 ^ 2 = 104 * N := by
    have : ((26 * (2 * u0 + X2 + X3) ^ 2 + 13 * (4 * u1 - 2 * X2 - X3) ^ 2 + 2 * X2 ^ 2 + X3 ^ 2 : ℤ) : ℚ) =
        ((104 * N : ℤ) : ℚ) := by
      push_cast
      rw [← hu0, ← hu1, ← hX2, ← hX3, ← hN]
      ring
    exact_mod_cast this
  obtain ⟨⟨P, hP⟩, ⟨R, hR⟩⟩ := dvd13_of_two_sq_add_sq X2 X3
    ⟨8 * N - 2 * (2 * u0 + X2 + X3) ^ 2 - (4 * u1 - 2 * X2 - X3) ^ 2, by linear_combination hE⟩
  have hP' : (X2 : ℚ) = 13 * P := by exact_mod_cast hP
  have hR' : (X3 : ℚ) = 13 * R := by exact_mod_cast hR
  refine ⟨2 * u0 + 13 * P + 13 * R, 4 * u1 - 26 * P - 13 * R, 7 * P - u0 - 2 * u1, -3 * R - u0 - u1,
    ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith

/-- **`O13` is a maximal order** of `(−2, −13)`. -/
theorem isMaximalOrder_O13 : IsMaximalOrder O13 := by
  refine ⟨isOrder_O13, fun Λ hΛ hle => le_antisymm (fun x hx => ?_) hle⟩
  have hint : ∀ y ∈ Λ, (∃ n : ℤ, 2 * y.re = n) ∧ ∃ n : ℤ, nrd y = n := fun y hy =>
    trd_nrd_int_gen y (RH.MaximalLam1.isIntegral_of_isOrder_vendored hΛ hy)
  obtain ⟨-, ⟨N, hN⟩⟩ := hint x hx
  obtain ⟨⟨t0, ht0⟩, -⟩ := hint _ (hΛ.mul_mem hx (hle g13_0_mem))
  obtain ⟨⟨t1, ht1⟩, -⟩ := hint _ (hΛ.mul_mem hx (hle g13_1_mem))
  obtain ⟨⟨t2, ht2⟩, -⟩ := hint _ (hΛ.mul_mem hx (hle g13_2_mem))
  obtain ⟨⟨t3, ht3⟩, -⟩ := hint _ (hΛ.mul_mem hx (hle g13_3_mem))
  have e0 : 2 * (x * g13_0).re = x.re - 13 * x.imJ - 26 * x.imK := by simp [g13_0]; ring
  have e1 : 2 * (x * g13_1).re = -(x.imI + 13 * x.imJ + 13 * x.imK) := by simp [g13_1]; ring
  have e2 : 2 * (x * g13_2).re = -(26 * x.imJ) := by simp [g13_2]; ring
  have e3 : 2 * (x * g13_3).re = -(52 * x.imK) := by simp [g13_3]; ring
  have en : nrd x = x.re ^ 2 + 2 * x.imI ^ 2 + 13 * x.imJ ^ 2 + 26 * x.imK ^ 2 := by simp only [nrd]; ring
  obtain ⟨a, b, c, d, h0, h1, h2, h3⟩ := coords13_of_integral x.re x.imI x.imJ x.imK t0 (-t1) (-t2) (-t3) N
    (by rw [← e0, ht0]) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by rw [← en, hN])
  exact mem_O13.mpr ⟨a, b, c, d, by ext <;> simp [g13_0, g13_1, g13_2, g13_3, h0, h1, h2, h3] <;> ring⟩

/-- The reduced norm on `O13` in coordinates. -/
def normO13 (a b c d : ℤ) : ℤ :=
  10 * a ^ 2 + 5 * b ^ 2 + 13 * (c ^ 2 + 2 * d ^ 2 + a * b + a * c + b * c + 2 * a * d + b * d)

theorem nrd_O13_coords (a b c d : ℤ) :
    nrd (a • g13_0 + b • g13_1 + c • g13_2 + d • g13_3) = (normO13 a b c d : ℚ) := by
  simp [nrd, normO13, g13_0, g13_1, g13_2, g13_3]
  ring

/-- `(−2, −13)` is definite: `nrd x = 0` only at `x = 0`. -/
theorem eq_zero_of_nrd_eq_zero_B13 (x : B13) (h : nrd x = 0) : x = 0 := by
  have e : nrd x = x.re ^ 2 + 2 * x.imI ^ 2 + 13 * x.imJ ^ 2 + 26 * x.imK ^ 2 := by simp only [nrd]; ring
  rw [e] at h
  have h0 : x.re ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h1 : x.imI ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h2 : x.imJ ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h3 : x.imK ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  ext <;> simp_all

/-- `j` as a unit of `B13`, with inverse `−j/13`. -/
def j13Unit : B13ˣ :=
  ⟨g13_2, (-(1 / 13 : ℚ)) • g13_2, by ext <;> simp [g13_2], by ext <;> simp [g13_2]⟩

/-- The witness: `j` times an integer combination of `g₀ … g₃` is the element with coordinates `13s, 13t, c, d`. -/
theorem j13_mul_witness (s t c d : ℤ) :
    g13_2 * ((13 * s + 13 * t + 2 * c) • g13_0 + (-26 * s - 13 * t - 4 * d) • g13_1 + (6 * s - c + 2 * d) • g13_2 +
      (-3 * t - c + d) • g13_3) = (13 * s) • g13_0 + (13 * t) • g13_1 + c • g13_2 + d • g13_3 := by
  ext <;> simp [g13_0, g13_1, g13_2, g13_3] <;> ring

/-- **`j` generates the prime of `O13` above `13`**: `j · O13 = {h ∈ O13 | h = 0 ∨ 13 ∣ nrd h}`. -/
theorem j13_smul_O13 (h : B13) :
    h ∈ j13Unit • O13 ↔ h ∈ O13 ∧ (h = 0 ∨ 1 ≤ padicValRat 13 (nrd h)) := by
  have hp : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  constructor
  · intro hh
    obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hh
    have hxm : j13Unit • x = g13_2 * x := rfl
    rw [hxm]
    refine ⟨isOrder_O13.mul_mem g13_2_mem hx, ?_⟩
    by_cases hx0 : x = 0
    · left; rw [hx0, mul_zero]
    · right
      obtain ⟨a, b, c, d, rfl⟩ := mem_O13.mp hx
      have hN : nrd (g13_2 * (a • g13_0 + b • g13_1 + c • g13_2 + d • g13_3)) =
          ((13 : ℕ) : ℚ) * (normO13 a b c d : ℚ) := by
        rw [nrd_mul, nrd_O13_coords]
        simp [nrd, g13_2]
      have hN0 : (normO13 a b c d : ℚ) ≠ 0 := by
        rw [← nrd_O13_coords]
        intro h0
        exact hx0 (eq_zero_of_nrd_eq_zero_B13 _ h0)
      rw [hN, padicValRat.mul (by norm_num) hN0, padicValRat.self (by norm_num), padicValRat.of_int]
      have : (0 : ℤ) ≤ padicValInt 13 (normO13 a b c d) := Int.natCast_nonneg _
      linarith
  · rintro ⟨hh, h0 | hv⟩
    · rw [h0]; exact Submodule.zero_mem _
    · obtain ⟨a, b, c, d, rfl⟩ := mem_O13.mp hh
      rw [nrd_O13_coords, padicValRat.of_int] at hv
      have hdvd : (13 : ℤ) ∣ normO13 a b c d := by
        have := (padicValInt_dvd_iff (p := 13) 1 (normO13 a b c d)).mpr (Or.inr (by exact_mod_cast hv))
        simpa using this
      have hab : (13 : ℤ) ∣ 2 * a ^ 2 + b ^ 2 := by
        have e : 2 * a ^ 2 + b ^ 2 = 8 * normO13 a b c d -
            13 * (6 * a ^ 2 + 3 * b ^ 2 + 8 * (c ^ 2 + 2 * d ^ 2 + a * b + a * c + b * c + 2 * a * d + b * d)) := by
          simp only [normO13]; ring
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hdvd 8) (dvd_mul_right _ _)
      obtain ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩ := dvd13_of_two_sq_add_sq a b hab
      refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨(13 * s + 13 * t + 2 * c) • g13_0 + (-26 * s - 13 * t - 4 * d) • g13_1 + (6 * s - c + 2 * d) • g13_2 +
          (-3 * t - c + d) • g13_3, mem_O13.mpr ⟨_, _, _, _, rfl⟩, ?_⟩
      show g13_2 * _ = _
      rw [j13_mul_witness]

/-- **`γ` exists at `q' = 13`.** In `(−2, −13)` Pizer's order `O13 = ℤ⟨(1 + j + k)/2, (i + 2j + k)/4, j, k⟩` is maximal,
and the global `γ = j` of reduced norm `13` generates its prime above `13`:
`γ·O13 = {h ∈ O13 | h = 0 ∨ 13 ∣ nrd h}`. This is the `γ` that `cd_frobenius_global_of_cerednikDrinfeld` and
`cd_global_balanced` take, at the last class-number-one prime. -/
theorem gamma_thirteen : IsMaximalOrder O13 ∧ ∃ γ : B13ˣ, nrd (γ : B13) = 13 ∧
    ∀ h : B13, h ∈ γ • O13 ↔ h ∈ O13 ∧ (h = 0 ∨ 1 ≤ padicValRat 13 (nrd h)) := by
  refine ⟨isMaximalOrder_O13, j13Unit, ?_, j13_smul_O13⟩
  show nrd g13_2 = 13
  simp [nrd, g13_2]

end Thirteen

end RH.CdBalance
