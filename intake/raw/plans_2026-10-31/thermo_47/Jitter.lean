import Mathlib

/-!
# thermo_47 / Jitter: the integer and algebraic core of the 2026-10-30 `jitterbug` receipt's family

Family: `Q_t = x² + t·xy + y²`, `t = 2 cos θ`, discriminant `D = t² − 4` (receipt `compute/receipts/2026-10-30_jitterbug`).
Arithmetic (CM) points on the arc are the rational `t`; class number one occurs only at `t ∈ {0, 1}`
(`D = −4, −3`). Class number is modelled by the Gauss count of primitive reduced forms (the classical
bijection reduced forms ↔ classes is NOT formalised here; `redForms` is the definition used).
-/

set_option maxRecDepth 100000

namespace Thermo47

open Real

/-! ### Reduced primitive forms of discriminant `D < 0` -/

/-- Gauss-reduced: `|b| ≤ a ≤ c`, and `b ≥ 0` on the boundary. -/
def Reduced (a b c : ℤ) : Prop := 0 < a ∧ -a ≤ b ∧ b ≤ a ∧ a ≤ c ∧ ((b = a ∨ b = -a ∨ a = c) → 0 ≤ b)

instance (a b c : ℤ) : Decidable (Reduced a b c) := by unfold Reduced; infer_instance

/-- The search box `0 ≤ a ≤ N`, `-N ≤ b ≤ N`, `0 ≤ c ≤ N` (built from `range` so that it computes). -/
def box (N : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (2 * N + 1)) ×ˢ (Finset.range (N + 1))).image
    (fun x => ((x.1 : ℤ), (x.2.1 : ℤ) - N, (x.2.2 : ℤ)))

theorem mem_box (N : ℕ) (a b c : ℤ) :
    (a, b, c) ∈ box N ↔ 0 ≤ a ∧ a ≤ N ∧ -(N : ℤ) ≤ b ∧ b ≤ N ∧ 0 ≤ c ∧ c ≤ N := by
  unfold box
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨x, y, z, ⟨hx, hy, hz⟩, rfl, rfl, rfl⟩
    omega
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨a.toNat, (b + N).toNat, c.toNat, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩

/-- The primitive reduced forms of discriminant `D`, searched in the box of size `|D|` (contains all of them for `D < 0`). -/
def redForms (D : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (box D.natAbs).filter
    (fun x => x.2.1 ^ 2 - 4 * x.1 * x.2.2 = D ∧ Int.gcd x.1 (Int.gcd x.2.1 x.2.2) = 1 ∧ Reduced x.1 x.2.1 x.2.2)

/-- `D = −4` (square lattice, `x² + y²`): exactly one reduced class. -/
theorem redForms_neg4 : (redForms (-4)).card = 1 := by decide +kernel
/-- `D = −3` (hexagonal lattice, `x² + xy + y²`): exactly one reduced class. -/
theorem redForms_neg3 : (redForms (-3)).card = 1 := by decide +kernel
theorem redForms_neg4_eq : redForms (-4) = {(1, 0, 1)} := by decide +kernel
theorem redForms_neg3_eq : redForms (-3) = {(1, 1, 1)} := by decide +kernel

/-- For `t = b/a` in lowest terms with `0 ≤ b ≤ a`, the form `a x² + b xy + a y²` is primitive and reduced of
discriminant `b² − 4a² = a²(t² − 4)`; when `a ≥ 2` it is a second reduced class beside the principal form. -/
theorem redForms_two_of_ge_two (a b : ℤ) (ha : 2 ≤ a) (hb0 : 0 ≤ b) (hba : b ≤ a) (hg : Int.gcd a b = 1) :
    2 ≤ (redForms (b ^ 2 - 4 * a ^ 2)).card := by
  set D := b ^ 2 - 4 * a ^ 2 with hD
  have hDneg : (D.natAbs : ℤ) = 4 * a ^ 2 - b ^ 2 := by
    rw [Int.ofNat_natAbs_of_nonpos (by nlinarith)]; ring
  -- the principal form (1, e, c0)
  set m := b / 2 with hm
  set e := b % 2 with he
  have hbme : b = 2 * m + e := by omega
  have he01 : 0 ≤ e ∧ e ≤ 1 := by omega
  set c0 := a ^ 2 - m ^ 2 - m * e with hc0
  have hc0pos : 1 ≤ c0 := by nlinarith [sq_nonneg e, sq_nonneg (2 * m + e)]
  have hdisc0 : e ^ 2 - 4 * 1 * c0 = D := by rw [hD, hbme, hc0]; ring
  have hmem1 : ((1 : ℤ), e, c0) ∈ redForms D := by
    unfold redForms
    rw [Finset.mem_filter, mem_box]
    refine ⟨⟨by norm_num, by rw [hDneg]; nlinarith, ?_, ?_, by omega, ?_⟩, hdisc0, ?_, ?_⟩
    · rw [hDneg]; nlinarith
    · rw [hDneg]; nlinarith
    · rw [hDneg, hc0]; nlinarith [sq_nonneg m, sq_nonneg e]
    · simp
    · exact ⟨by norm_num, show -(1:ℤ) ≤ e by omega, show e ≤ 1 by omega, hc0pos, fun _ => he01.1⟩
  have hmem2 : (a, b, a) ∈ redForms D := by
    unfold redForms
    rw [Finset.mem_filter, mem_box]
    refine ⟨⟨by linarith, ?_, ?_, ?_, by linarith, ?_⟩, ?_, ?_, ?_⟩
    · rw [hDneg]; nlinarith
    · rw [hDneg]; nlinarith
    · rw [hDneg]; nlinarith
    · rw [hDneg]; nlinarith
    · rw [hD]; ring
    · rw [Int.gcd_comm b a] at *; simpa [Int.gcd_self] using hg
    · refine ⟨by linarith, by linarith, hba, le_refl _, fun _ => hb0⟩
  have hne : ((1 : ℤ), e, c0) ≠ (a, b, a) := by
    intro h; have := congrArg Prod.fst h; simp at this; omega
  have : ({((1 : ℤ), e, c0), (a, b, a)} : Finset (ℤ × ℤ × ℤ)) ⊆ redForms D := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have h2 := Finset.card_le_card this
  rwa [Finset.card_pair hne] at h2

/-- Contrast: `t = 1/2` gives `D = −15` with at least two reduced classes (`h(−15) = 2`). -/
theorem redForms_neg15 : 2 ≤ (redForms (-15)).card := by
  have := redForms_two_of_ge_two 2 1 (by norm_num) (by norm_num) (by norm_num) (by decide)
  simpa using this

/-- **Class number one on the rational points of the arc.** For `t = b/a ∈ [0,1]` in lowest terms, the Gauss count of
reduced forms of `a² (t² − 4)` is `1` exactly when `a = 1`, i.e. `t ∈ {0, 1}` (`D = −4, −3`). -/
theorem classNumberOne_iff (a b : ℤ) (ha : 1 ≤ a) (hb0 : 0 ≤ b) (hba : b ≤ a) (hg : Int.gcd a b = 1) :
    (redForms (b ^ 2 - 4 * a ^ 2)).card = 1 ↔ a = 1 := by
  constructor
  · intro h
    by_contra hne
    have := redForms_two_of_ge_two a b (by omega) hb0 hba hg
    omega
  · rintro rfl
    have : b = 0 ∨ b = 1 := by omega
    rcases this with rfl | rfl
    · simpa using redForms_neg4
    · simpa using redForms_neg3

/-- Integral points of the family inside `[0,1]`: exactly `t = 0, 1`; discriminants `-4, -3`. -/
theorem integral_points (t : ℤ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t = 0 ∧ t ^ 2 - 4 = -4) ∨ (t = 1 ∧ t ^ 2 - 4 = -3) := by
  have : t = 0 ∨ t = 1 := by omega
  rcases this with rfl | rfl <;> simp

/-- On the open interval `(-2, 2)` the integral points are `t = -1, 0, 1`: the orbifold points `ρ², i, ρ` of the
modular curve (stabilisers of order 3, 4, 3 in `PSL₂(ℤ)` for `ρ`, `i`, ...). Here only the integer fact. -/
theorem integral_points_open (t : ℤ) (h : |t| < 2) : t = -1 ∨ t = 0 ∨ t = 1 := by
  rw [abs_lt] at h; omega

/-! ### The golden angle on the arc -/

/-- `2 cos(π/5) = φ`, `2 cos(2π/5) = φ − 1 = φ⁻¹`. -/
theorem two_cos_pi_div_five : 2 * Real.cos (π / 5) = goldenRatio := by
  rw [Real.cos_pi_div_five]; unfold goldenRatio; ring

theorem two_cos_two_pi_div_five : 2 * Real.cos (2 * π / 5) = goldenRatio - 1 := by
  have : 2 * π / 5 = 2 * (π / 5) := by ring
  rw [this, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold goldenRatio
  nlinarith [h5]

theorem goldenAngle_t_mem : 0 < goldenRatio - 1 ∧ goldenRatio - 1 < 1 := by
  constructor
  · linarith [one_lt_goldenRatio]
  · linarith [goldenRatio_lt_two]

theorem goldenAngle_t_inv : goldenRatio - 1 = goldenRatio⁻¹ := by
  rw [inv_goldenRatio]; have := goldenRatio_add_goldenConj; linarith

/-- The golden angle is not an arithmetic point: `t = φ − 1` is irrational, so `Q_t` is not proportional to any
integral binary form (equivalently `e^{iθ}` is not quadratic imaginary). -/
theorem goldenAngle_irrational : Irrational (goldenRatio - 1) := by
  have := goldenRatio_irrational
  simpa using this.sub_natCast 1

/-- `Q_t ∝ integral form` iff `t` is rational. -/
theorem commensurable_iff_rational (t : ℝ) :
    (∃ c : ℝ, c ≠ 0 ∧ ∃ a b : ℤ, c = a ∧ c * t = b) ↔ ∃ q : ℚ, (q : ℝ) = t := by
  constructor
  · rintro ⟨c, hc, a, b, rfl, h⟩
    refine ⟨(b : ℚ) / a, ?_⟩
    push_cast
    field_simp
    linarith
  · rintro ⟨q, rfl⟩
    refine ⟨(q.den : ℝ), by positivity, q.den, q.num, by simp, ?_⟩
    have := Rat.num_div_den q
    have hd : (q.den : ℝ) ≠ 0 := by positivity
    have h2 : (q : ℝ) = q.num / q.den := by exact_mod_cast this.symm
    rw [h2]; field_simp

/-- The golden `t` is the other side of the same orbit story: `t = φ − 1` satisfies `t² + t − 1 = 0`. -/
theorem golden_t_quadratic : (goldenRatio - 1) ^ 2 + (goldenRatio - 1) - 1 = 0 := by
  nlinarith [goldenRatio_sq]

/-! ### Continuing the family beyond the cusp: `t > 2` is the real-quadratic (hyperbolic) branch

`D = t² − 4` is the Ihara discriminant `λ² − 4q` at `q = 1`. For the Chebyshev orbit `t = L_{2^{k+1}}` (see `Core.lean`)
one has `D = 5 F²`, `F = 1, 3, 21, 987`: the forms `x² + t xy + y²` have discriminant in `5 · □`, i.e. they live in `ℚ(√5)`.
-/

theorem orbit_forms_in_Q_sqrt5 :
    (3 : ℤ) ^ 2 - 4 = 5 * 1 ^ 2 ∧ (7 : ℤ) ^ 2 - 4 = 5 * 3 ^ 2 ∧ (47 : ℤ) ^ 2 - 4 = 5 * 21 ^ 2 ∧
      (2207 : ℤ) ^ 2 - 4 = 5 * 987 ^ 2 := by norm_num


/-! ### The second half of the jitterbug: `t ∈ (1, 2)` is the line `Re τ = 1/2`

For `1 < t < 2` the shortest vector of `x² + t xy + y²` is `(1, −1)` of value `2 − t < 1`. Substituting `x = u`, `y = v − u`:
`Q_t(u, v − u) = (2 − t)(u² − uv + c v²)` with `c = 1/(2−t) ∈ (1, ∞)`. So the stretch icosahedron → octahedron
(`t : 1 → 2`, `D : −3 → 0`) is the family `x² − xy + c y²`, `c : 1 → ∞`, whose integer points `D = 1 − 4c` are `−3, −7, −11, −15, …`
(class number one at `c = 1, 2, 3, 5, 11, 17, 41`: the Heegner numbers; that list is the Baker–Heegner–Stark theorem and is NOT
formalised). -/
theorem second_half (t u v : ℝ) (ht : t < 2) :
    u ^ 2 + t * u * (v - u) + (v - u) ^ 2 = (2 - t) * (u ^ 2 - u * v + (1 / (2 - t)) * v ^ 2) := by
  have : (2 - t) ≠ 0 := by linarith
  field_simp
  ring

/-- `x² − xy + c y²` has discriminant `1 − 4c`. -/
theorem heegner_disc (c : ℤ) : (-1 : ℤ) ^ 2 - 4 * 1 * c = 1 - 4 * c := by ring

end Thermo47
