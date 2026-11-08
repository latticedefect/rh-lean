import Mathlib

open Complex
open scoped Real ComplexConjugate

namespace Generations

/-!
# The lock table of twenty-four (2026-10-29 (62))

Owner: "Go!" (the rotation–energy lock of `ℚ(ζ₂₄)`, the field of the octet: `ℚ(i, √2, √3)`, the 3D and the 5D side
together).

**Places and units.** `ℚ(ζ₂₄)` has four complex places `σ_j : ζ ↦ ζ^j`, `j = 1, 5, 7, 11`, and 24 roots of unity.
Modulo roots of unity its units are `ℤ³` with basis `1 + √2`, `√(2 + √3) = (√2 + √6)/2`, `w = 1 − ζ₂₄` (PARI: the change
of basis to its fundamental units is unimodular) [NUM-verified, PARI]. `w` is a unit because 24 is not a prime power
(`cyclotomic24_eval_one`: `Φ₂₄(1) = 1`). The units of `ℚ(√3)` and `ℚ(√6)` become squares (`sqrt_eps3_sq`,
`sqrt_eps6_sq`); the unit of `ℚ(√2)` does not.

**The fusion identity** (`fusion`, `fusion_real`): `(1 − ζ₂₄)²·(1 + √2)·(√2 + √6)/2·(√2 + √3) = −ζ₂₄`. The three real
energies (of `√2`, and the halves of those of `√3`, `√6`) multiply to the inverse square of the fused unit, which
carries the rotation `−ζ₂₄`. Real form: `(1 + √2)(√2 + √6)(√2 + √3)(4 − √2 − √6) = 4`, i.e. the triple energy is
`1/|1 − ζ₂₄|²` (`cos_pi_div_twelve`, `one_sub_exp_sq`).

**The lock.** A character of infinity type `(a_j; τ_j)` is trivial on `ζ₂₄` iff `24 ∣ a₁ + 5a₅ + 7a₇ + 11a₁₁`
(`zeta24_rotation_lock`), forcing `a₁ + a₅ + a₇ + a₁₁` even. At a unit `u` its rotation phase `∏ (σ_j u/|σ_j u|)^{a_j}`
must be cancelled by the energy `exp(2i Σ τ_j log|σ_j u|)`.
* `cm_half_lock` (any CM field): the rotation phase squared is the character at `u/ū`, a root of unity, hence `1`.
  Rotation can only ever force *half* quanta of energy.
* At the real units the phase is a sign pattern (`phase_pos`, `phase_neg`, `places_sqrt2`, `places_sqrt3`,
  `sqrt6_gt_sqrt2`): `1 + √2` is negative at `j = 5, 11` (the pattern of `χ₈`), `√(2 + √3)` at `j = 7, 11` (of `χ₂₄`).
* At `w` the phase is `exp(iπ Σ a_j (j − 12)/24) = (−1)^{m − k}` with `Σ j a_j = 24m`, `Σ a_j = 2k`
  (`one_sub_exp_polar`, `w_phase`).
* `lock24_onto`: all eight half-patterns occur. The lock group is `(ℤ/2)³`: one neutral class (no forced energy:
  pure rotation) and seven charged classes, each dragging half-quanta along its own pattern of the three energies.
  [cross-checked against PARI's `gcharinit` basis: its three Maass-type basis characters carry `(½,0,0)`, `(½,0,½)`,
  `(½,½,0)`.]
-/

/-- In any CM field, the rotation phase of a character at a unit squares to the character at `u/ū`: if that is `1`
(the torsion condition), the phase is `±1`. -/
theorem cm_half_lock {ι : Type*} (s : Finset ι) (z : ι → ℂ) (hz : ∀ v ∈ s, z v ≠ 0) (a : ι → ℤ)
    (h : ∏ v ∈ s, (z v / conj (z v)) ^ a v = 1) : (∏ v ∈ s, (z v / (‖z v‖ : ℂ)) ^ a v) ^ 2 = 1 := by
  have key : ∀ w : ℂ, w ≠ 0 → (w / (‖w‖ : ℂ)) ^ 2 = w / conj w := by
    intro w hw
    have hc : conj w ≠ 0 := (map_ne_zero _).2 hw
    have e : (‖w‖ : ℂ) ^ 2 = w * conj w := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [div_pow, e, sq, mul_div_mul_left _ _ hw]
  rw [← Finset.prod_pow, ← h]
  refine Finset.prod_congr rfl fun v hv => ?_
  rw [sq, ← mul_zpow, ← sq, key _ (hz v hv)]

/-- The phase `±1`. -/
theorem cm_half_lock_sign {ι : Type*} (s : Finset ι) (z : ι → ℂ) (hz : ∀ v ∈ s, z v ≠ 0) (a : ι → ℤ)
    (h : ∏ v ∈ s, (z v / conj (z v)) ^ a v = 1) :
    ∏ v ∈ s, (z v / (‖z v‖ : ℂ)) ^ a v = 1 ∨ ∏ v ∈ s, (z v / (‖z v‖ : ℂ)) ^ a v = -1 := by
  have := cm_half_lock s z hz a h
  rw [sq] at this
  exact mul_self_eq_one_iff.1 this

/-- The rotation lock of `ℚ(ζ₂₄)`. -/
theorem zeta24_rotation_lock (a₁ a₅ a₇ a₁₁ : ℤ)
    (h : exp (2 * π * I / 24) ^ a₁ * (exp (2 * π * I / 24) ^ 5) ^ a₅ * (exp (2 * π * I / 24) ^ 7) ^ a₇ *
      (exp (2 * π * I / 24) ^ 11) ^ a₁₁ = 1) :
    (24 : ℤ) ∣ a₁ + 5 * a₅ + 7 * a₇ + 11 * a₁₁ ∧ (2 : ℤ) ∣ a₁ + a₅ + a₇ + a₁₁ := by
  have hp : IsPrimitiveRoot (exp (2 * π * I / 24)) 24 := by
    exact_mod_cast Complex.isPrimitiveRoot_exp 24 (by norm_num)
  have hne : exp (2 * π * I / 24) ≠ 0 := Complex.exp_ne_zero _
  simp only [← zpow_natCast, ← zpow_mul] at h
  rw [← zpow_add₀ hne, ← zpow_add₀ hne, ← zpow_add₀ hne] at h
  have h24 := (hp.zpow_eq_one_iff_dvd _).1 h
  push_cast at h24
  exact ⟨by omega, by omega⟩

/-- `Φ₂₄(1) = 1`: `1 − ζ₂₄` is a unit (24 is not a prime power). -/
theorem cyclotomic24_eval_one : (Polynomial.cyclotomic 24 ℤ).eval 1 = 1 := by
  refine Polynomial.eval_one_cyclotomic_not_prime_pow fun {p} hp k hk => ?_
  have h2 : 2 ∣ p ^ k := by rw [hk]; norm_num
  have h3 : 3 ∣ p ^ k := by rw [hk]; norm_num
  have e2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.prime_two.dvd_of_dvd_pow h2)
  have e3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.prime_three.dvd_of_dvd_pow h3)
  omega

theorem sqrt6_eq : √6 = √2 * √3 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

theorem sqrt6_gt_sqrt2 : √2 < √6 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- `2 + √3 = ((√2 + √6)/2)²`: the unit of `ℚ(√3)` is a square in `ℚ(√2, √3)`. -/
theorem sqrt_eps3_sq : ((√2 + √6) / 2) ^ 2 = 2 + √3 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [sqrt6_eq]; linear_combination (1 / 4 + √3 / 2 + √3 ^ 2 / 4) * h2 + (1 / 2) * h3

/-- `5 + 2√6 = (√2 + √3)²`: the unit of `ℚ(√6)` is a square in `ℚ(√2, √3)`. -/
theorem sqrt_eps6_sq : (√2 + √3) ^ 2 = 5 + 2 * √6 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [sqrt6_eq]; linear_combination h2 + h3

/-- The fusion identity, real form: `(1 + √2)(√2 + √6)(√2 + √3)(4 − √2 − √6) = 4`. -/
theorem fusion_real : (1 + √2) * (√2 + √6) * (√2 + √3) * (4 - √2 - √6) = 4 := by
  have ha := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hb := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [sqrt6_eq]
  set a := √2; set b := √3
  linear_combination (-a ^ 2 * b ^ 2 - 2 * a ^ 2 * b - a ^ 2 - a * b ^ 3 - 3 * a * b ^ 2 + a * b + 3 * a - b ^ 3 +
    3 * b + 2) * ha + (-2 * a * b - 2 * a - 2 * b) * hb

theorem cos_pi_div_twelve : Real.cos (π / 12) = (√6 + √2) / 4 := by
  rw [show π / 12 = π / 4 - π / 6 by ring, Real.cos_sub, Real.cos_pi_div_four, Real.cos_pi_div_six,
    Real.sin_pi_div_four, Real.sin_pi_div_six, sqrt6_eq]
  ring

/-- `(1 − e^{iθ})² = −e^{iθ}·(2 − 2cos θ)`. -/
theorem one_sub_exp_sq (θ : ℝ) :
    (1 - exp (θ * I)) ^ 2 = -exp (θ * I) * (2 - 2 * (Real.cos θ : ℂ)) := by
  have hc : 2 * (Real.cos θ : ℂ) = exp (θ * I) + exp (-θ * I) := by
    rw [Complex.ofReal_cos, Complex.cos]; ring_nf
  have hm : exp (θ * I) * exp (-θ * I) = 1 := by rw [← Complex.exp_add]; simp
  rw [hc]; linear_combination (-1 : ℂ) * hm

/-- The fusion identity: `(1 − ζ₂₄)²·(1 + √2)·(√2 + √6)/2·(√2 + √3) = −ζ₂₄`, `ζ₂₄ = e^{iπ/12}` (at the place `σ₁`). -/
theorem fusion :
    (1 - exp ((π / 12 : ℝ) * I)) ^ 2 * (1 + √2) * ((√2 + √6) / 2) * (√2 + √3) = -exp ((π / 12 : ℝ) * I) := by
  have hR : ((1 + √2) * (√2 + √6) * (√2 + √3) * (4 - √2 - √6) : ℂ) = 4 := by exact_mod_cast fusion_real
  rw [one_sub_exp_sq, cos_pi_div_twelve]
  set ζ := exp (((π / 12 : ℝ) : ℂ) * I)
  push_cast
  linear_combination (-ζ / 4) * hR

/-- The phase of a real unit at a place where it is positive. -/
theorem phase_pos {x : ℝ} (hx : 0 < x) (a : ℤ) : ((x / |x| : ℝ) : ℂ) ^ a = 1 := by
  rw [abs_of_pos hx, div_self hx.ne']; simp

/-- The phase of a real unit at a place where it is negative: the sign becomes a rotation. -/
theorem phase_neg {x : ℝ} (hx : x < 0) (a : ℤ) : ((x / |x| : ℝ) : ℂ) ^ a = (-1) ^ a := by
  rw [abs_of_neg hx, div_neg, div_self hx.ne]; simp

/-- `σ_j(√2) = ζ^{3j} + ζ^{−3j} = 2cos(πj/4)` at `j = 1, 5, 7, 11`. -/
theorem places_sqrt2 :
    2 * Real.cos (π * 1 / 4) = √2 ∧ 2 * Real.cos (π * 5 / 4) = -√2 ∧ 2 * Real.cos (π * 7 / 4) = √2 ∧
      2 * Real.cos (π * 11 / 4) = -√2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show π * 1 / 4 = π / 4 by ring, Real.cos_pi_div_four]; ring
  · rw [show π * 5 / 4 = π / 4 + π by ring, Real.cos_add_pi, Real.cos_pi_div_four]; ring
  · rw [show π * 7 / 4 = -(π / 4) + 2 * π by ring, Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_four]; ring
  · rw [show π * 11 / 4 = (π - π / 4) + 2 * π by ring, Real.cos_add_two_pi, Real.cos_pi_sub,
      Real.cos_pi_div_four]; ring

/-- `σ_j(√3) = ζ^{2j} + ζ^{−2j} = 2cos(πj/6)` at `j = 1, 5, 7, 11`. -/
theorem places_sqrt3 :
    2 * Real.cos (π * 1 / 6) = √3 ∧ 2 * Real.cos (π * 5 / 6) = -√3 ∧ 2 * Real.cos (π * 7 / 6) = -√3 ∧
      2 * Real.cos (π * 11 / 6) = √3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show π * 1 / 6 = π / 6 by ring, Real.cos_pi_div_six]; ring
  · rw [show π * 5 / 6 = π - π / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]; ring
  · rw [show π * 7 / 6 = π / 6 + π by ring, Real.cos_add_pi, Real.cos_pi_div_six]; ring
  · rw [show π * 11 / 6 = -(π / 6) + 2 * π by ring, Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_six]; ring

/-- The real energy units at the four places, with their signs: `1 + √2` is negative exactly at `j = 5, 11`;
`(√2 + √6)/2 = √(2 + √3)` exactly at `j = 7, 11` (with `σ_j√6 = σ_j√2·σ_j√3`). -/
theorem real_units_signs :
    0 < 1 + √2 ∧ 1 - √2 < 0 ∧
    0 < (√2 + √2 * √3) / 2 ∧ 0 < (-√2 + -√2 * -√3) / 2 ∧ (√2 + √2 * -√3) / 2 < 0 ∧
      (-√2 + -√2 * √3) / 2 < 0 := by
  have h1 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h6 := sqrt6_gt_sqrt2
  rw [sqrt6_eq] at h6
  have hp2 : 0 < √2 := by linarith
  have hp3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨by linarith, by linarith, by positivity, by nlinarith, by nlinarith, by nlinarith⟩

/-- `1 − e^{iθ} = 2 sin(θ/2)·e^{i(θ − π)/2}`: at `θ = 2πj/24` the phase of `σ_j(1 − ζ₂₄)` is `e^{iπ(j − 12)/24}`. -/
theorem one_sub_exp_polar (θ : ℝ) :
    1 - exp (θ * I) = ((2 * Real.sin (θ / 2) : ℝ) : ℂ) * exp ((((θ - π) / 2 : ℝ) : ℂ) * I) := by
  set E1 := exp (-(((θ / 2 : ℝ) : ℂ) * I))
  set E2 := exp (((θ / 2 : ℝ) : ℂ) * I)
  have hs : ((2 * Real.sin (θ / 2) : ℝ) : ℂ) = (E1 - E2) * I := by
    rw [Complex.ofReal_mul, Complex.ofReal_sin, Complex.sin]; simp only [E1, E2]; push_cast; ring_nf
  have he : exp ((((θ - π) / 2 : ℝ) : ℂ) * I) = E2 * (-I) := by
    rw [show (((θ - π) / 2 : ℝ) : ℂ) * I = ((θ / 2 : ℝ) : ℂ) * I - (π / 2 : ℂ) * I by push_cast; ring,
      Complex.exp_sub, Complex.exp_pi_div_two_mul_I, Complex.div_I]
    ring
  have hm : E1 * E2 = 1 := by simp only [E1, E2]; rw [← Complex.exp_add]; simp
  have hh : E2 * E2 = exp (θ * I) := by
    simp only [E2]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hs, he]
  linear_combination (1 - exp (θ * I)) * Complex.I_sq + I ^ 2 * hm - I ^ 2 * hh

/-- The phase of a character at the fused unit `w = 1 − ζ₂₄`: with `Σ j a_j = 24m` and `Σ a_j = 2k` it is
`(−1)^{m − k}`; a half-quantum, never finer. -/
theorem w_phase (a₁ a₅ a₇ a₁₁ m k : ℤ) (hm : a₁ + 5 * a₅ + 7 * a₇ + 11 * a₁₁ = 24 * m)
    (hk : a₁ + a₅ + a₇ + a₁₁ = 2 * k) :
    exp (π * I * ((a₁ * (1 - 12) + a₅ * (5 - 12) + a₇ * (7 - 12) + a₁₁ * (11 - 12) : ℤ) / 24)) = (-1) ^ (m - k) := by
  have e : ((a₁ * (1 - 12) + a₅ * (5 - 12) + a₇ * (7 - 12) + a₁₁ * (11 - 12) : ℤ) : ℂ) / 24 = ((m - k : ℤ) : ℂ) := by
    have : a₁ * (1 - 12) + a₅ * (5 - 12) + a₇ * (7 - 12) + a₁₁ * (11 - 12) = 24 * (m - k) := by linarith
    rw [this]; push_cast; ring
  rw [e, show (π : ℂ) * I * ((m - k : ℤ) : ℂ) = ((m - k : ℤ) : ℂ) * (π * I) by ring, Complex.exp_int_mul,
    Complex.exp_pi_mul_I]

/-- The lock class of a rotation: its half-patterns along `1 + √2` (`a₅ + a₁₁`), `√(2 + √3)` (`a₇ + a₁₁`) and
`1 − ζ₂₄` (`m − k`), each mod 2. -/
def lockClass (a : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  ((a.2.1 + a.2.2.2) % 2, (a.2.2.1 + a.2.2.2) % 2,
    ((a.1 + 5 * a.2.1 + 7 * a.2.2.1 + 11 * a.2.2.2) / 24 - (a.1 + a.2.1 + a.2.2.1 + a.2.2.2) / 2) % 2)

/-- All eight half-patterns occur, each on an admissible rotation `(a₁, a₅, a₇, a₁₁)`: the lock group is `(ℤ/2)³`. -/
theorem lock24_onto :
    let reps : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 0), (-2, 0, 0, -2), (-3, 0, -3, 0), (-3, 2, -1, 0), (-5, 1, 0, 0),
      (-3, 1, 0, 2), (-1, 0, 2, 1), (-2, -1, 1, 0)]
    (∀ a ∈ reps, (a.1 + 5 * a.2.1 + 7 * a.2.2.1 + 11 * a.2.2.2) % 24 = 0) ∧
    (reps.map lockClass) = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)] := by
  decide

end Generations
