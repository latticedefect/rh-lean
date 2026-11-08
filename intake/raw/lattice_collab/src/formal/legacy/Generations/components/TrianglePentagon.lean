import Mathlib

/-!
# The triangle and the pentagon (2026-10-28 (30))

Where 3 and 5 enter the problem, exactly.

* **The ladder** `spherical_triangle_iff`, `flat_triangle_iff`: the triangle with corners `π/2, π/3, π/n` closes into a
  sphere exactly for `n ≤ 5` and is flat exactly at `n = 6`. `icosahedral_excess`: at `n = 5` the excess is `1/30`.
  The map (the modular surface) is the `n = ∞` triangle.
* **Real characters** `dirichlet_all_real_iff_dvd_24`: every Dirichlet character mod `n` is real (`χ(u)² = 1` on units)
  exactly when `n ∣ 24`. `unitsSquareOne_iff_dvd_24` is the arithmetic core (every unit squares to `1` mod `n` ⇔ `n ∣ 24`).
  `pentagon_first_nonreal`: `5` is the first modulus with a non-real character; `triangle_all_real` for `3`.
* **The pentagon in Davenport–Heilbronn.** `pentSide = 2 sin(π/5)`, `pentDiag = 2 sin(2π/5)` (unit circumradius).
  `dhKappa_eq_side`: `κ = φ(side − 1)`; `dhKappa_eq_diag`: `κ = 1/(φ + diagonal)`; `dhKappa_eq_tan_half`:
  `κ = tan(½ arctan(1/φ))`. `quarticGauss5_eq`: the Gauss sum of the quartic character mod 5 (`χ(2) = i`) is
  `−side + i·diagonal`; `rootNumber5_normSq` (`|ε| = 1`), `rootNumber5_arg` (`arg ε = arctan(1/φ)`), and
  **`dhKappa_eq_tan_half_arg`**: `κ = tan(arg ε / 2)`. `cos_arctan_inv_gold`: `cos(arctan(1/φ)) = 1/side =
  φ/√(1+φ²) = cos(π/3)/(sin(π/2) sin(π/5))`, the 2–5 edge of the `(2,3,5)` triangle.
* **Triangle × pentagon = −15.** `principalForm15_ne_two`: `x² + xy + 4y²` never takes the value `2` (while
  `2x² + xy + 2y²` does, `otherForm15_one_zero`, and the principal form takes `4` at two points, `principalForm15_four`).
  `euler_factor_gap`: `(1 − aX)(1 − bX) − (1 − X)(1 − abX) = (1 − a)(1 − b)X`; `euler_factors_eq_iff`: for signs
  `a, b = ±1` the two local factors agree unless `a = b = −1`. `twisted_mod15`: `p ≡ 2 (mod 3)` and `p ≡ ±2 (mod 5)`
  ⇔ `p ≡ 2, 8 (mod 15)`.
* **The golden loop.** `slide_mul_dual`: `T·Tᵀ = [[2,1],[1,1]]` (trace 3); `hyperbolic_trace_ge_three`;
  `golden_fixed` (fixed point `φ`), `golden_eigen` (eigenvalue `φ²`); `light_slide` (`T²·Tᵀ = [[3,2],[1,1]]`, trace 4)
  and `light_eigen` (eigenvalue `2 + √3`).
* **Vertex labels** (entry (31)): `pentagon_labels` (`2cos 72° = 1/φ`, `2cos 144° = −φ`), `triangle_label`
  (`2cos 120° = −1`); `principalForm23_ne_two_three`, `otherForm23_two_three`; `euler_1848`.
* **Vertices and rotations** (entry (32)): `triangle_dft`; **`pentagon_golden_dft`** (a vertex is a golden mixture of
  rotations, and back), `pentagon_golden_dft_complex`; `rotation_weights_balanced` (non-trivial rotations carry no
  pole); `pentagon_vertex_zero_iff` (a vertex vanishes exactly when the rotations line up with its labels).
* **Built from 2i, 3i, 5i** (entry (33)): `prime_triangle_flat` (flat prime triangles are `(2, q, q+2)`, twin primes),
  `two_three_five_flat`; `triangle_gap_offset`, `triangle_gap_norm` (primes on the corners: the offset is the
  triangle-lattice norm of the gaps); `inscribed_area_factor` (primes in the exponent: area = product of three sines).
-/

open Real

namespace Generations

/-! ### The (2,3,n) ladder -/

/-- The triangle with corners `π/2, π/3, π/n` has angle sum above `π` (a sphere) exactly for `n ≤ 5`. -/
theorem spherical_triangle_iff {n : ℕ} (hn : 1 ≤ n) :
    1 < (1 : ℚ) / 2 + 1 / 3 + 1 / n ↔ n ≤ 5 := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  constructor
  · intro h
    by_contra h5
    have h6' : 6 ≤ n := by omega
    have h6 : (6 : ℚ) ≤ n := by exact_mod_cast h6'
    have : (1 : ℚ) / n ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) h6
    linarith
  · intro h5
    have h6 : (n : ℚ) ≤ 5 := by exact_mod_cast h5
    have : (1 : ℚ) / 5 ≤ 1 / n := one_div_le_one_div_of_le hn' h6
    linarith

/-- The triangle `π/2, π/3, π/n` is flat (angle sum exactly `π`) exactly at `n = 6`, the triangle lattice. -/
theorem flat_triangle_iff {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℚ) / 2 + 1 / 3 + 1 / n = 1 ↔ n = 6 := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro h
    have h1 : (1 : ℚ) / n = 1 / 6 := by linarith
    rw [div_eq_div_iff hn' (by norm_num)] at h1
    have h2 : (n : ℚ) = 6 := by linarith
    exact_mod_cast h2
  · rintro rfl; norm_num

/-- The `(2,3,5)` excess is `1/30`; the modular triangle `(2,3,∞)` has defect `1/6`. -/
theorem icosahedral_excess : (1 : ℚ) / 2 + 1 / 3 + 1 / 5 - 1 = 1 / 30 ∧ 1 - (1 : ℚ) / 2 - 1 / 3 = 1 / 6 := by
  norm_num

/-! ### Real characters: the moduli dividing 24 -/

/-- Every unit mod `n` squares to `1`. -/
def UnitsSquareOne (n : ℕ) : Prop := ∀ a : ℕ, Nat.Coprime a n → a ^ 2 % n = 1 % n

lemma unitsSquareOne_of_check {n : ℕ} (hn : 0 < n)
    (h : ∀ b < n, Nat.Coprime b n → b ^ 2 % n = 1 % n) : UnitsSquareOne n := by
  intro a ha
  have hc : Nat.Coprime (a % n) n := by
    show Nat.gcd (a % n) n = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]; exact ha
  rw [Nat.pow_mod]; exact h _ (Nat.mod_lt _ hn) hc

/-- **Every unit mod `n` squares to `1` exactly when `n ∣ 24`.** The unit `m + 2` (with `n = 2^k m`, `m` odd) forces
`m ∣ 3`; then `5` is a unit and `5² ≡ 1` forces `n ∣ 24`. -/
theorem unitsSquareOne_iff_dvd_24 {n : ℕ} (hn : 0 < n) : UnitsSquareOne n ↔ n ∣ 24 := by
  constructor
  · intro h
    obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    have hcop : Nat.Coprime (m + 2) (2 ^ k * m) := by
      apply Nat.Coprime.mul_right
      · exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr (hm.add_even even_two))
      · rw [add_comm, Nat.coprime_add_self_left, Nat.coprime_two_left]; exact hm
    have hd : 2 ^ k * m ∣ (m + 2) ^ 2 - 1 :=
      (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp (h _ hcop).symm
    have hm3 : m ∣ 3 := by
      have hdm : m ∣ (m + 2) ^ 2 - 1 := (dvd_mul_left m _).trans hd
      have heq : (m + 2) ^ 2 - 1 = m * (m + 4) + 3 := by
        rw [show (m + 2) ^ 2 = m * (m + 4) + 3 + 1 by ring, Nat.add_sub_cancel]
      rw [heq] at hdm
      exact (Nat.dvd_add_right (dvd_mul_right m _)).mp hdm
    have h5 : ¬ 5 ∣ 2 ^ k * m := by
      intro h5
      rcases (Nat.Prime.dvd_mul Nat.prime_five).mp h5 with h5 | h5
      · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h5; omega
      · have h1 := Nat.le_of_dvd (by norm_num) hm3
        have h2 := Nat.le_of_dvd hm.pos h5
        omega
    have hc5 : Nat.Coprime 5 (2 ^ k * m) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5
    have := (Nat.modEq_iff_dvd' (by norm_num)).mp (h 5 hc5).symm
    simpa using this
  · intro hd
    have hle : n ≤ 24 := Nat.le_of_dvd (by norm_num) hd
    apply unitsSquareOne_of_check hn
    interval_cases n <;> first | decide | (exfalso; revert hd; decide)

/-- Units of `ZMod n` all square to `1` iff `UnitsSquareOne n`. -/
theorem units_sq_eq_one_iff (n : ℕ) [NeZero n] :
    (∀ u : (ZMod n)ˣ, u ^ 2 = 1) ↔ UnitsSquareOne n := by
  constructor
  · intro h a ha
    have hu := congrArg (fun u : (ZMod n)ˣ => (u : ZMod n)) (h (ZMod.unitOfCoprime a ha))
    have h1 : (a : ZMod n) ^ 2 = 1 := by simpa [ZMod.coe_unitOfCoprime] using hu
    have h2 : ((a ^ 2 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by push_cast; exact h1
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
  · intro h u
    have ha := h _ (ZMod.val_coe_unit_coprime u)
    have h1 : (((u : ZMod n).val ^ 2 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr ha
    push_cast at h1
    rw [ZMod.natCast_zmod_val] at h1
    apply Units.ext
    simpa using h1

/-- Every Dirichlet character mod `n` is real on units iff every unit squares to `1`. -/
theorem dirichlet_real_iff (n : ℕ) [NeZero n] :
    (∀ χ : DirichletCharacter ℂ n, ∀ u : (ZMod n)ˣ, χ u ^ 2 = 1) ↔ ∀ u : (ZMod n)ˣ, u ^ 2 = 1 := by
  constructor
  · intro h u
    by_contra hu
    have hne : ((u ^ 2 : (ZMod n)ˣ) : ZMod n) ≠ 1 := by
      intro h1; exact hu (Units.ext (by simpa using h1))
    obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ZMod n) ℂ hne
    apply hχ
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact h χ u
  · intro h χ u
    rw [← map_pow, ← Units.val_pow_eq_pow_val, h u, Units.val_one, map_one]

/-- **Every Dirichlet character mod `n` is real exactly when `n ∣ 24`** (`n = 1, 2, 3, 4, 6, 8, 12, 24`). -/
theorem dirichlet_all_real_iff_dvd_24 (n : ℕ) [NeZero n] :
    (∀ χ : DirichletCharacter ℂ n, ∀ u : (ZMod n)ˣ, χ u ^ 2 = 1) ↔ n ∣ 24 := by
  rw [dirichlet_real_iff, units_sq_eq_one_iff,
    unitsSquareOne_iff_dvd_24 (Nat.pos_of_ne_zero (NeZero.ne n))]

/-- The triangle's characters are all real. -/
theorem triangle_all_real : ∀ χ : DirichletCharacter ℂ 3, ∀ u : (ZMod 3)ˣ, χ u ^ 2 = 1 :=
  (dirichlet_all_real_iff_dvd_24 3).mpr (by norm_num)

/-- **The pentagon is the first modulus with a non-real character**; below it every unit squares to `1`. -/
theorem pentagon_first_nonreal :
    (∃ χ : DirichletCharacter ℂ 5, ∃ u : (ZMod 5)ˣ, χ u ^ 2 ≠ 1) ∧
      ∀ n : ℕ, 0 < n → n < 5 → UnitsSquareOne n := by
  refine ⟨?_, fun n hn h5 => (unitsSquareOne_iff_dvd_24 hn).mpr ?_⟩
  · by_contra hc
    push_neg at hc
    have := (dirichlet_all_real_iff_dvd_24 5).mp hc
    norm_num at this
  · interval_cases n <;> norm_num

/-! ### The pentagon inside Davenport–Heilbronn -/

/-- Side of the regular pentagon with circumradius 1. -/
noncomputable def pentSide : ℝ := 2 * sin (π / 5)

/-- Diagonal of the regular pentagon with circumradius 1. -/
noncomputable def pentDiag : ℝ := 2 * sin (2 * π / 5)

lemma sqrt5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma sqrt5_gt_one : 1 < √5 := by
  rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma sin_pi_div_five_pos : 0 < sin (π / 5) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])

lemma pentSide_pos : 0 < pentSide := by unfold pentSide; linarith [sin_pi_div_five_pos]

lemma pentSide_sq : pentSide ^ 2 = (5 - √5) / 2 := by
  unfold pentSide
  have h := sin_sq_add_cos_sq (π / 5)
  rw [cos_pi_div_five] at h
  linear_combination 4 * h - 1 / 4 * sqrt5_sq

/-- The pentagon's diagonal is `φ` times its side. -/
lemma pentDiag_eq : pentDiag = goldenRatio * pentSide := by
  unfold pentDiag pentSide
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, sin_two_mul, cos_pi_div_five]
  unfold goldenRatio
  ring

lemma pentDiag_pos : 0 < pentDiag := by
  rw [pentDiag_eq]; exact mul_pos goldenRatio_pos pentSide_pos

lemma pentDiag_sq : pentDiag ^ 2 = (5 + √5) / 2 := by
  rw [pentDiag_eq, mul_pow, pentSide_sq, goldenRatio_sq]
  unfold goldenRatio
  linear_combination (-1 / 4) * sqrt5_sq

lemma pentSide_sq_add_pentDiag_sq : pentSide ^ 2 + pentDiag ^ 2 = 5 := by
  rw [pentSide_sq, pentDiag_sq]; ring

/-- Davenport–Heilbronn's mixing constant `κ = (√(10 − 2√5) − 2)/(√5 − 1)`. -/
noncomputable def dhKappa : ℝ := (√(10 - 2 * √5) - 2) / (√5 - 1)

lemma sqrt_ten_sub : √(10 - 2 * √5) = 2 * pentSide := by
  rw [show 10 - 2 * √5 = (2 * pentSide) ^ 2 by rw [mul_pow, pentSide_sq]; ring]
  exact Real.sqrt_sq (by linarith [pentSide_pos])

/-- **`κ = φ·(side − 1)`**: the Davenport–Heilbronn constant is the golden ratio times the amount by which the unit
pentagon's side exceeds the radius. -/
theorem dhKappa_eq_side : dhKappa = goldenRatio * (pentSide - 1) := by
  unfold dhKappa
  rw [sqrt_ten_sub]
  have h1 : √5 - 1 ≠ 0 := by linarith [sqrt5_gt_one]
  unfold goldenRatio
  field_simp
  linear_combination (-(pentSide - 1)) * sqrt5_sq

/-- **`κ = 1/(φ + diagonal)`.** -/
theorem dhKappa_eq_diag : dhKappa = 1 / (goldenRatio + pentDiag) := by
  rw [dhKappa_eq_side, pentDiag_eq]
  have hφ := goldenRatio_pos
  have hs := pentSide_pos
  rw [eq_div_iff (by positivity)]
  have : goldenRatio * (pentSide - 1) * (goldenRatio + goldenRatio * pentSide) =
      goldenRatio ^ 2 * (pentSide ^ 2 - 1) := by ring
  rw [this, goldenRatio_sq, pentSide_sq]
  unfold goldenRatio
  linear_combination (-1 / 4) * sqrt5_sq

lemma tan_half_eq {x : ℝ} (hc : cos (x / 2) ≠ 0) : tan (x / 2) = sin x / (1 + cos x) := by
  have h1 : sin x = 2 * sin (x / 2) * cos (x / 2) := by rw [← sin_two_mul]; ring_nf
  have h2 : cos x = 2 * cos (x / 2) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
  rw [tan_eq_sin_div_cos, h1, h2, show 1 + (2 * cos (x / 2) ^ 2 - 1) = 2 * cos (x / 2) ^ 2 by ring]
  field_simp

lemma sqrt_one_add_inv_gold_sq : √(1 + (1 / goldenRatio) ^ 2) = pentDiag / goldenRatio := by
  have hφ := goldenRatio_pos
  have hne : goldenRatio + 1 ≠ 0 := by positivity
  have key : 1 + (1 / goldenRatio) ^ 2 = (pentDiag / goldenRatio) ^ 2 := by
    rw [div_pow (1 : ℝ) goldenRatio 2, div_pow pentDiag goldenRatio 2, one_pow, pentDiag_sq,
      goldenRatio_sq, eq_div_iff hne, add_mul, one_div_mul_cancel hne]
    unfold goldenRatio
    ring
  rw [key]
  exact Real.sqrt_sq (div_pos pentDiag_pos hφ).le

/-- **`κ = tan(½ arctan(1/φ))`.** -/
theorem dhKappa_eq_tan_half : dhKappa = tan (arctan (1 / goldenRatio) / 2) := by
  have hc : cos (arctan (1 / goldenRatio) / 2) ≠ 0 := by
    apply ne_of_gt; apply cos_pos_of_mem_Ioo; constructor
    · linarith [neg_pi_div_two_lt_arctan (1 / goldenRatio), pi_pos]
    · linarith [arctan_lt_pi_div_two (1 / goldenRatio), pi_pos]
  have hφ := goldenRatio_pos
  have hD := pentDiag_pos
  rw [tan_half_eq hc, sin_arctan, cos_arctan, dhKappa_eq_diag, sqrt_one_add_inv_gold_sq]
  field_simp
  ring

/-- **The 2–5 edge of the `(2,3,5)` triangle.** `cos(arctan(1/φ)) = 1/side`; it equals `φ/√(1 + φ²)` (the angle
between `(0, 1, φ)` and `(0, 0, 1)`) and `cos(π/3)/(sin(π/2) sin(π/5))` (the polar law of cosines). -/
theorem cos_arctan_inv_gold :
    cos (arctan (1 / goldenRatio)) = 1 / pentSide ∧
      cos (arctan (1 / goldenRatio)) = goldenRatio / √(1 + goldenRatio ^ 2) ∧
      cos (arctan (1 / goldenRatio)) = cos (π / 3) / (sin (π / 2) * sin (π / 5)) := by
  have hφ := goldenRatio_pos
  have hs := pentSide_pos
  have hc : cos (arctan (1 / goldenRatio)) = 1 / pentSide := by
    rw [cos_arctan, sqrt_one_add_inv_gold_sq, pentDiag_eq]
    field_simp
  refine ⟨hc, ?_, ?_⟩
  · rw [cos_arctan, show 1 + goldenRatio ^ 2 = goldenRatio ^ 2 * (1 + (1 / goldenRatio) ^ 2) by
      field_simp; ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hφ.le]
    field_simp
  · rw [hc, cos_pi_div_three, sin_pi_div_two]
    unfold pentSide
    field_simp

/-- A fifth root of unity, `e^{2πi/5}`. -/
noncomputable def zeta5 : ℂ := Complex.exp (2 * π * Complex.I / 5)

/-- The quartic character mod 5 with `χ(2) = i`: `χ(1) = 1, χ(2) = i, χ(3) = −i, χ(4) = −1`. -/
noncomputable def quarticChi5 (a : ℕ) : ℂ :=
  if a % 5 = 1 then 1 else if a % 5 = 2 then Complex.I else if a % 5 = 3 then -Complex.I
  else if a % 5 = 4 then -1 else 0

/-- `quarticChi5` is completely multiplicative. -/
theorem quarticChi5_mul (a b : ℕ) : quarticChi5 (a * b) = quarticChi5 a * quarticChi5 b := by
  have ha := Nat.mod_lt a (show 0 < 5 by norm_num)
  have hb := Nat.mod_lt b (show 0 < 5 by norm_num)
  unfold quarticChi5
  rw [Nat.mul_mod]
  interval_cases (a % 5) <;> interval_cases (b % 5) <;> simp [Complex.I_mul_I]

/-- The Gauss sum `τ(χ) = Σ_a χ(a) ζ₅^a`. -/
noncomputable def quarticGauss5 : ℂ := ∑ a ∈ Finset.range 5, quarticChi5 a * zeta5 ^ a

lemma zeta5_pow_eq (k : ℕ) (θ : ℝ) (hθ : θ = 2 * π * k / 5) :
    zeta5 ^ k = (cos θ : ℂ) + (sin θ : ℂ) * Complex.I := by
  rw [zeta5, ← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, hθ]
  congr 1; push_cast; ring

/-- **The pentagon's quartic Gauss sum is `−side + i·diagonal`.** -/
theorem quarticGauss5_eq : quarticGauss5 = ((-pentSide : ℝ) : ℂ) + (pentDiag : ℂ) * Complex.I := by
  have z1 : zeta5 ^ 1 = (cos (2 * π / 5) : ℂ) + (sin (2 * π / 5) : ℂ) * Complex.I :=
    zeta5_pow_eq 1 _ (by push_cast; ring)
  have z2 : zeta5 ^ 2 = ((-cos (π / 5) : ℝ) : ℂ) + (sin (π / 5) : ℂ) * Complex.I := by
    rw [zeta5_pow_eq 2 (π - π / 5) (by push_cast; ring), cos_pi_sub, sin_pi_sub]
  have z3 : zeta5 ^ 3 = ((-cos (π / 5) : ℝ) : ℂ) + ((-sin (π / 5) : ℝ) : ℂ) * Complex.I := by
    rw [zeta5_pow_eq 3 (2 * π - (π - π / 5)) (by push_cast; ring), cos_two_pi_sub, sin_two_pi_sub,
      cos_pi_sub, sin_pi_sub]
  have z4 : zeta5 ^ 4 = (cos (2 * π / 5) : ℂ) + ((-sin (2 * π / 5) : ℝ) : ℂ) * Complex.I := by
    rw [zeta5_pow_eq 4 (2 * π - 2 * π / 5) (by push_cast; ring), cos_two_pi_sub, sin_two_pi_sub]
  have q0 : quarticChi5 0 = 0 := by simp [quarticChi5]
  have q1 : quarticChi5 1 = 1 := by simp [quarticChi5]
  have q2 : quarticChi5 2 = Complex.I := by simp [quarticChi5]
  have q3 : quarticChi5 3 = -Complex.I := by simp [quarticChi5]
  have q4 : quarticChi5 4 = -1 := by simp [quarticChi5]
  simp only [quarticGauss5, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [q0, q1, q2, q3, q4, z1, z2, z3, z4]
  unfold pentSide pentDiag
  push_cast
  linear_combination (2 * Complex.sin ((π : ℂ) / 5)) * Complex.I_sq

/-- The root number `ε = τ(χ)/(i√5)` of the odd quartic character mod 5. -/
noncomputable def rootNumber5 : ℂ := quarticGauss5 / (Complex.I * (√5 : ℝ))

lemma rootNumber5_eq : rootNumber5 = ((pentDiag / √5 : ℝ) : ℂ) + ((pentSide / √5 : ℝ) : ℂ) * Complex.I := by
  have h5 : (√5 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 5)).ne'
  rw [rootNumber5, quarticGauss5_eq, div_eq_iff (mul_ne_zero Complex.I_ne_zero h5)]
  push_cast
  field_simp
  linear_combination (-(pentSide : ℂ)) * Complex.I_sq

/-- `|ε|² = 1`. -/
theorem rootNumber5_normSq : Complex.normSq rootNumber5 = 1 := by
  rw [rootNumber5_eq, Complex.normSq_add_mul_I]
  have h5 : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_pow, div_pow, sqrt5_sq, ← add_div, add_comm, pentSide_sq_add_pentDiag_sq]
  norm_num

/-- **`arg ε = arctan(1/φ)`**: the root number points along the 2–5 edge of the `(2,3,5)` triangle. -/
theorem rootNumber5_arg : Complex.arg rootNumber5 = arctan (1 / goldenRatio) := by
  have h5 : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hre : rootNumber5.re = pentDiag / √5 := by rw [rootNumber5_eq]; simp
  have him : rootNumber5.im = pentSide / √5 := by rw [rootNumber5_eq]; simp
  rw [arg_eq_arctan_of_re_pos (by rw [hre]; exact div_pos pentDiag_pos h5), hre, him, pentDiag_eq]
  congr 1
  have hφ := goldenRatio_pos
  have hs := pentSide_pos
  field_simp

/-- **Davenport–Heilbronn's slope is half the root-number angle: `κ = tan(arg ε / 2)`.** -/
theorem dhKappa_eq_tan_half_arg : dhKappa = tan (Complex.arg rootNumber5 / 2) := by
  rw [rootNumber5_arg]; exact dhKappa_eq_tan_half

/-! ### Triangle × pentagon: discriminant −15 -/

/-- The principal form of discriminant `−15`. -/
def principalForm15 (x y : ℤ) : ℤ := x ^ 2 + x * y + 4 * y ^ 2

/-- The other reduced form of discriminant `−15`. -/
def otherForm15 (x y : ℤ) : ℤ := 2 * x ^ 2 + x * y + 2 * y ^ 2

/-- **The principal form never takes the value 2.** -/
theorem principalForm15_ne_two (x y : ℤ) : principalForm15 x y ≠ 2 := by
  unfold principalForm15
  intro h
  have h8 : (2 * x + y) ^ 2 + 15 * y ^ 2 = 8 := by linear_combination 4 * h
  have hy2 : y ^ 2 = 0 := by
    have h1 : 15 * y ^ 2 ≤ 8 := by nlinarith [sq_nonneg (2 * x + y)]
    have h0 : 0 ≤ y ^ 2 := sq_nonneg y
    generalize y ^ 2 = t at h1 h0 ⊢
    omega
  have hy : y = 0 := pow_eq_zero_iff (by norm_num) |>.mp hy2
  subst hy
  have hx : x ^ 2 = 2 := by linarith
  have h1 : x ≤ 1 := by nlinarith
  have h2 : -1 ≤ x := by nlinarith
  interval_cases x <;> simp_all

/-- The other form takes the value 2. -/
theorem otherForm15_one_zero : otherForm15 1 0 = 2 := by decide

/-- The principal form takes the value 4 at `(2, 0)` and at `(0, 1)`: `4 = 2·2 = ((1+√−15)/2)((1−√−15)/2)`. -/
theorem principalForm15_four : principalForm15 2 0 = 4 ∧ principalForm15 0 1 = 4 := by decide

/-- **The Euler-factor gap.** With `a = χ₁(p)`, `b = χ₂(p)`, `X = p^{−s}`: the local factor of `L(χ₁)L(χ₂)` minus that
of `ζ·L(χ₁χ₂)` (inverted) is `(1 − a)(1 − b)X`. -/
theorem euler_factor_gap {R : Type*} [CommRing R] (a b X : R) :
    (1 - a * X) * (1 - b * X) - (1 - X) * (1 - a * b * X) = (1 - a) * (1 - b) * X := by ring

/-- For signs `a, b = ±1` and `X ≠ 0` (char 0), the two local factors agree unless `a = b = −1`. -/
theorem euler_factors_eq_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {a b X : R}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hX : X ≠ 0) :
    (1 - a * X) * (1 - b * X) = (1 - X) * (1 - a * b * X) ↔ ¬ (a = -1 ∧ b = -1) := by
  rw [← sub_eq_zero, euler_factor_gap]
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num [hX, h2]

/-- The twisted primes of `−15`: `p ≡ 2 (mod 3)` and `p ≡ ±2 (mod 5)` ⇔ `p ≡ 2, 8 (mod 15)`. -/
theorem twisted_mod15 (p : ℕ) :
    (p % 3 = 2 ∧ (p % 5 = 2 ∨ p % 5 = 3)) ↔ (p % 15 = 2 ∨ p % 15 = 8) := by omega

/-- Non-vacuity of `euler_factors_eq_iff`: both outcomes occur over `ℚ` at `X = 1/2`. -/
theorem euler_factors_nonvacuous :
    (1 - (-1 : ℚ) * (1 / 2)) * (1 - (-1) * (1 / 2)) ≠ (1 - 1 / 2) * (1 - (-1) * (-1) * (1 / 2)) ∧
      (1 - (1 : ℚ) * (1 / 2)) * (1 - (-1) * (1 / 2)) = (1 - 1 / 2) * (1 - 1 * (-1) * (1 / 2)) := by
  norm_num

/-! ### The golden loop on the map -/

/-- One slide `T` followed by the dual slide `Tᵀ` is the trace-3 matrix `[[2,1],[1,1]]`. -/
theorem slide_mul_dual : !![(1 : ℤ), 1; 0, 1] * !![1, 0; 1, 1] = !![2, 1; 1, 1] := by
  simp

/-- A hyperbolic integer matrix (`|tr| > 2`) has `|tr| ≥ 3`; trace 3 is the shortest loop. -/
theorem hyperbolic_trace_ge_three (t : ℤ) (h : 2 < |t|) : 3 ≤ |t| := by
  have := Int.add_one_le_of_lt h; simpa using this

/-- `z ↦ (2z + 1)/(z + 1)` fixes `φ`. -/
theorem golden_fixed : (2 * goldenRatio + 1) / (goldenRatio + 1) = goldenRatio := by
  have hφ := goldenRatio_pos
  rw [div_eq_iff (by positivity)]
  linear_combination (-1 : ℝ) * goldenRatio_sq

/-- The eigenvalue of `[[2,1],[1,1]]` is `φ²`: `λ² − 3λ + 1 = 0`. -/
theorem golden_eigen : (goldenRatio ^ 2) ^ 2 - 3 * goldenRatio ^ 2 + 1 = 0 := by
  linear_combination (goldenRatio ^ 2 + goldenRatio - 1) * goldenRatio_sq

/-- Two slides then the dual slide: `T²·Tᵀ = [[3,2],[1,1]]`, trace 4. -/
theorem light_slide : !![(1 : ℤ), 2; 0, 1] * !![1, 0; 1, 1] = !![3, 2; 1, 1] := by
  simp

/-- Its eigenvalue is the light unit `2 + √3`: `λ² − 4λ + 1 = 0`. -/
theorem light_eigen : (2 + √3) ^ 2 - 4 * (2 + √3) + 1 = 0 := by
  linear_combination (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))

/-! ### Vertex labels: where a prime lands on the class-group polygon -/

/-- **The pentagon's labels are golden**: `2cos 72° = 1/φ`, `2cos 144° = −φ` (class group `ℤ/5`, discriminant `−47`). -/
theorem pentagon_labels : 2 * cos (2 * π / 5) = 1 / goldenRatio ∧ 2 * cos (4 * π / 5) = -goldenRatio := by
  have hφ := goldenRatio_pos
  constructor
  · rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul, cos_pi_div_five, eq_div_iff hφ.ne']
    unfold goldenRatio
    linear_combination (1 / 4 + (1 + √5) / 8) * sqrt5_sq
  · rw [show 4 * π / 5 = π - π / 5 by ring, cos_pi_sub, cos_pi_div_five]
    unfold goldenRatio
    ring

/-- The triangle's label: `2cos 120° = −1` (class group `ℤ/3`, discriminant `−23`). -/
theorem triangle_label : 2 * cos (2 * π / 3) = -1 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num

/-- The principal form of discriminant `−23` never takes the values 2 or 3, while `2x² + xy + 3y²` takes both:
the primes 2 and 3 land on the non-principal vertices of the triangle. -/
theorem principalForm23_ne_two_three (x y : ℤ) :
    x ^ 2 + x * y + 6 * y ^ 2 ≠ 2 ∧ x ^ 2 + x * y + 6 * y ^ 2 ≠ 3 := by
  have key : ∀ v : ℤ, v < 6 → x ^ 2 + x * y + 6 * y ^ 2 = v → y = 0 := by
    intro v hv h
    have h4 : (2 * x + y) ^ 2 + 23 * y ^ 2 = 4 * v := by linear_combination 4 * h
    have h1 : 23 * y ^ 2 ≤ 20 := by nlinarith [sq_nonneg (2 * x + y)]
    have h0 : 0 ≤ y ^ 2 := sq_nonneg y
    have hy2 : y ^ 2 = 0 := by generalize y ^ 2 = t at h1 h0 ⊢; omega
    exact pow_eq_zero_iff (by norm_num) |>.mp hy2
  constructor
  · intro h
    have hy := key 2 (by norm_num) h
    subst hy
    have h1 : x ≤ 1 := by nlinarith
    have h2 : -1 ≤ x := by nlinarith
    interval_cases x <;> simp_all
  · intro h
    have hy := key 3 (by norm_num) h
    subst hy
    have h1 : x ≤ 1 := by nlinarith
    have h2 : -1 ≤ x := by nlinarith
    interval_cases x <;> simp_all

theorem otherForm23_two_three : 2 * 1 ^ 2 + 1 * 0 + 3 * 0 ^ 2 = (2 : ℤ) ∧ 2 * 0 ^ 2 + 0 * 1 + 3 * 1 ^ 2 = (3 : ℤ) := by
  norm_num

/-- Euler's certificate with the convenient number 1848: `18518809 = 197² + 1848·100²`. -/
theorem euler_1848 : (18518809 : ℕ) = 197 ^ 2 + 1848 * 100 ^ 2 := by norm_num

/-! ### Vertices and rotations: the imaginary side (entry (32)) -/

/-- **The triangle's Fourier transform.** Rotations from vertices, `K = v₀ + 2v₁` (trivial character) and
`L = v₀ − v₁` (the rotation, weights `1, 2cos 120°`), and back: `v₀ = (K + 2L)/3`, `v₁ = (K − L)/3`. -/
theorem triangle_dft {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (v₀ v₁ : 𝕜) :
    ((v₀ + 2 * v₁) + 2 * (v₀ - v₁)) / 3 = v₀ ∧ ((v₀ + 2 * v₁) - (v₀ - v₁)) / 3 = v₁ := by
  constructor <;> field_simp <;> ring

/-- **The pentagon's golden Fourier transform.** For any `g` with `g² = g + 1`, rotations from vertices
`K = v₀ + 2v₁ + 2v₂`, `L₁ = v₀ + v₁/g − g·v₂`, `L₂ = v₀ − g·v₁ + v₂/g` invert to
`v₀ = (K + 2L₁ + 2L₂)/5`, `v₁ = (K + L₁/g − g·L₂)/5`, `v₂ = (K − g·L₁ + L₂/g)/5`. -/
theorem pentagon_golden_dft {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {g : 𝕜} (hg : g ^ 2 = g + 1)
    (v₀ v₁ v₂ : 𝕜) :
    let K := v₀ + 2 * v₁ + 2 * v₂
    let L₁ := v₀ + v₁ / g - g * v₂
    let L₂ := v₀ - g * v₁ + v₂ / g
    (K + 2 * L₁ + 2 * L₂) / 5 = v₀ ∧ (K + L₁ / g - g * L₂) / 5 = v₁ ∧
      (K - g * L₁ + L₂ / g) / 5 = v₂ := by
  have hg0 : g ≠ 0 := by
    rintro rfl; norm_num at hg
  intro K L₁ L₂
  refine ⟨?_, ?_, ?_⟩ <;> simp only [K, L₁, L₂] <;> field_simp
  · linear_combination (-2 * (v₁ + v₂)) * hg
  · linear_combination (-g * v₀ + (g ^ 2 + g - 1) * v₁) * hg
  · linear_combination (-g * v₀ + (g ^ 2 + g - 1) * v₂) * hg

/-- The golden transform applies to the pentagon itself: `φ² = φ + 1` over `ℂ` (non-vacuity of `hg`). -/
theorem pentagon_golden_dft_complex (v₀ v₁ v₂ : ℂ) :
    let g : ℂ := (goldenRatio : ℂ)
    let K := v₀ + 2 * v₁ + 2 * v₂
    let L₁ := v₀ + v₁ / g - g * v₂
    let L₂ := v₀ - g * v₁ + v₂ / g
    (K + 2 * L₁ + 2 * L₂) / 5 = v₀ ∧ (K + L₁ / g - g * L₂) / 5 = v₁ ∧
      (K - g * L₁ + L₂ / g) / 5 = v₂ :=
  pentagon_golden_dft (by exact_mod_cast goldenRatio_sq) v₀ v₁ v₂

/-- **Rotations carry no pole.** The weights of a non-trivial rotation sum to zero: `1 + 2cos 120° = 0` (triangle),
`1 + 2cos 72° + 2cos 144° = 1 + 1/φ − φ = 0` (pentagon). The trivial rotation `K` has weight sum `h` (3 and 5). -/
theorem rotation_weights_balanced :
    1 + 2 * cos (2 * π / 3) = 0 ∧ 1 + 2 * cos (2 * π / 5) + 2 * cos (4 * π / 5) = 0 ∧
      1 + 1 / goldenRatio - goldenRatio = 0 := by
  have hφ := goldenRatio_pos
  have h3 := triangle_label
  obtain ⟨h1, h2⟩ := pentagon_labels
  have hinv : 1 / goldenRatio = goldenRatio - 1 := by
    rw [eq_comm, eq_div_iff hφ.ne']; linear_combination goldenRatio_sq
  have hg : 1 + 1 / goldenRatio - goldenRatio = 0 := by rw [hinv]; ring
  refine ⟨by linarith, ?_, hg⟩
  rw [h1, h2]; linarith

/-- **A vertex vanishes exactly when the rotations line up with its labels**: `v₁ = 0 ⇔ K + L₁/φ − φL₂ = 0`
(the same labels `2, 1/φ, −φ` that classify the primes landing there). -/
theorem pentagon_vertex_zero_iff {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {g : 𝕜} (hg : g ^ 2 = g + 1)
    (v₀ v₁ v₂ : 𝕜) :
    v₁ = 0 ↔ (v₀ + 2 * v₁ + 2 * v₂) + (v₀ + v₁ / g - g * v₂) / g - g * (v₀ - g * v₁ + v₂ / g) = 0 := by
  have h := (pentagon_golden_dft hg v₀ v₁ v₂).2.1
  simp only at h
  set E := (v₀ + 2 * v₁ + 2 * v₂) + (v₀ + v₁ / g - g * v₂) / g - g * (v₀ - g * v₁ + v₂ / g) with hE
  have h5 : (5 : 𝕜) ≠ 0 := by norm_num
  constructor
  · intro h0; rw [h0] at h; exact (div_eq_zero_iff.mp h).resolve_right h5
  · intro h0; rw [← h, h0, zero_div]

/-! ### The triangle and pentagon built from 2i, 3i, 5i (entry (33)) -/

/-- **Flat prime triangles are twin primes.** If primes `p ≤ q ≤ r` have `p + q = r` (a triangle with sides `p, q, r`,
or `pi, qi, ri`, is flat), then `p = 2` and `r = q + 2`. -/
theorem prime_triangle_flat {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≤ q)
    (h : p + q = r) : p = 2 ∧ r = q + 2 := by
  rcases hp.eq_two_or_odd' with h2 | hpo
  · exact ⟨h2, by omega⟩
  · exfalso
    have hp3 : 3 ≤ p := by have := hp.two_le; rcases hpo with ⟨k, hk⟩; omega
    rcases hq.eq_two_or_odd' with hq2 | hqo
    · omega
    · have hre : Even r := by rw [← h]; exact hpo.add_odd hqo
      rcases hr.eq_two_or_odd' with hr2 | hro
      · omega
      · exact (Nat.not_even_iff_odd.mpr hro) hre

/-- `2i, 3i, 5i` as sides: the triangle `2, 3, 5` is flat. -/
theorem two_three_five_flat : (2 : ℕ) + 3 = 5 ∧ Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 := by norm_num

/-- The cube root of unity `ω = e^{2πi/3}`. -/
noncomputable def omega3 : ℂ := ⟨-1 / 2, √3 / 2⟩

lemma sqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma omega3_sq : omega3 ^ 2 = ⟨-1 / 2, -(√3 / 2)⟩ := by
  apply Complex.ext <;> simp [omega3, pow_two] <;> nlinarith [sqrt3_sq]

lemma omega3_sq_add : omega3 ^ 2 + omega3 + 1 = 0 := by
  rw [omega3_sq]; apply Complex.ext <;> simp [omega3]

/-- **Primes on the corners.** Put `a, a + g₁, a + g₁ + g₂` on the corners `1, ω, ω²`: the centroid offset
`a + (a+g₁)ω + (a+g₁+g₂)ω² = −g₁ + g₂ω²` depends only on the gaps. -/
theorem triangle_gap_offset (a g₁ g₂ : ℂ) :
    a + (a + g₁) * omega3 + (a + g₁ + g₂) * omega3 ^ 2 = -g₁ + g₂ * omega3 ^ 2 := by
  linear_combination (a + g₁) * omega3_sq_add

/-- **Its size is the triangle-lattice norm of the gaps**: `|−g₁ + g₂ω²|² = g₁² + g₁g₂ + g₂²`. -/
theorem triangle_gap_norm (g₁ g₂ : ℝ) :
    Complex.normSq (-(g₁ : ℂ) + (g₂ : ℂ) * omega3 ^ 2) = g₁ ^ 2 + g₁ * g₂ + g₂ ^ 2 := by
  rw [omega3_sq, Complex.normSq_apply]
  simp
  nlinarith [sqrt3_sq]

/-- **Primes in the exponent: the clock triangle's area is a product of three sines.**
`sin a + sin b − sin(a + b) = 4 sin(a/2) sin(b/2) sin((a+b)/2)`; with `a = −t log(3/2)`, `b = −t log(5/3)` the signed
area `½(sin a + sin b − sin(a+b))` of the triangle `2^{−it}, 3^{−it}, 5^{−it}` vanishes exactly on the dark lattices
of `3/2`, `5/3`, `5/2`. -/
theorem inscribed_area_factor (a b : ℝ) :
    sin a + sin b - sin (a + b) = 4 * sin (a / 2) * sin (b / 2) * sin ((a + b) / 2) := by
  have ha : a = 2 * (a / 2) := by ring
  have hb : b = 2 * (b / 2) := by ring
  set x := a / 2; set y := b / 2
  rw [ha, hb, show (2 * x + 2 * y) / 2 = x + y by ring, show 2 * x + 2 * y = 2 * (x + y) by ring,
    sin_two_mul, sin_two_mul, sin_two_mul, sin_add, cos_add]
  linear_combination (-2 * sin x * cos x) * sin_sq_add_cos_sq y + (-2 * sin y * cos y) * sin_sq_add_cos_sq x

end Generations
