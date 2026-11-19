import Mathlib
import Theorems.Thm_Thermo47_eunits_mem
import Theorems.Thm_Thermo47_eunits_card
import Theorems.Thm_RH_DLadder_Low_grh_strip_of_d2_lines
import Theorems.Thm_RH_DLadder_Low_d2_lines_of_rh
import Theorems.Thm_RH_DimensionCollapse_rh_of_strip

/-!
# The jitterbug's states: one motion on the unit circle of `ℤ[ω]`

The jitterbug's 12 points are `(0, ±x, ±y)` and their cyclic shifts with `x² − xy + y² = 1`, the norm of `x + yω` in
`ℤ[ω]` (`normSq_eis`). Its 8 triangles stay equilateral with side `√(2(x² − xy + y²))` at every stage (`triangle_rigid`).
The face twist (the angle of a triangle about its `[111]` axis from the cuboctahedron, resp. the octahedron) is the angle of
`1 + tω` from the unit `1 + ω`, resp. `1` (`faceTwist_cub`, `faceTwist_oct`, `t = y/x`), so the motion is the rotation of
the unit circle of `ℤ[ω]`, and its integer states are the record's six Eisenstein units (`int_states`, `eunits_eq`): the
two with `xy ≠ 0` are cuboctahedra, the four with `xy = 0` octahedra.

Each colour (a `{100}` plane) holds a rectangle `2x × 2y`. Along the motion (stage `t > 0`, `stageX`, `stageY`) its shape
is `t`, its action `log t` (`action`) and its area `4t/(t² − t + 1)` (`area_eq`). The mirror `t ↦ 1/t` (the `{110}`
reflection, `config_mirror`) reverses the action and keeps the area (`action_inv`, `area_inv`); the cuboctahedron
`t = 1` is its fixed point, where the area is largest (`area_le`). At the two ends the action runs to `±∞` and the area to
`0` (`action_atTop`, `action_zero`, `area_atTop`, `area_zero`), and the two end states are one octahedron (`ends_meet`).
The golden states: `faceTwist_golden`, `faceTwist_golden_oct`, `area_golden`.

The door (§5): at the cuboctahedron the colour rectangle is the square lattice `2ℤ × 2ℤ`, whose regularised theta is the
record's `D = 2` spectrum at `2u` (`colourSpectrum_cub`), so its Mellin transform is `2^{−s}` times the `D = 2` one
(`mellin_colourSpectrum_cub`), and the sealed `RH.DLadder.Low.grh_strip_of_d2_lines` gives
`riemannHypothesis_of_cuboct_lines`: if the cuboctahedron state's spectrum has its zeros in `0 < Re s < 2` on `Re s = 1`,
RH holds. With the sealed `d2_lines_of_rh` this is an equivalence with RH and GRH for `L(χ₋₄)` (`cuboct_lines_iff`).
-/

namespace RH.JitterbugStates

open Complex Filter Topology
open scoped goldenRatio

/-! ## 1. The motion -/

/-- `ω = e^{2πi/3} = −1/2 + i√3/2`. -/
noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- The point `x + yω` of the plane of `ℤ[ω]`. -/
noncomputable def eis (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * ω

/-- The jitterbug's norm `x² − xy + y²`, the record's `Thermo47.enorm` read over `ℝ`. -/
def jnorm (x y : ℝ) : ℝ := x ^ 2 - x * y + y ^ 2

lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma den_pos (t : ℝ) : 0 < t ^ 2 - t + 1 := by nlinarith [sq_nonneg (t - 1 / 2)]

/-- `|x + yω|² = x² − xy + y²`: the jitterbug's curve `x² − xy + y² = 1` is the unit circle of `ℤ[ω]`. On the jitterbug
route this puts the motion on the record's Eisenstein norm. -/
theorem normSq_eis (x y : ℝ) : Complex.normSq (eis x y) = jnorm x y := by
  have h3 := sqrt3_sq
  simp only [eis, ω, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, jnorm]
  linear_combination (y ^ 2 / 4) * h3

/-- Squared distance in `ℝ³`. -/
def d2 (p q : Fin 3 → ℝ) : ℝ := ∑ i, (p i - q i) ^ 2

/-- Corner on the `x`-free axis pair of the triangle with signs `e₁, e₂, e₃`: `(0, e₂x, e₃y)`. -/
def cornerA (x y e₂ e₃ : ℝ) : Fin 3 → ℝ := ![0, e₂ * x, e₃ * y]
/-- `(e₁y, 0, e₃x)`. -/
def cornerB (x y e₁ e₃ : ℝ) : Fin 3 → ℝ := ![e₁ * y, 0, e₃ * x]
/-- `(e₁x, e₂y, 0)`. -/
def cornerC (x y e₁ e₂ : ℝ) : Fin 3 → ℝ := ![e₁ * x, e₂ * y, 0]

/-- Each of the 8 triangles `(0, e₂x, e₃y), (e₁y, 0, e₃x), (e₁x, e₂y, 0)` (`eᵢ = ±1`) has all three sides of square length
`2(x² − xy + y²)`: on the curve every triangle is rigid. On the jitterbug route this is why the motion is one parameter. -/
theorem triangle_rigid (x y e₁ e₂ e₃ : ℝ) (h₁ : e₁ ^ 2 = 1) (h₂ : e₂ ^ 2 = 1) (h₃ : e₃ ^ 2 = 1) :
    d2 (cornerA x y e₂ e₃) (cornerB x y e₁ e₃) = 2 * jnorm x y ∧
      d2 (cornerB x y e₁ e₃) (cornerC x y e₁ e₂) = 2 * jnorm x y ∧
      d2 (cornerC x y e₁ e₂) (cornerA x y e₂ e₃) = 2 * jnorm x y := by
  simp only [d2, cornerA, cornerB, cornerC, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, jnorm]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination y ^ 2 * h₁ + x ^ 2 * h₂ + (y - x) ^ 2 * h₃
  · linear_combination (y - x) ^ 2 * h₁ + y ^ 2 * h₂ + x ^ 2 * h₃
  · linear_combination x ^ 2 * h₁ + (y - x) ^ 2 * h₂ + y ^ 2 * h₃

lemma re_twist_cub (t : ℝ) : (eis 1 t * (starRingEnd ℂ) (eis 1 1)).re = (1 + t) / 2 := by
  have h3 := sqrt3_sq
  simp only [eis, ω, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_one, Complex.one_re, Complex.one_im]
  linear_combination (t / 4) * h3

lemma re_twist_oct (t : ℝ) : (eis 1 t * (starRingEnd ℂ) (eis 1 0)).re = (2 - t) / 2 := by
  simp only [eis, ω, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_one, Complex.one_re, Complex.one_im,
    Complex.ofReal_zero, Complex.zero_re, Complex.zero_im]
  ring

/-- The face twist from the cuboctahedron: `cos²` of the angle of `1 + tω` from the unit `1 + ω` is
`(1 + t)²/(4(t² − t + 1))`, the thesis's face-twist formula for the triangle `(1, t, 0), (t, 0, 1), (0, 1, t)`. On the
jitterbug route: the twist is the rotation of `ℤ[ω]`'s unit circle. -/
theorem faceTwist_cub (t : ℝ) :
    (eis 1 t * (starRingEnd ℂ) (eis 1 1)).re ^ 2 / (Complex.normSq (eis 1 t) * Complex.normSq (eis 1 1)) =
      (1 + t) ^ 2 / (4 * (t ^ 2 - t + 1)) := by
  rw [re_twist_cub, normSq_eis, normSq_eis]
  have hD : (1 : ℝ) ^ 2 - 1 * t + t ^ 2 = t ^ 2 - t + 1 := by ring
  simp only [jnorm, hD, mul_one]
  have := (den_pos t).ne'
  field_simp
  ring

/-- The face twist from the octahedron: the angle of `1 + tω` from the unit `1` has `cos² = (2 − t)²/(4(t² − t + 1))`. -/
theorem faceTwist_oct (t : ℝ) :
    (eis 1 t * (starRingEnd ℂ) (eis 1 0)).re ^ 2 / (Complex.normSq (eis 1 t) * Complex.normSq (eis 1 0)) =
      (2 - t) ^ 2 / (4 * (t ^ 2 - t + 1)) := by
  rw [re_twist_oct, normSq_eis, normSq_eis]
  have hD : (1 : ℝ) ^ 2 - 1 * t + t ^ 2 = t ^ 2 - t + 1 := by ring
  have h1 : (1 : ℝ) ^ 2 - 1 * 0 + 0 ^ 2 = 1 := by norm_num
  simp only [jnorm, hD, h1, mul_one]
  have := (den_pos t).ne'
  field_simp
  ring

lemma inv_gold_eq : φ⁻¹ = φ - 1 := by
  rw [Real.inv_goldenRatio]
  linarith [Real.goldenRatio_add_goldenConj]

/-- At the golden stage `t = φ` (the icosahedron) the twist from the cuboctahedron has `cos² = (7 + 3√5)/16`. -/
theorem faceTwist_golden : (1 + φ) ^ 2 / (4 * (φ ^ 2 - φ + 1)) = (7 + 3 * Real.sqrt 5) / 16 := by
  have h := Real.goldenRatio_sq
  have h2 : φ ^ 2 - φ + 1 = 2 := by rw [h]; ring
  rw [h2]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [Real.goldenRatio]
  linear_combination (1 / 32) * h5

/-- At the other golden stage `t = 1/φ` the twist from the octahedron has `cos² = 5/8`. -/
theorem faceTwist_golden_oct : (2 - φ⁻¹) ^ 2 / (4 * (φ⁻¹ ^ 2 - φ⁻¹ + 1)) = 5 / 8 := by
  have h := Real.goldenRatio_sq
  have hlt : φ < 2 := by
    rw [Real.goldenRatio]
    have : Real.sqrt 5 < 3 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  rw [inv_gold_eq]
  have hden : 4 * ((φ - 1) ^ 2 - (φ - 1) + 1) = 8 * (2 - φ) := by linear_combination 4 * h
  have hnum : (2 - (φ - 1)) ^ 2 = 5 * (2 - φ) := by linear_combination h
  rw [hden, hnum, mul_div_mul_right _ _ (show (2 - φ) ≠ 0 by linarith)]

/-! ## 2. The integer states -/

/-- The integer stages of the motion are the record's Eisenstein units: `x² − xy + y² = 1` over `ℤ` exactly on
`Thermo47.eunits`. On the jitterbug route: the resting states are the units. -/
theorem int_states (z : ℤ × ℤ) : jnorm z.1 z.2 = 1 ↔ z ∈ Thermo47.eunits := by
  rw [Thermo47.eunits_mem, Thermo47.enorm, jnorm]
  constructor <;> intro h <;> exact_mod_cast h

/-- The six units: `(1,1), (−1,−1)` (the cuboctahedron, `xy ≠ 0`) and `(1,0), (0,1), (−1,0), (0,−1)` (the octahedron). -/
theorem eunits_eq : Thermo47.eunits = {(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)} := by decide

/-- There are six integer states (the record's `Thermo47.eunits_card`). -/
theorem six_states : Thermo47.eunits.card = 6 := Thermo47.eunits_card

/-! ## 3. Configurations, the mirror and the two ends -/

/-- The 12 points `(0, ±x, ±y)` and their cyclic shifts. -/
def config (x y : ℝ) : Set (Fin 3 → ℝ) :=
  {v | ∃ a b : ℝ, (a = x ∨ a = -x) ∧ (b = y ∨ b = -y) ∧ (v = ![0, a, b] ∨ v = ![b, 0, a] ∨ v = ![a, b, 0])}

/-- The mirror: exchanging `x` and `y` is the reflection swapping the second and third coordinates (a `{110}`
reflection). On the jitterbug route: the mirror is the twist run backwards. -/
theorem config_mirror (x y : ℝ) (v : Fin 3 → ℝ) : v ∈ config y x ↔ ![v 0, v 2, v 1] ∈ config x y := by
  have key : ∀ p q r : ℝ, v = ![p, q, r] ↔ ![v 0, v 2, v 1] = ![p, r, q] := by
    intro p q r
    constructor
    · rintro rfl; rfl
    · intro h
      funext i
      fin_cases i
      · simpa using congrFun h 0
      · simpa using congrFun h 2
      · simpa using congrFun h 1
  simp only [config, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ha, hb, hv⟩
    refine ⟨b, a, hb, ha, ?_⟩
    rcases hv with hv | hv | hv
    · exact Or.inl ((key _ _ _).1 hv)
    · exact Or.inr (Or.inr ((key _ _ _).1 hv))
    · exact Or.inr (Or.inl ((key _ _ _).1 hv))
  · rintro ⟨a, b, ha, hb, hw⟩
    refine ⟨b, a, hb, ha, ?_⟩
    rcases hw with hw | hw | hw
    · exact Or.inl ((key 0 b a).2 hw)
    · exact Or.inr (Or.inr ((key b a 0).2 hw))
    · exact Or.inr (Or.inl ((key a 0 b).2 hw))

/-- The two ends of the motion are one state: the configuration at `(1, 0)` equals the one at `(0, 1)` (the
octahedron). On the jitterbug route: the far ends of the action (`±∞`) meet. -/
theorem ends_meet : config 1 0 = config 0 1 := by
  ext v
  simp only [config, Set.mem_ofPred_eq, neg_zero, or_self]
  constructor
  · rintro ⟨a, b, ha, rfl, hv⟩
    refine ⟨0, a, rfl, ha, ?_⟩
    rcases hv with hv | hv | hv
    · exact Or.inr (Or.inr hv)
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
  · rintro ⟨a, b, rfl, hb, hv⟩
    refine ⟨b, 0, hb, rfl, ?_⟩
    rcases hv with hv | hv | hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hv)
    · exact Or.inl hv

/-! ## 4. Shape, action and area along the motion -/

/-- The stage with shape `t`: `x = 1/√(t² − t + 1)`. -/
noncomputable def stageX (t : ℝ) : ℝ := 1 / Real.sqrt (t ^ 2 - t + 1)
/-- `y = t/√(t² − t + 1)`. -/
noncomputable def stageY (t : ℝ) : ℝ := t / Real.sqrt (t ^ 2 - t + 1)

/-- Every stage is on the curve: `x² − xy + y² = 1`. -/
lemma sqrtDen (t : ℝ) :
    ∃ s : ℝ, s = Real.sqrt (t ^ 2 - t + 1) ∧ s ^ 2 = t ^ 2 - t + 1 ∧ s ≠ 0 :=
  ⟨_, rfl, Real.sq_sqrt (den_pos t).le, (Real.sqrt_pos.2 (den_pos t)).ne'⟩

theorem stage_on_curve (t : ℝ) : jnorm (stageX t) (stageY t) = 1 := by
  obtain ⟨s, hsd, hs, hne⟩ := sqrtDen t
  simp only [jnorm, stageX, stageY, ← hsd]
  field_simp
  linear_combination -hs

/-- The shape of the stage's colour rectangle: `y/x = t`. -/
theorem stage_shape (t : ℝ) : stageY t / stageX t = t := by
  obtain ⟨s, hsd, -, hne⟩ := sqrtDen t
  simp only [stageX, stageY, ← hsd]
  field_simp

/-- The action of the stage: the hyperbolic length `log t` of the colour rectangle's path from the square. -/
noncomputable def action (t : ℝ) : ℝ := Real.log t

/-- The mirror reverses the action. -/
theorem action_inv (t : ℝ) : action t⁻¹ = -action t := Real.log_inv t

/-- The action vanishes at the cuboctahedron. -/
theorem action_one : action 1 = 0 := Real.log_one

/-- One end of the motion: the action runs to `+∞` (UV). -/
theorem action_atTop : Tendsto action atTop atTop := Real.tendsto_log_atTop

/-- The other end: the action runs to `−∞` (IR). -/
theorem action_zero : Tendsto action (𝓝[>] 0) atBot :=
  Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono _ fun _ hx => (Set.mem_Ioi.1 hx).ne')

/-- The area `2x · 2y` of the stage's colour rectangle. -/
noncomputable def area (t : ℝ) : ℝ := 4 * stageX t * stageY t

theorem area_eq (t : ℝ) : area t = 4 * t / (t ^ 2 - t + 1) := by
  obtain ⟨s, hsd, hs, hne⟩ := sqrtDen t
  simp only [area, stageX, stageY, ← hsd]
  rw [← hs]
  field_simp

/-- The area is at most 4, its value at the cuboctahedron: the square is the most expanded state. -/
theorem area_le (t : ℝ) : area t ≤ 4 := by
  rw [area_eq, div_le_iff₀ (den_pos t)]
  nlinarith [sq_nonneg (t - 1)]

theorem area_one : area 1 = 4 := by rw [area_eq]; norm_num

/-- The mirror keeps the area. -/
theorem area_inv (t : ℝ) (ht : 0 < t) : area t⁻¹ = area t := by
  rw [area_eq, area_eq]
  have := den_pos t
  field_simp
  ring

/-- At the icosahedron `t = φ` the area is `2φ`. -/
theorem area_golden : area φ = 2 * φ := by
  rw [area_eq, show φ ^ 2 - φ + 1 = 2 by rw [Real.goldenRatio_sq]; ring]
  ring

lemma area_cont : Continuous fun t : ℝ => 4 * t / (t ^ 2 - t + 1) :=
  (continuous_const.mul continuous_id).div (by fun_prop) fun t => (den_pos t).ne'

/-- The area collapses at the IR end. -/
theorem area_zero : Tendsto area (𝓝[>] 0) (𝓝 0) := by
  have h := area_cont.tendsto 0
  simp only [mul_zero, zero_div] at h
  rw [show area = fun t => 4 * t / (t ^ 2 - t + 1) from funext area_eq]
  exact h.mono_left nhdsWithin_le_nhds

/-- The area collapses at the UV end. -/
theorem area_atTop : Tendsto area atTop (𝓝 0) := by
  have h := (area_cont.tendsto 0).comp tendsto_inv_atTop_zero
  simp only [mul_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp]
  rw [← area_eq, area_inv t ht]

/-- The branch point of the record's sheet swap `s(x, y) = (x, x − y)`: `(2/√3, 1/√3)` is on the curve, the two sheets
meet there (`4 − 3x² = 0`) and `s` fixes it; its shape is `t = 1/2`. -/
theorem branch_point :
    jnorm (2 / Real.sqrt 3) (1 / Real.sqrt 3) = 1 ∧ 4 - 3 * (2 / Real.sqrt 3) ^ 2 = 0 ∧
      2 / Real.sqrt 3 - 1 / Real.sqrt 3 = 1 / Real.sqrt 3 := by
  have h3 := sqrt3_sq
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  refine ⟨?_, ?_, by ring⟩
  · simp only [jnorm]; field_simp; linarith
  · field_simp; linarith

/-- Turok's modulus `j(X) = 256 (X − 3)³/(X − 4)` (the thesis's chapter 4) at the states: `0` and `9/2` (the square,
`j = 1728`), `3` (the isotropic triangles, `j = 0`), `36` (the `1 : 2` rectangle, `j = 287496 = 66³`). -/
noncomputable def turokJ (X : ℝ) : ℝ := 256 * (X - 3) ^ 3 / (X - 4)

theorem turokJ_values :
    turokJ 0 = 1728 ∧ turokJ (9 / 2) = 1728 ∧ turokJ 3 = 0 ∧ turokJ 36 = 287496 ∧ (287496 : ℝ) = 66 ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩ <;> norm_num [turokJ]

/-- Hartnoll–Yang's scale factors in their eq. (3): `β₁ = e^T x/(√2 y)`, `β₂ = e^T (1 − x)/(√2 y)`,
`β₃ = e^T (x(x − 1) + y²)/(√2 y)` at `τ = x + iy`. -/
noncomputable def beta1 (T x y : ℝ) : ℝ := Real.exp T * x / (Real.sqrt 2 * y)
noncomputable def beta2 (T x y : ℝ) : ℝ := Real.exp T * (1 - x) / (Real.sqrt 2 * y)
noncomputable def beta3 (T x y : ℝ) : ℝ := Real.exp T * (x * (x - 1) + y ^ 2) / (Real.sqrt 2 * y)

/-- On the curvature wall `Re τ = 0`: `β₁ = 0` and `β₂/β₃ = 1/y²`. With `τ = it` the colour rectangle's shape, the
rectangle's sides squared are Hartnoll–Yang's two nonzero scale factors' ratio. -/
theorem hartnoll_wall (T y : ℝ) (hy : 0 < y) : beta1 T 0 y = 0 ∧ beta2 T 0 y / beta3 T 0 y = 1 / y ^ 2 := by
  have he := Real.exp_pos T
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨by simp [beta1], ?_⟩
  simp only [beta2, beta3]
  field_simp
  ring

/-! ## 5. The door: the cuboctahedron state carries the `D = 2` rung -/

open RH.DLadder.Low

/-- The colour rectangle's form on its lattice `2xℤ × 2yℤ`: `(a, b) ↦ 4x²a² + 4y²b²`. -/
def rectForm (x y : ℝ) (v : Z2Nz) : ℝ := 4 * x ^ 2 * (v.1.1 : ℝ) ^ 2 + 4 * y ^ 2 * (v.1.2 : ℝ) ^ 2

/-- The colour rectangle's regularised spectrum: `∑_{v ≠ 0} e^{−π u² Q(v)}` minus its pole `1/(4xy u²)` (`4xy` is the
area). -/
noncomputable def colourSpectrum (x y u : ℝ) : ℝ :=
  RH.E8Absorption.periodized (rectForm x y) u - (4 * x * y * u ^ 2)⁻¹

/-- At the cuboctahedron (`x = y = 1`, the square `2ℤ × 2ℤ`) the colour spectrum is the record's `D = 2` spectrum at `2u`.
On the jitterbug route: this is the state the `D = 2` door reads. -/
theorem colourSpectrum_cub (u : ℝ) : colourSpectrum 1 1 u = P2reg (2 * u) := by
  unfold colourSpectrum P2reg periodizedReg RH.E8Absorption.periodized RH.E8Absorption.thetaP rectForm Q2 N2
  congr 1
  · congr 1
    funext v
    congr 1
    ring
  · ring

/-- Its Mellin transform is `2^{−s}` times the `D = 2` one. -/
theorem mellin_colourSpectrum_cub (s : ℂ) :
    mellin (fun u => ((colourSpectrum 1 1 u : ℝ) : ℂ)) s =
      ((2 : ℝ) : ℂ) ^ (-s) • mellin (fun u => ((P2reg u : ℝ) : ℂ)) s := by
  simp only [colourSpectrum_cub]
  exact mellin_comp_mul_left (fun u => ((P2reg u : ℝ) : ℂ)) s two_pos

/-- The cuboctahedron state's lines give the `D = 2` lines. -/
theorem d2_lines_of_cuboct_lines
    (h : ∀ s : ℂ, 0 < s.re → s.re < 2 → mellin (fun u => ((colourSpectrum 1 1 u : ℝ) : ℂ)) s = 0 → s.re = 1) :
    ∀ s : ℂ, 0 < s.re → s.re < 2 → mellin (fun u => ((P2reg u : ℝ) : ℂ)) s = 0 → s.re = 1 :=
  fun s h0 h1 hz => h s h0 h1 (by rw [mellin_colourSpectrum_cub, hz, smul_zero])

/-- **The door.** If the cuboctahedron state's spectrum has every zero in `0 < Re s < 2` on `Re s = 1`, then RH. Through
the sealed `RH.DLadder.Low.grh_strip_of_d2_lines` and `RH.DimensionCollapse.rh_of_strip`; its open input is the
cuboctahedron state's lines. -/
theorem riemannHypothesis_of_cuboct_lines
    (h : ∀ s : ℂ, 0 < s.re → s.re < 2 → mellin (fun u => ((colourSpectrum 1 1 u : ℝ) : ℂ)) s = 0 → s.re = 1) :
    RiemannHypothesis := by
  have hz := (grh_strip_of_d2_lines (d2_lines_of_cuboct_lines h)).1
  exact RH.DimensionCollapse.rh_of_strip fun ρ hζ h0 h1 => hz ρ h0 h1 hζ

/-- RH and GRH for `L(χ₋₄)` give the cuboctahedron state's lines (the sealed `d2_lines_of_rh`). -/
theorem cuboct_lines_of_rh (hRH : RiemannHypothesis)
    (hL : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiC ρ = 0 → ρ.re = 1 / 2) :
    ∀ s : ℂ, 0 < s.re → s.re < 2 → mellin (fun u => ((colourSpectrum 1 1 u : ℝ) : ℂ)) s = 0 → s.re = 1 := by
  intro s h0 h1 hz
  rw [mellin_colourSpectrum_cub] at hz
  have h2 : ((2 : ℝ) : ℂ) ^ (-s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    exact Complex.exp_ne_zero _
  exact d2_lines_of_rh hRH hL h0 h1 ((smul_eq_zero.mp hz).resolve_left h2)

/-- RH together with GRH for `L(χ₋₄)` is equivalent to the cuboctahedron state's lines. -/
theorem cuboct_lines_iff :
    (RiemannHypothesis ∧
        ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiC ρ = 0 → ρ.re = 1 / 2) ↔
      ∀ s : ℂ, 0 < s.re → s.re < 2 → mellin (fun u => ((colourSpectrum 1 1 u : ℝ) : ℂ)) s = 0 → s.re = 1 :=
  ⟨fun h => cuboct_lines_of_rh h.1 h.2,
    fun h => ⟨riemannHypothesis_of_cuboct_lines h, (grh_strip_of_d2_lines (d2_lines_of_cuboct_lines h)).2⟩⟩

end RH.JitterbugStates

#print axioms RH.JitterbugStates.triangle_rigid
#print axioms RH.JitterbugStates.faceTwist_cub
#print axioms RH.JitterbugStates.faceTwist_golden_oct
#print axioms RH.JitterbugStates.int_states
#print axioms RH.JitterbugStates.config_mirror
#print axioms RH.JitterbugStates.ends_meet
#print axioms RH.JitterbugStates.area_atTop
#print axioms RH.JitterbugStates.hartnoll_wall
#print axioms RH.JitterbugStates.riemannHypothesis_of_cuboct_lines
#print axioms RH.JitterbugStates.cuboct_lines_iff
