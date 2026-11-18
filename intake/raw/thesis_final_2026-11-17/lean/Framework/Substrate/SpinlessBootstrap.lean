import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# `SpinlessBootstrap` — the exact identities of Chapter 5 §5.5.5 item (xxxi)

The thesis read against *The spinless modular bootstrap at large central charge*
(hexagon:2611.00174v1). That paper proves that the best bound on the lightest primary of a
two-dimensional conformal field theory obtainable from modular `S` invariance at zero angular potential
is `Δ₁ ≤ c/Λ_V + o(c)` with `Λ_V = 12π²/(π² + 4 arcsinh² 1)`. A bound with endpoint `x₁` has slope
`1/Λ = 1/12 + x₁²/3`, and `x₁* = arcsinh(1)/π`, the solution of `sinh πx = 1`.

Nothing here proves the paper's theorems. This file holds the exact identities that the comparison
with the thesis uses; the numerical checks are in
`05_brandt_hamiltonian/sage/spinless_bootstrap_btz_2026_11_16.sage`.

* Spin (item (xxxi)(n)): `jitterbug_turn`, `jitterbug_turn_odd`, `jitterbug_turn_golden`,
  `jitterbug_turn_sqrt2` (the turn about `[111]`); `stacking_path_reflection`, `stacking_gap_minimum`
  (FCC, simple cubic, BCC on the `[111]` axis; `S` fixes the magic angle); `glue_weights`,
  `gluing_counts_three_ways`, `stacking_label_square`, `tetracode`, `sector_group_orders`,
  `golden_S_matrix`, `rung_T_phase` (the glue classes under `S` and `T`); `frobenius_odd_hop`,
  `frobenius_odd_eigenvectors`, `no_conjugate_edge_no_phi` (why `φ` comes with the Frobenius flip);
  `flip_is_root_exchange`, `three_flips`, `fcc_shells_flip`, `kerr_rung_three_omega`, `ergo_touch`,
  `eisenstein_touch_angle` (the flips); `two_pair_odd_sector`, `odd_sector_census` (the odd sector at
  five levels); `golden_hecke_ladder`, `golden_trace_class_numbers` (the Hecke primes 2 to 13 on the
  golden sector, the quark transition).
* `slope_hellerman`, `slope_btz`, `slope_xStar`: the slopes `6`, `12` and `Λ_V` at `x = 1/2`, `0`, `x₁*`.
* `hellerman_is_hawking_page`, `hp_energy_is_quarter`, `btz_threshold_is_eighth`, `best_energy`:
  with `b = ρ/2` (`ρ` the BTZ horizon radius in AdS units) and Brown–Henneaux `c = 3ℓ/2G`, the bound
  `c/6` is the Hawking–Page black hole and equals `ℓ/4G`; the threshold `c/12` is `ℓ/8G`.
* `hp_temperature_times_area`: in boundary dimension two `T_HP · A = 1`.
* `sinh_tip`, `cosh_tip`, `cosh_two_tip`, `exp_tip`, `exp_two_tip`, `holonomy_trace_at_best_slope`:
  at the best slope `sinh = 1`, `cosh = √2`, `cosh(2·) = 3`, `e^{2πx₁*} = 3 + 2√2`, holonomy trace `6`.
* `band_edges`, `band_edges_reciprocal`, `uniformizing_discriminant`, `ramanujan_interval_inversion`:
  the edges `(√2 ∓ 1)²` of the paper's uniformizing quadratic are the Ramanujan edges of the Laplacian
  `3 − B₂` of the tree at `q = 2`, and that interval is closed under inversion only at `q = 2`.
* `hecke_eigenvalue_cosh`, `band_relation_is_hecke`: `q^s + q^{1−s} = 2√q · cosh((s − ½) log q)`, which is
  the paper's band relation `sinh πx = cosh πv` under `sinh πx = λ/2√q`, `πv = (s − ½) log q`.
* `sheet_exchange_is_functional_equation`: `v ↦ −v` is `s ↦ 1 − s`.
* `photon_past_tip`: the Eisenstein eigenvalue `q + 1` has `((q+1)/2√q)² = 1 + (q−1)²/4q > 1`.
* `virasoro_count_c12`, `e8_count_c4`, `free_fermion_line`, `shell_is_not_sqrt_q`: the integers of the
  two exactly solved central charges.
* `symbol1`, `symbol3`, their oddness, and `symbol3_zeros_on_critical_line`: the Mellin symbols of the
  first two derivative functionals; the zeros of the cubic are `½` and `½ ± i√5/2`.
* `kerr_four_dim_self_dual`, `cell_b_sq`, `cardy_level`, `cell_central_charges`,
  `holomorphic_as_spinless`, `entropy_at_best_slope`: the Kerr/CFT values of Chapter 4 §4.1.4d in the
  paper's variable (four-dimensional Kerr at the self-dual point `b = ½`; the cell at `b = 3√5/2`; the
  Cardy level `n_s J/2`; the central charges `4` and `12`).
* `banner_dimension`, `bf_bound`, `probe_regime`, `probe_thresholds`, `symbolD1_odd`, `symbolD2_even`,
  `symbolD2_zeros_on_axis`, `banner_ladder_step`, `banner_values`, `hp_chaos_exponent_ratio`: Chapter 13's
  BTZ banner (the dimension `D = 2Δ` of the matching Fourier problem; the probe regime; the symbols in
  dimension `D`; the momentum ladder).
* `lattice_determinants`, `level_two_rescaling`, `gaps_against_line`, `virasoro_against_twin`,
  `line_norms`: the lattices of Chapter 4 §4.4.4 as spectra of the twin problem.
* `jitterbug_tight_frame`, `jitterbug_degree_four`, `jitterbug_icosahedron`, `jitterbug_magic_cosines`,
  `wick_magic_gap`, `bain_reflection`, `gluing_counts`, `modular_gap`: the transition of Chapter 4 §4.3.2
  (the jitterbug as a tight frame, its icosahedron and magic points; the Bain reflection; the gluings).
-/

namespace Framework.Substrate.SpinlessBootstrap

open Real

/-! ## Slopes -/

/-- The slope `Λ` of a bound with endpoint `x₁`: `1/Λ = 1/12 + x₁²/3` (the paper's (2.19)). -/
noncomputable def slope (x : ℝ) : ℝ := 1 / (1 / 12 + x ^ 2 / 3)

/-- The endpoint of the best bound, `x₁* = arcsinh(1)/π`. -/
noncomputable def xStar : ℝ := arsinh 1 / π

/-- The best slope, `Λ_V = 12π²/(π² + 4 arcsinh² 1)`. -/
noncomputable def LambdaV : ℝ := 12 * π ^ 2 / (π ^ 2 + 4 * arsinh 1 ^ 2)

/-- Hellerman's slope `6` is the endpoint `x = 1/2`. -/
theorem slope_hellerman : slope (1 / 2) = 6 := by unfold slope; norm_num

/-- The BTZ threshold `x = 0` is the slope `12`. -/
theorem slope_btz : slope 0 = 12 := by unfold slope; norm_num

/-- The endpoint `x₁*` gives `Λ_V`. -/
theorem slope_xStar : slope xStar = LambdaV := by
  unfold slope xStar LambdaV
  have hπ : π ≠ 0 := pi_ne_zero
  have h : π ^ 2 + 4 * arsinh 1 ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-! ## Horizon variables: `b = ρ/2`, Brown–Henneaux `c = 3ℓ/2G` -/

/-- `Δ − c/12 = (c/12)ρ²` and `t = c b²/3` agree when `b = ρ/2`; at `ρ = 1` the dimension is `c/6`. -/
theorem hellerman_is_hawking_page (c ρ : ℝ) :
    c / 3 * (ρ / 2) ^ 2 = c / 12 * ρ ^ 2 ∧ c / 12 + c / 12 * (1 : ℝ) ^ 2 = c / 6 := by
  constructor <;> ring

/-- With `c = 3ℓ/2G`, Hellerman's `c/6` is `ℓ/4G`: energy above the vacuum `1/4G`. -/
theorem hp_energy_is_quarter (ℓ G : ℝ) (hG : G ≠ 0) : 3 * ℓ / (2 * G) / 6 = ℓ / (4 * G) := by
  field_simp; ring

/-- With `c = 3ℓ/2G`, the BTZ threshold `c/12` is `ℓ/8G`. -/
theorem btz_threshold_is_eighth (ℓ G : ℝ) (hG : G ≠ 0) : 3 * ℓ / (2 * G) / 12 = ℓ / (8 * G) := by
  field_simp; ring

/-- With `c = 3ℓ/2G`, a bound `c/Λ` is `ℓ/(κG)` with `κ = 2Λ/3`. -/
theorem best_energy (ℓ G Λ : ℝ) (hG : G ≠ 0) (hΛ : Λ ≠ 0) :
    3 * ℓ / (2 * G) / Λ = ℓ / (2 * Λ / 3 * G) := by
  field_simp

/-- In boundary dimension two the Hawking–Page temperature `1/2πR` times the horizon length `2πR` is `1`,
so the energy `T·S` of that black hole above the vacuum is `1/4G` exactly. -/
theorem hp_temperature_times_area (R G : ℝ) (hR : R ≠ 0) (hG : G ≠ 0) :
    1 / (2 * π * R) * (2 * π * R / (4 * G)) = 1 / (4 * G) := by
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp

/-! ## The tip `sinh πx = 1` -/

theorem sinh_tip : sinh (arsinh 1) = 1 := sinh_arsinh 1

theorem cosh_tip : cosh (arsinh 1) = √2 := by
  have h := cosh_sq (arsinh 1)
  rw [sinh_arsinh] at h
  have h2 : cosh (arsinh 1) ^ 2 = 2 := by rw [h]; norm_num
  have hpos : 0 ≤ cosh (arsinh 1) := (cosh_pos _).le
  rw [← h2, sqrt_sq hpos]

theorem cosh_two_tip : cosh (2 * arsinh 1) = 3 := by
  rw [cosh_two_mul, cosh_sq, sinh_arsinh]; norm_num

theorem exp_tip : exp (arsinh 1) = 1 + √2 := by
  rw [exp_arsinh]; norm_num

theorem exp_two_tip : exp (2 * arsinh 1) = 3 + 2 * √2 := by
  have h : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  rw [two_mul, exp_add, exp_tip]
  nlinarith [h]

/-- The BTZ black hole at the best slope has horizon radius `ρ* = 2x₁*` and holonomy trace
`2 cosh(πρ*) = 6`. -/
theorem holonomy_trace_at_best_slope : 2 * cosh (π * (2 * xStar)) = 6 := by
  have hπ : π ≠ 0 := pi_ne_zero
  have h : π * (2 * xStar) = 2 * arsinh 1 := by unfold xStar; field_simp
  rw [h, cosh_two_tip]; norm_num

/-! ## The edge and the tree at `q = 2` -/

theorem band_edges : (√2 - 1) ^ 2 = 3 - 2 * √2 ∧ (√2 + 1) ^ 2 = 3 + 2 * √2 := by
  have h : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  constructor <;> nlinarith [h]

theorem band_edges_reciprocal : (3 - 2 * √2) * (3 + 2 * √2) = 1 := by
  have h : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  nlinarith [h]

/-- The discriminant of the paper's uniformizing quadratic `Λz² + (Λ − 1)z + 1` (its (C.2)) factors over
the Ramanujan edges of `3 − B₂`. -/
theorem uniformizing_discriminant (Λ : ℝ) :
    (Λ - 1) ^ 2 - 4 * Λ = (Λ - (3 - 2 * √2)) * (Λ - (3 + 2 * √2)) := by
  have h : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  linear_combination 4 * h

/-- The Ramanujan interval `[(√q − 1)², (√q + 1)²]` of the Laplacian `(q + 1) − B_q` is closed under
inversion exactly at `q = 2`. -/
theorem ramanujan_interval_inversion (q : ℝ) (hq : 0 < q) :
    (√q - 1) ^ 2 * (√q + 1) ^ 2 = 1 ↔ q = 2 := by
  have h : (√q : ℝ) ^ 2 = q := sq_sqrt hq.le
  have key : (√q - 1) ^ 2 * (√q + 1) ^ 2 = (q - 1) ^ 2 := by
    have : (√q - 1) ^ 2 * (√q + 1) ^ 2 = ((√q) ^ 2 - 1) ^ 2 := by ring
    rw [this, h]
  rw [key]
  constructor
  · intro hq1
    have h0 : q * (q - 2) = 0 := by nlinarith [hq1]
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 hq.ne'
    · linarith
  · intro hq2; rw [hq2]; norm_num

/-! ## The paper's curve as the Hecke relation -/

/-- `q^s + q^{1−s} = 2√q · cosh((s − ½) log q)`. -/
theorem hecke_eigenvalue_cosh (q s : ℝ) (hq : 0 < q) :
    q ^ s + q ^ (1 - s) = 2 * √q * cosh ((s - 1 / 2) * log q) := by
  have hsqrt : √q = exp (log q / 2) := by
    have h1 : exp (log q / 2) * exp (log q / 2) = q := by
      rw [← exp_add]; ring_nf; exact exp_log hq
    have h2 : 0 ≤ exp (log q / 2) := (exp_pos _).le
    calc √q = √(exp (log q / 2) * exp (log q / 2)) := by rw [h1]
      _ = exp (log q / 2) := sqrt_mul_self h2
  rw [rpow_def_of_pos hq, rpow_def_of_pos hq, cosh_eq, hsqrt]
  have e1 : exp (log q * s) = exp (log q / 2) * exp ((s - 1 / 2) * log q) := by
    rw [← exp_add]; ring_nf
  have e2 : exp (log q * (1 - s)) = exp (log q / 2) * exp (-((s - 1 / 2) * log q)) := by
    rw [← exp_add]; ring_nf
  rw [e1, e2]; ring

/-- The band relation of the paper, `sinh πx = cosh πv` (its (4.14)), is `λ = q^s + q^{1−s}` when
`sinh πx = λ/2√q` and `πv = (s − ½) log q`. -/
theorem band_relation_is_hecke (q s lam : ℝ) (hq : 0 < q) (hlam : lam = q ^ s + q ^ (1 - s)) :
    lam / (2 * √q) = cosh ((s - 1 / 2) * log q) := by
  have hs : (√q : ℝ) ≠ 0 := (sqrt_pos.mpr hq).ne'
  rw [hlam, hecke_eigenvalue_cosh q s hq]
  field_simp

/-- The exchange of the two band sheets, `v ↦ −v`, is the functional equation `s ↦ 1 − s`. -/
theorem sheet_exchange_is_functional_equation (q s : ℝ) :
    ((1 - s) - 1 / 2) * log q = -((s - 1 / 2) * log q) := by ring

/-- The Eisenstein eigenvalue lies past the tip: `((q + 1)/2√q)² = 1 + (q − 1)²/4q`. -/
theorem photon_past_tip (q : ℝ) (hq : 0 < q) :
    ((q + 1) / (2 * √q)) ^ 2 = 1 + (q - 1) ^ 2 / (4 * q) := by
  have h : (√q : ℝ) ^ 2 = q := sq_sqrt hq.le
  have hs : (√q : ℝ) ≠ 0 := (sqrt_pos.mpr hq).ne'
  have hq' : q ≠ 0 := hq.ne'
  rw [div_pow, mul_pow, h]
  field_simp
  ring

/-! ## The two exactly solved central charges -/

/-- At `c = 12` the spectrum `η²(j − 744)` has `196882` Virasoro primaries of dimension two in the
two-sided count and `196883` in the one-sided count: `196884 = 2 + 196882 = 1 + 196883`. -/
theorem virasoro_count_c12 : (196884 : ℕ) = 2 + 196882 ∧ (196884 : ℕ) = 1 + 196883 := by
  constructor <;> norm_num

/-- At `c = 4` the spectrum `E₄/η⁶` has `246 + 2 = 248 = dim E₈` primaries of dimension one. -/
theorem e8_count_c4 : (246 : ℕ) + 2 = 248 ∧ (240 : ℕ) + 6 = 246 := by
  constructor <;> norm_num

/-- The free-fermion line `Δ_n = n + (c − 4)/8` has offset `0` at `c = 4` and `1` at `c = 12`, and
`Δ₁ = (c + 4)/8` is `1` and `2`; both central charges are `4` modulo `8`. -/
theorem free_fermion_line :
    ((4 : ℚ) - 4) / 8 = 0 ∧ ((12 : ℚ) - 4) / 8 = 1 ∧ ((4 : ℚ) + 4) / 8 = 1 ∧ ((12 : ℚ) + 4) / 8 = 2
      ∧ 4 % 8 = 4 ∧ 12 % 8 = 4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- With `c = q + 1` the minimal shell has `r² = 2Δ₁ = (q + 5)/4`; this equals `q` for no integer `q`,
so "shell radius `= √q`" is not the rule that covers both `E₈` and Leech. -/
theorem shell_is_not_sqrt_q (q : ℕ) : 4 * q ≠ q + 5 := by omega

/-! ## Mellin symbols of the derivative functionals -/

/-- The Mellin symbol of `ψ₁ = L₁(4πt)e^{−2πt}`. -/
def symbol1 (z : ℂ) : ℂ := 1 - 2 * z

/-- The Mellin symbol of `ψ₃ = L₃(4πt)e^{−2πt}`:
`∑_j C(3,j)(−2)^j (z)_j/j!`. -/
noncomputable def symbol3 (z : ℂ) : ℂ :=
  1 - 6 * z + 6 * (z * (z + 1)) - 4 / 3 * (z * (z + 1) * (z + 2))

theorem symbol1_odd (z : ℂ) : symbol1 (1 - z) = -symbol1 z := by unfold symbol1; ring

theorem symbol3_odd (z : ℂ) : symbol3 (1 - z) = -symbol3 z := by unfold symbol3; ring

theorem symbol3_factor (z : ℂ) :
    symbol3 z = -(4 / 3) * (z - 1 / 2) * ((z - 1 / 2) ^ 2 + 5 / 4) := by unfold symbol3; ring

/-- Every zero of the cubic symbol lies on `Re z = ½` (the zeros are `½` and `½ ± i√5/2`). -/
theorem symbol3_zeros_on_critical_line (z : ℂ) (hz : symbol3 z = 0) : z.re = 1 / 2 := by
  rw [symbol3_factor] at hz
  have h43 : (-(4 / 3) : ℂ) ≠ 0 := by norm_num
  rcases mul_eq_zero.mp hz with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' h43
    · have := congrArg Complex.re h'
      simp at this
      linarith
  · have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [pow_two] at hre him
    have hprod : (z.re - 1 / 2) * z.im = 0 := by nlinarith [him]
    rcases mul_eq_zero.mp hprod with h1 | h1
    · linarith
    · rw [h1] at hre
      nlinarith [hre, sq_nonneg (z.re - 1 / 2)]

/-! ## Chapter 4 §4.1.4d: the Kerr/CFT values in the paper's variable -/

/-- The paper's variable for an extremal equal-spin Myers–Perry black hole: `b = ρ/2 = πT_i`, and by
closed form (2) of §4.1.4d `2πT_i = n_s · (a/r₀)`. -/
noncomputable def kerrB (ns ratio : ℝ) : ℝ := ns * ratio / 2

/-- Four-dimensional extremal Kerr (`n_s = 1`, `a/r₀ = 1`) sits at `b = ½`: the self-dual point, where
the slope is Hellerman's `6`. -/
theorem kerr_four_dim_self_dual : kerrB 1 1 = 1 / 2 ∧ slope (kerrB 1 1) = 6 := by
  have h : kerrB 1 1 = 1 / 2 := by unfold kerrB; norm_num
  exact ⟨h, by rw [h]; exact slope_hellerman⟩

/-- The cell (`n_s = 3`, `a/r₀ = √5`) sits at `b = 3√5/2`, with `4b² = 45`. -/
theorem cell_b_sq : (kerrB 3 (√5)) ^ 2 = 45 / 4 := by
  have h : (√5 : ℝ) ^ 2 = 5 := sq_sqrt (by norm_num)
  unfold kerrB
  rw [show (3 * √5 / 2) ^ 2 = 9 * (√5) ^ 2 / 4 by ring, h]; norm_num

/-- The Cardy level: with `c_i = 12J/(n_s D)` (closed form (3), `D = (a/r₀)²`) and
`(2πT_i)² = n_s² D` (closed form (2)), `N = (c_i/24)(2πT_i)² = n_s J/2`. -/
theorem cardy_level (ns D J : ℝ) (hns : ns ≠ 0) (hD : D ≠ 0) :
    12 * J / (ns * D) / 24 * (ns ^ 2 * D) = ns * J / 2 := by
  field_simp; ring

/-- The two spin assignments of §4.1.4d: `J_i = 5` gives `c_i = 4`, sum `12`; `J_i = 15` gives `12`, `36`. -/
theorem cell_central_charges :
    (4 / 5 : ℚ) * 5 = 4 ∧ 3 * ((4 / 5 : ℚ) * 5) = 12 ∧ (4 / 5 : ℚ) * 15 = 12
      ∧ 3 * ((4 / 5 : ℚ) * 15) = 36 := by
  norm_num

/-- A holomorphic `(8, 0)` theory is a spinless `c = 4` problem and `(24, 0)` is `c = 12`; `24 = 3·8`. -/
theorem holomorphic_as_spinless :
    ((8 : ℚ) + 0) / 2 = 4 ∧ ((24 : ℚ) + 0) / 2 = 12 ∧ (24 : ℕ) = 3 * 8 := by
  norm_num

/-- The Bekenstein–Hawking entropy per unit `c` of the black hole at the best slope,
`(π/3)ρ* = (2/3) arcsinh 1`: the Cardy exponent `L(x₁*)` at the tip. -/
theorem entropy_at_best_slope : π / 3 * (2 * xStar) = 2 / 3 * arsinh 1 := by
  have hπ : π ≠ 0 := pi_ne_zero
  unfold xStar; field_simp

/-! ## Chapter 13 §13.1.22–§13.1.29: the BTZ banner -/

/-- A scalar of dimension `Δ` has weights `h = h̄ = Δ/2`; radial functions on `ℝ^D` carry lowest weight
`D/4`. The two agree exactly when `D = 2Δ`. -/
theorem banner_dimension (Δ D : ℝ) : Δ / 2 = D / 4 ↔ D = 2 * Δ := by
  constructor <;> intro h <;> linarith

/-- The Breitenlohner–Freedman bound of AdS₃, `(Lm)² = Δ(Δ − 2) = −1`, is `Δ = 1`: the plane `D = 2`
of the paper. -/
theorem bf_bound (Δ : ℝ) : Δ * (Δ - 2) = -1 ↔ Δ = 1 := by
  constructor
  · intro h
    have h2 : (Δ - 1) ^ 2 = 0 := by nlinarith [h]
    have h3 : Δ - 1 = 0 := by
      rcases pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2 with h4
      exact h4
    linarith
  · intro h; rw [h]; norm_num

/-- A field is a probe when its dimension is below the BTZ threshold `(c − 1)/12`: `c > 12Δ + 1`. -/
theorem probe_regime (c Δ : ℝ) : Δ < (c - 1) / 12 ↔ 12 * Δ + 1 < c := by
  constructor <;> intro h <;> linarith

theorem probe_thresholds :
    (12 * 2 + 1 : ℕ) = 25 ∧ (12 * 3 + 1 : ℕ) = 37 ∧ (12 * 4 + 1 : ℕ) = 49 := by norm_num

/-- The linear Mellin symbol in dimension `D`. -/
noncomputable def symbolD1 (D s : ℂ) : ℂ := D / 2 - 2 * s

/-- The quadratic Mellin symbol in dimension `D`:
`C(α+2,2) − 2(α+2)s + 2s(s+1)` with `α = D/2 − 1`. -/
noncomputable def symbolD2 (D s : ℂ) : ℂ := (D / 2 + 1) * (D / 2) / 2 - (D + 2) * s + 2 * (s * (s + 1))

theorem symbolD1_odd (D s : ℂ) : symbolD1 D (D / 2 - s) = -symbolD1 D s := by
  unfold symbolD1; ring

theorem symbolD2_even (D s : ℂ) : symbolD2 D (D / 2 - s) = symbolD2 D s := by
  unfold symbolD2; ring

theorem symbolD2_factor (D s : ℂ) : symbolD2 D s = 2 * (s - D / 4) ^ 2 + D / 4 := by
  unfold symbolD2; ring

/-- In every dimension `D > 0` the zeros of the quadratic symbol lie on the axis `Re s = D/4`
(they are `D/4 ± i√(D/8)`). -/
theorem symbolD2_zeros_on_axis (D : ℝ) (hD : 0 < D) (s : ℂ) (h : symbolD2 (D : ℂ) s = 0) :
    s.re = D / 4 := by
  rw [symbolD2_factor] at h
  set w : ℂ := s - (D : ℂ) / 4 with hw
  have hwre : w.re = s.re - D / 4 := by simp [hw]
  have hwim : w.im = s.im := by simp [hw]
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two] at hre him
  have hprod : w.re * w.im = 0 := by nlinarith [him, mul_comm w.re w.im]
  rcases mul_eq_zero.mp hprod with h1 | h1
  · rw [hwre] at h1; linarith
  · rw [h1] at hre
    nlinarith [hre, sq_nonneg w.re, hD]

/-- The banner's momentum polynomial of §13.1.25 at `Δ = 4` is the one at `Δ = 2` times
`((4 + w²)/8)²`, and its values `9/2` at `w² = 2`, `1521/16` at `w = 3`; `4w² = 8` at `w² = 2`. -/
theorem banner_ladder_step (w : ℝ) : w ^ 2 * (4 + w ^ 2) ^ 2 / 16 = 4 * w ^ 2 * ((4 + w ^ 2) / 8) ^ 2 := by
  ring

theorem banner_values :
    (2 : ℚ) * (4 + 2) ^ 2 / 16 = 9 / 2 ∧ (9 : ℚ) * (4 + 9) ^ 2 / 16 = 1521 / 16 ∧ 4 * (2 : ℚ) = 8 := by
  norm_num

/-- With `Rλ_L = 2πRT` and `T_HP = (d − 1)/2πR` the chaos exponent at the Hawking–Page point is `d − 1`:
`3` in AdS₅, `1` in AdS₃, ratio `3`. -/
theorem hp_chaos_exponent_ratio : ((4 : ℚ) - 1) / (2 - 1) = 3 := by norm_num

/-- The banner's high-frequency phases of §13.1.22, `e^{iπΔ/2} = i^Δ`, at `Δ = 2, 3, 4`: the phase
`i^{D/2}` of the Fourier transform of a chirp in dimension `D = 2Δ`. -/
theorem banner_phases :
    Complex.I ^ 2 = -1 ∧ Complex.I ^ 3 = -Complex.I ∧ Complex.I ^ 4 = 1 := by
  refine ⟨Complex.I_sq, ?_, ?_⟩
  · rw [pow_succ, Complex.I_sq]; ring
  · rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.I_sq]; norm_num

/-! ## The lattices of Chapter 4 §4.4.4 as spectra of the twin problem -/

/-- Determinants of the hexagonal and face-centred cubic Gram matrices: `3` and `4`. -/
theorem lattice_determinants :
    Matrix.det !![(2 : ℤ), -1; -1, 2] = 3 ∧ Matrix.det !![(2 : ℤ), 1, 1; 1, 2, 1; 1, 1, 2] = 4 := by
  constructor
  · rw [Matrix.det_fin_two_of]; norm_num
  · rw [Matrix.det_fin_three]; simp

/-- The rescalings to covolume one of the level-two rungs are both `√2`: `(√2)⁴ = 4 = det D₄` and
`(√2)¹⁶ = 2⁸ = det Λ₁₆`. -/
theorem level_two_rescaling : (√2 : ℝ) ^ 4 = 4 ∧ (√2 : ℝ) ^ 16 = 2 ^ 8 := by
  have h : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  constructor
  · rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h]; norm_num
  · rw [show (16 : ℕ) = 2 * 8 by norm_num, pow_mul, h]

/-- The gaps of the rungs against the line `(c + 4)/8`, in squares: strictly below at
`c = ½, 1, 2, 8, 16`, equal at `c = 4` and `c = 12`. -/
theorem gaps_against_line :
    (1 / 2 : ℚ) < (1 / 2 + 4) / 8 ∧ (1 / 3 : ℚ) < ((1 + 4) / 8) ^ 2 ∧ (1 / 2 : ℚ) < ((2 + 4) / 8) ^ 2
      ∧ ((4 : ℚ) + 4) / 8 = 1 ∧ (2 : ℚ) < ((8 + 4) / 8) ^ 2 ∧ ((12 : ℚ) + 4) / 8 = 2
      ∧ (2 : ℚ) < (16 + 4) / 8 := by
  norm_num

/-- Virasoro against twin at the two exact cases: `248 = 240 + 8` and `196882 = 196560 + 324 − 2`,
with `324 = 24 + C(25, 2)`. -/
theorem virasoro_against_twin :
    (248 : ℕ) = 240 + 8 ∧ (196882 : ℕ) + 2 = 196560 + 324 ∧ (324 : ℕ) = 24 + Nat.choose 25 2 := by
  refine ⟨by norm_num, by norm_num, by decide⟩

/-- The line `Δ_n = n + (c − 4)/8` as norms `2n + (D − 8)/8`: even at `D = 8, 24`, odd at `D = 16, 32`. -/
theorem line_norms :
    ((8 : ℕ) - 8) / 8 = 0 ∧ ((24 : ℕ) - 8) / 8 = 2 ∧ ((16 : ℕ) - 8) / 8 = 1 ∧ ((32 : ℕ) - 8) / 8 = 3 := by
  norm_num

/-! ## The transition: the jitterbug of Chapter 4 §4.3.2 and the Bain path -/

/-- The six axes `(1, ±t, 0)`, `(0, 1, ±t)`, `(±t, 0, 1)` of the jitterbug form a tight frame for every
`t`: the diagonal entries of `∑ v vᵀ` are `2(1 + t²)` and the off-diagonal entries vanish. -/
theorem jitterbug_tight_frame (t : ℝ) :
    (1 * 1 + 1 * 1 + 0 * 0 + 0 * 0 + t * t + (-t) * (-t) = 2 * (1 + t ^ 2))
      ∧ (t * t + (-t) * (-t) + 1 * 1 + 1 * 1 + 0 * 0 + 0 * 0 = 2 * (1 + t ^ 2))
      ∧ (0 * 0 + 0 * 0 + t * t + (-t) * (-t) + 1 * 1 + 1 * 1 = 2 * (1 + t ^ 2))
      ∧ (1 * t + 1 * (-t) + 0 * 1 + 0 * 1 + t * 0 + (-t) * 0 = 0)
      ∧ (1 * 0 + 1 * 0 + 0 * t + 0 * (-t) + t * 1 + (-t) * 1 = 0)
      ∧ (t * 0 + (-t) * 0 + 1 * t + 1 * (-t) + 0 * 1 + 0 * 1 = 0) := by
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- The degree-four moment of the twelve vertices, cleared of its denominator:
`12[(1 + t⁴) − (3/5)(1 + t²)²] = (24/5)(t² + t − 1)(t² − t − 1)`. -/
theorem jitterbug_degree_four (t : ℝ) :
    12 * ((1 + t ^ 4) - 3 / 5 * (1 + t ^ 2) ^ 2) = 24 / 5 * (t ^ 2 + t - 1) * (t ^ 2 - t - 1) := by
  ring

/-- At the icosahedron, `t² = t + 1`, the degree-four moment vanishes. -/
theorem jitterbug_icosahedron (t : ℝ) (h : t ^ 2 - t - 1 = 0) :
    (1 + t ^ 4) - 3 / 5 * (1 + t ^ 2) ^ 2 = 0 := by
  have h2 := jitterbug_degree_four t
  rw [h] at h2
  linarith

/-- At the magic point, `t² = 2`, the two cosines across a coordinate plane are `∓1/3`. -/
theorem jitterbug_magic_cosines (t : ℝ) (h : t ^ 2 = 2) :
    (1 - t ^ 2) / (1 + t ^ 2) = -1 / 3 ∧ (t ^ 2 - 1) / (1 + t ^ 2) = 1 / 3 := by
  rw [h]; constructor <;> norm_num

/-- Eq. (wick-magic-gap) of §4.5.2c as a distance along the jitterbug: with `φ² = φ + 1`,
`φ² − 2 = 1/φ`. -/
theorem wick_magic_gap (φ : ℝ) (h : φ ^ 2 = φ + 1) (hφ : φ ≠ 0) : φ ^ 2 - 2 = 1 / φ := by
  rw [eq_div_iff hφ]
  nlinarith [h]

/-- On the Bain path `S` sends the axis ratio `t` to `√2/t`; the fixed point is `t² = √2`, and the
body-diagonal angles obey `tan θ · tan θ' = √2`. -/
theorem bain_reflection (t : ℝ) (ht : 0 < t) :
    (√2 / t = t ↔ t ^ 2 = √2) ∧ (√2 / t) * (√2 / (√2 / t)) = √2 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  constructor
  · constructor
    · intro h
      have := (div_eq_iff ht.ne').mp h
      nlinarith [this]
    · intro h
      rw [div_eq_iff ht.ne']
      nlinarith [h]
  · field_simp

/-- The gluing counts: `E₈ = D₄ + D₄` with glue (`240 = 24 + 24 + 192`, `192 = 3·64`) and Barnes–Wall
from two `E₈`'s (`4320 = 240·16 + 480`). -/
theorem gluing_counts :
    (240 : ℕ) = 24 + 24 + 192 ∧ (192 : ℕ) = 3 * 64 ∧ (4320 : ℕ) = 240 * 16 + 480
      ∧ (240 : ℕ) * 16 = 3840 := by
  norm_num

/-- The gap of a level-one theta series of weight `c` is at most `⌊c/12⌋ + 1`: `1, 1, 2, 2, 3` at
`c = 4, 8, 12, 16, 24`. -/
theorem modular_gap :
    4 / 12 + 1 = 1 ∧ 8 / 12 + 1 = 1 ∧ 12 / 12 + 1 = 2 ∧ 16 / 12 + 1 = 2 ∧ 24 / 12 + 1 = 3 := by
  norm_num

/-! ## Spin: the turn about `[111]`, the stacking path, the glue sectors, the flips (item (xxxi)(n)) -/

/-- The jitterbug triangle `{(1,t,0), (t,0,1), (0,1,t)}` about `[111]`. With `u(t)` the first vertex
minus the centroid and `u₀ = u(1)`: `u₀ · u = (1+t)/3`, every component of `u₀ × u` is `(t-1)/3`, and
`u` stays normal to `[111]`. So the turn from the cuboctahedron has `tan θ = √3 (t-1)/(t+1)`. -/
theorem jitterbug_turn (t : ℝ) :
    (1 / 3 : ℝ) * ((2 - t) / 3) + (1 / 3) * ((2 * t - 1) / 3) + (-2 / 3) * (-(1 + t) / 3) = (1 + t) / 3
      ∧ (1 / 3 : ℝ) * (-(1 + t) / 3) - (-2 / 3) * ((2 * t - 1) / 3) = (t - 1) / 3
      ∧ (-2 / 3 : ℝ) * ((2 - t) / 3) - (1 / 3) * (-(1 + t) / 3) = (t - 1) / 3
      ∧ (1 / 3 : ℝ) * ((2 * t - 1) / 3) - (1 / 3) * ((2 - t) / 3) = (t - 1) / 3
      ∧ (2 - t) / 3 + (2 * t - 1) / 3 + (-(1 + t) / 3) = 0 := by
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- The turn is odd under `t → 1/t`: the two icosahedra `t = φ`, `1/φ` turn opposite ways. -/
theorem jitterbug_turn_odd (t : ℝ) (ht : 0 < t) :
    (1 / t - 1) / (1 / t + 1) = -((t - 1) / (t + 1)) := by
  have h1 : t + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- At the icosahedron, `(φ - 1)/(φ + 1) = 1/φ³`: the turn about `[111]` has `tan θ = √3/φ³`. -/
theorem jitterbug_turn_golden (φ : ℝ) (hφ : φ ^ 2 = φ + 1) : (φ - 1) * φ ^ 3 = φ + 1 := by
  linear_combination (φ ^ 2 + 1) * hφ

/-- At `t = √2`, `(√2 - 1)/(√2 + 1) = (√2 - 1)²`. -/
theorem jitterbug_turn_sqrt2 : (√2 - 1) / (√2 + 1) = (√2 - 1) ^ 2 := by
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : √2 + 1 ≠ 0 := by positivity
  rw [div_eq_iff h1]
  nlinarith [h]

/-- On the `[111]` stacking path `S` sends `tan ψ` to `2/tan ψ`. It is an involution, its fixed point
is `tan² ψ = 2` (the simple cubic lattice, the magic angle), and FCC (`1/√2`) and BCC (`2√2`) are
exchanged. -/
theorem stacking_path_reflection (x : ℝ) (hx : 0 < x) :
    (2 / x = x ↔ x ^ 2 = 2) ∧ 2 / (2 / x) = x ∧ (1 / √2) * (2 * √2) = 2 ∧ √2 * √2 = 2 := by
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : (0 : ℝ) < √2 := by positivity
  refine ⟨⟨fun hh => ?_, fun hh => ?_⟩, ?_, ?_, h⟩
  · have := (div_eq_iff hx.ne').mp hh
    nlinarith [this]
  · rw [div_eq_iff hx.ne']
    nlinarith [hh]
  · field_simp
  · field_simp

/-- The cube of the normalised gap on the path between BCC and FCC is `(2/3 + s)³/(3s)` with
`s = h²`. It is at least `1`, with equality only at `s = 1/3`, the simple cubic lattice: the lattice
fixed by `S` has the smallest gap on the path. -/
theorem stacking_gap_minimum (s : ℝ) (hs : 0 < s) :
    3 * s ≤ (2 / 3 + s) ^ 3 ∧ ((2 / 3 + s) ^ 3 = 3 * s ↔ s = 1 / 3) := by
  have key : (2 / 3 + s) ^ 3 - 3 * s = (s - 1 / 3) ^ 2 * (s + 8 / 3) := by ring
  have hpos : 0 < s + 8 / 3 := by linarith
  refine ⟨by nlinarith [mul_nonneg (sq_nonneg (s - 1 / 3)) hpos.le], ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h0 : (s - 1 / 3) ^ 2 * (s + 8 / 3) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      linarith
    · linarith
  · subst h
    norm_num

/-- The weights of the glue classes (half the glue norm): `1/2` for `D₄`, `1/3` for the triangular
layer, `2/5` and `3/5` for `A₄`. In each gluing of `E₈` they add to an integer, and the three primes
multiply to the Coxeter number `30`. -/
theorem glue_weights :
    (1 / 2 : ℚ) + 1 / 2 = 1 ∧ 3 * (1 / 3 : ℚ) = 1 ∧ (2 / 5 : ℚ) + 3 / 5 = 1
      ∧ ((4 / 5 : ℚ) / 2 = 2 / 5 ∧ (6 / 5 : ℚ) / 2 = 3 / 5 ∧ (2 / 3 : ℚ) / 2 = 1 / 3)
      ∧ (2 * 3 * 5 : ℕ) = 30 := by
  norm_num

/-- `240` three ways: `D₄ + D₄` (`48 + 192`), four triangular layers with the tetracode (`24 + 216`),
`A₄ + A₄` (`40 + 200`). -/
theorem gluing_counts_three_ways :
    (2 * 24 + 3 * (8 * 8) : ℕ) = 240 ∧ (4 * 6 + 8 * 27 : ℕ) = 240 ∧ (2 * 20 + 4 * (5 * 10) : ℕ) = 240 := by
  norm_num

/-- In `Z/3` the square of a label is `1` unless the label is `0`: the `T` phase `ω^{Σ xᵢ²}` of a word
of stacking labels is `ω^{weight}`. -/
theorem stacking_label_square : ∀ x : ZMod 3, x ^ 2 = if x = 0 then 0 else 1 := by decide

/-- The tetracode `{(a, b, a+b, a+2b)}`: every nonzero word has weight `3`, and any two words are
orthogonal. Weight divisible by `3` is integer spin of the glued lattice. -/
theorem tetracode :
    (∀ a b : ZMod 3, (a ≠ 0 ∨ b ≠ 0) →
        (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) + (if a + b = 0 then 0 else 1)
          + (if a + 2 * b = 0 then 0 else 1) = 3)
      ∧ (∀ a b a' b' : ZMod 3,
        a * a' + b * b' + (a + b) * (a' + b') + (a + 2 * b) * (a' + 2 * b') = 0) := by
  constructor <;> decide

/-- The orders of `SL₂(𝔽_p)`, `p(p² − 1)`, at `p = 2, 3, 5`: `6` (the symmetric group on the three
glue classes of `D₄`), `24` (binary tetrahedral, the stacking labels), `120` (binary icosahedral, the
fivefold classes). -/
theorem sector_group_orders :
    (2 * (2 ^ 2 - 1) : ℕ) = 6 ∧ (3 * (3 ^ 2 - 1) : ℕ) = 24 ∧ (5 * (5 ^ 2 - 1) : ℕ) = 120 := by
  norm_num

/-- The `S` matrix of the three even fivefold classes is `-M/√5` with
`M = [[1,2,2],[1,a,b],[1,b,a]]`, `a = φ - 1 = 1/φ`, `b = -φ`. These are the entries of `M² = 5`. -/
theorem golden_S_matrix (φ : ℝ) (hφ : φ ^ 2 = φ + 1) :
    (1 : ℝ) + 2 + 2 = 5 ∧ 2 + 2 * (φ - 1) + 2 * (-φ) = 0 ∧ 1 + (φ - 1) + (-φ) = 0
      ∧ 2 + (φ - 1) ^ 2 + (-φ) ^ 2 = 5 ∧ 2 + 2 * ((φ - 1) * (-φ)) = 0 ∧ (φ - 1) * φ = 1 := by
  refine ⟨by norm_num, by ring, by ring, ?_, ?_, ?_⟩
  · linear_combination 2 * hφ
  · linear_combination (-2) * hφ
  · linear_combination hφ

/-- The hop of `B₂(167)` on the sector odd under Frobenius, in the basis `(a − a', b − b')`, is
`(x, y) ↦ (y, x − y)`: the `−y` is the edge `b — b'` read through the flip. Hopping twice and hopping
once add to the identity, `B² + B = 1`. -/
theorem frobenius_odd_hop (x y : ℤ) : (x - y) + y = x ∧ (y - (x - y)) + (x - y) = y := by
  constructor <;> ring

/-- Its eigenvectors: `(φ, 1)` with eigenvalue `1/φ = φ − 1` and `(1 − φ, 1)` with eigenvalue `−φ`.
The amplitude on the outer pair is `φ`, resp. `−1/φ`, times that on the inner pair. -/
theorem frobenius_odd_eigenvectors (φ : ℝ) (hφ : φ ^ 2 = φ + 1) :
    ((1 : ℝ) = (φ - 1) * φ ∧ φ - 1 = (φ - 1) * 1)
      ∧ ((1 : ℝ) = (-φ) * (1 - φ) ∧ (1 - φ) - 1 = (-φ) * 1) := by
  refine ⟨⟨?_, by ring⟩, ⟨?_, by ring⟩⟩
  · linear_combination (-1 : ℝ) * hφ
  · linear_combination (-1 : ℝ) * hφ

/-- Without the edge joining a cell to its Frobenius conjugate the hop is `(x, y) ↦ (y, x)`, which
squares to the identity: eigenvalues `±1`, no `φ`. -/
theorem no_conjugate_edge_no_phi (x y : ℤ) :
    (fun v : ℤ × ℤ => (v.2, v.1)) ((fun v : ℤ × ℤ => (v.2, v.1)) (x, y)) = (x, y) := rfl

/-- A flip `x ↦ s − x` exchanges the two roots of `x² − s x + p`: it equals `x ↦ p/x` on a root and
sends a root to a root. Kerr: `s = 2M`, `p = a²`. Hecke at `q`: `s = λ`, `p = q`. The golden pair:
`s = −1`, `p = −1`. -/
theorem flip_is_root_exchange (s p x : ℝ) (hx : x ≠ 0) (h : x ^ 2 - s * x + p = 0) :
    s - x = p / x ∧ (s - x) ^ 2 - s * (s - x) + p = 0 := by
  constructor
  · rw [eq_div_iff hx]
    linarith [h]
  · have : (s - x) ^ 2 - s * (s - x) + p = x ^ 2 - s * x + p := by ring
    rw [this]
    exact h

/-- The rung-3 Kerr hole `r₊ = 1`, `r₋ = 1/2` is half the Hecke quadratic `x² − 3x + 2` of the
eigenvalue `3 = q + 1` at `q = 2`; and the golden flip `λ ↦ −1 − λ` exchanges `φ − 1` and `−φ`. -/
theorem three_flips (φ : ℝ) (hφ : φ ^ 2 = φ + 1) :
    ((3 / 2 : ℝ) - 1 = 1 / 2 ∧ (1 : ℝ) * (1 / 2) = 1 / 2 ∧ (2 * (1 : ℝ)) ^ 2 - 3 * (2 * 1) + 2 = 0
        ∧ (2 * (1 / 2 : ℝ)) ^ 2 - 3 * (2 * (1 / 2)) + 2 = 0)
      ∧ (-1 - (φ - 1) = -φ ∧ (φ - 1) ^ 2 + (φ - 1) - 1 = 0 ∧ (-φ) ^ 2 + (-φ) - 1 = 0) := by
  refine ⟨by norm_num, by ring, ?_, ?_⟩
  · linear_combination hφ
  · linear_combination hφ

/-- FCC shells at `r = √n` under the flip `r ↦ 3/2 − r`: shell 1 to `1/2`, shell 4 to `−1/2`
(so `12 + 12 = 24` points on the inner horizon), shell 2 to `(√2 − 1)²/2`, the spectral gap
`(√q − 1)²` over `q`. -/
theorem fcc_shells_flip :
    (3 / 2 : ℝ) - 1 = 1 / 2 ∧ (3 / 2 : ℝ) - 2 = -(1 / 2) ∧ (3 / 2 : ℝ) - √2 = (√2 - 1) ^ 2 / 2
      ∧ (12 + 12 : ℕ) = 24 := by
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨by norm_num, by norm_num, by nlinarith [h], by norm_num⟩

/-- The horizon angular velocity of the rung-3 hole: `a = 1/√2`, `a/(r₊² + a²) = 2/(3√2)`. -/
theorem kerr_rung_three_omega : (1 / √2) / (1 ^ 2 + (1 / √2) ^ 2) = 2 / (3 * √2) := by
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : (0 : ℝ) < √2 := by positivity
  have h3 : (1 / √2) ^ 2 = 1 / 2 := by
    field_simp
    nlinarith [h]
  rw [h3]
  field_simp
  ring

/-- The `T` phase of a whole rung is `e^{−2πi c/24}`: a cube root of unity at `8`, the other at `16`,
and `1` at `24`. -/
theorem rung_T_phase : (8 : ℚ) / 24 = 1 / 3 ∧ (16 : ℚ) / 24 = 2 / 3 ∧ (24 : ℚ) / 24 = 1 := by
  norm_num

/-- Where the two ergosurfaces touch. The surfaces `r = M ± √(M² − a² c²)` (`c = cos θ`) add to `2M`,
so the flip exchanges them; where `a c = M` the square root vanishes and both are at `r = M`. With
`M = λ/2`, `a = √q` the condition is `λ = 2√q · c`: the touching angle is the spectral angle of the
Hecke eigenvalue. -/
theorem ergo_touch (M a c s : ℝ) (h : a * c = M) :
    (M + s) + (M - s) = 2 * M ∧ M ^ 2 - a ^ 2 * c ^ 2 = 0 := by
  subst h
  constructor <;> ring

/-- For the eigenvalue `3 = q + 1` at `q = 2` the angle is imaginary, `i·½ log 2`:
`cosh = (√2 + 1/√2)/2 = 3/(2√2)` and `2√2 · cosh = 3`. -/
theorem eisenstein_touch_angle :
    (√2 + 1 / √2) / 2 = 3 / (2 * √2) ∧ 2 * √2 * ((√2 + 1 / √2) / 2) = 3 := by
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : (0 : ℝ) < √2 := by positivity
  constructor
  · field_simp
    nlinarith [h]
  · field_simp
    nlinarith [h]

/-- A two-pair odd sector has hop `[[-c₁, x], [x, -c₂]]`, with `cᵢ` the number of edges joining a
moved cell to its own conjugate and `x` the signed coupling of the pairs. Its characteristic
polynomial is `λ² + (c₁ + c₂) λ + (c₁ c₂ − x²)`; it is the golden `λ² + λ − 1` when there is exactly
one conjugate edge and `x = ±1`. -/
theorem two_pair_odd_sector (c₁ c₂ x l : ℤ) :
    (l + c₁) * (l + c₂) - x ^ 2 = l ^ 2 + (c₁ + c₂) * l + (c₁ * c₂ - x ^ 2)
      ∧ (c₁ = 0 → c₂ = 1 → x ^ 2 = 1 → (l + c₁) * (l + c₂) - x ^ 2 = l ^ 2 + l - 1) := by
  refine ⟨by ring, fun h1 h2 h3 => ?_⟩
  subst h1 h2
  linear_combination (-1 : ℤ) * h3

/-- The census of the odd sector at five levels: cells = fixed + 2·pairs, and the trace of the hop on
the odd sector is `(Tr B₂ − h(ℚ(√−2p))/2)/2`: `−5, −1, −2, −2, −5` at `163, 167, 197, 263, 349`. -/
theorem odd_sector_census :
    ((14 : ℤ) = 2 + 2 * 6 ∧ (15 : ℤ) = 11 + 2 * 2 ∧ (17 : ℤ) = 5 + 2 * 6 ∧ (23 : ℤ) = 13 + 2 * 5
        ∧ (29 : ℤ) = 7 + 2 * 11)
      ∧ (((1 : ℤ) - 22 / 2) / 2 = -5 ∧ ((4 : ℤ) - 12 / 2) / 2 = -1 ∧ ((1 : ℤ) - 10 / 2) / 2 = -2
        ∧ ((2 : ℤ) - 12 / 2) / 2 = -2 ∧ ((3 : ℤ) - 26 / 2) / 2 = -5) := by
  norm_num

/-- The Hecke ladder of the golden form at level 167, with `a = a₂` a root of `x² + x − 1`:
`a₃ = −1 − a` (the flip of `a₂`, again a root), `a₅ = −1`, `a₇ = a − 2`, `a₁₁ = 0`, `a₁₃ = −3 − a`.
The quark transition `a₃ − a₂` squares to `5`; the step `3 → 5` is `a` itself; the norms of the steps
`5 → 7`, `7 → 11`, `11 → 13` are `1`, `5`, `5`. -/
theorem golden_hecke_ladder (a : ℝ) (ha : a ^ 2 + a - 1 = 0) :
    (-1 - a) ^ 2 + (-1 - a) - 1 = 0 ∧ ((-1 - a) - a) ^ 2 = 5 ∧ (-1 : ℝ) - (-1 - a) = a
      ∧ ((a - 2) - (-1)) * (((-1 - a) - 2) - (-1)) = 1
      ∧ (0 - (a - 2)) * (0 - ((-1 - a) - 2)) = 5
      ∧ ((-3 - a) - 0) * ((-3 - (-1 - a)) - 0) = 5 := by
  refine ⟨?_, ?_, by ring, ?_, ?_, ?_⟩
  · linear_combination ha
  · linear_combination 4 * ha
  · linear_combination (-1 : ℝ) * ha
  · linear_combination (-1 : ℝ) * ha
  · linear_combination (-1 : ℝ) * ha

/-- The traces of the golden form's `a_q` at `q = 2, 3, 5, 7, 11, 13` as class-number counts:
`(Tr B_q − ½ Σ h)/2` with `Tr B_q = 4, 6, 8, 14, 12, 18` and class sums `12, 16, 6+18, 48, 24, 14+42`. -/
theorem golden_trace_class_numbers :
    ((4 : ℤ) - 12 / 2) / 2 = -1 ∧ ((6 : ℤ) - 16 / 2) / 2 = -1 ∧ ((8 : ℤ) - (6 + 18) / 2) / 2 = -2
      ∧ ((14 : ℤ) - 48 / 2) / 2 = -5 ∧ ((12 : ℤ) - 24 / 2) / 2 = 0
      ∧ ((18 : ℤ) - (14 + 42) / 2) / 2 = -5 := by
  norm_num

/-! ## The gap, the touching and the partial flip on the Kerr hole of a rung (2026-11-16)

The statements below complete, on the thesis side, what `rh-lean` and `ym_gap` already have:
`RH.Bootstrap.Kerr.euler_term_kerr` (the term of a prime is `(r₋ − a cos θ)/(M − a cos θ)` with `M = (p+1)/4`,
`a = √p/2`), `RH.Bootstrap.StepThree.rung_touch`, `euler_pole_at_touch`, `touch_is_photon`, `kerr_flip_term`, and
`YangMills.HorizonFlip.flip_ergoP`, `flip_ergoM`, `ergoP_pole`, `ergoM_pole`. -/

/-- **Deligne's gap is the distance from extremality.** For the Kerr hole of the rung of `q`, `M = (q+1)/4` and
`a = √q/2`: the Perron value is `4M`, the Ramanujan edge is `4a`, so the gap `(√q − 1)²` is `4(M − a)` and the
other edge `(√q + 1)²` is `4(M + a)`; `M² − a² = ((q−1)/4)²`, so the horizons are `q/2` and `1/2`. -/
theorem deligne_gap_is_extremality (q : ℝ) (hq : 0 ≤ q) :
    (√q - 1) ^ 2 = 4 * ((q + 1) / 4 - √q / 2) ∧ (√q + 1) ^ 2 = 4 * ((q + 1) / 4 + √q / 2)
      ∧ ((q + 1) / 4) ^ 2 - (√q / 2) ^ 2 = ((q - 1) / 4) ^ 2
      ∧ (q + 1) / 4 + (q - 1) / 4 = q / 2 ∧ (q + 1) / 4 - (q - 1) / 4 = 1 / 2 := by
  have h2 : √q ^ 2 = q := Real.sq_sqrt hq
  refine ⟨?_, ?_, ?_, by ring, by ring⟩
  · linear_combination h2
  · linear_combination h2
  · linear_combination (-1 / 4 : ℝ) * h2

/-- The gap is positive exactly because the two horizons are distinct: `4(M − a) > 0` for `q > 1`, and it closes
as `q → 1`, where `r₊ = r₋`. -/
theorem gap_pos_iff_horizons_distinct (q : ℝ) (hq : 0 ≤ q) :
    (0 < (√q - 1) ^ 2 ↔ q ≠ 1) ∧ (q / 2 = 1 / 2 ↔ q = 1) := by
  have h2 : √q ^ 2 = q := Real.sq_sqrt hq
  constructor
  · constructor
    · intro h hq1
      subst hq1
      simp at h
    · intro hne
      have : √q - 1 ≠ 0 := by
        intro h0
        apply hne
        have : √q = 1 := by linarith
        rw [← h2, this]; norm_num
      positivity
  · constructor <;> intro h <;> linarith

/-- **The partial flip of a prime's term.** With `P = (M − r₋)/(M − ρ)` (the Poisson kernel of the term,
`(r₋ − ρ)/(M − ρ) = 1 − P`), the radius moved a fraction `t` of the way from `r₋` to `r₊ = 2M − r₋` gives the
term `1 − (1 − 2t) P`: the term itself at `t = 0`, the flipped term `1 + P` at `t = 1`. -/
theorem partial_flip_term (M rm ρ t : ℝ) (hρ : M - ρ ≠ 0) :
    ((rm + 2 * t * (M - rm)) - ρ) / (M - ρ) = 1 - (1 - 2 * t) * ((M - rm) / (M - ρ)) := by
  field_simp
  ring

/-- **At the half flip the prime's mode is gone**: the term is the constant `1`, whatever the angle. -/
theorem half_flip_term (M rm ρ : ℝ) (hρ : M - ρ ≠ 0) :
    ((rm + 2 * (1 / 2) * (M - rm)) - ρ) / (M - ρ) = 1 := by
  have h : rm + 2 * (1 / 2) * (M - rm) - ρ = M - ρ := by ring
  rw [h, div_self hρ]

/-- **At the half flip the two ergosurfaces coincide.** Under `r ↦ (1 − 2t) r + 2tM` the surfaces `M ± s`
go to `M ± (1 − 2t) s`; at `t = 1/2` both are `r = M`, at every angle and every rung. -/
theorem half_flip_ergosurfaces (M s t : ℝ) :
    (1 - 2 * t) * (M + s) + 2 * t * M = M + (1 - 2 * t) * s
      ∧ (1 - 2 * t) * (M - s) + 2 * t * M = M - (1 - 2 * t) * s
      ∧ (1 - 2 * (1 / 2 : ℝ)) * (M + s) + 2 * (1 / 2) * M = M
      ∧ (1 - 2 * (1 / 2 : ℝ)) * (M - s) + 2 * (1 / 2) * M = M := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **The touching angle is the spectral angle**, for the rung of `q`: with `M = (q+1)/4`, `a = √q/2`, the
condition `a · c = M` on `c = cos θ` is `2√q · c = q + 1`, and for a Hecke value `λ = 2√q · c` in general
`M_λ = λ/4`: the surfaces of the hole with mass `λ/4` touch at the angle with `cos θ = λ/(2√q)`. -/
theorem touching_is_spectral_angle (q c lam : ℝ) :
    (√q / 2 * c = (q + 1) / 4 ↔ 2 * √q * c = q + 1) ∧ (√q / 2 * c = lam / 4 ↔ lam = 2 * √q * c) := by
  constructor <;> constructor <;> intro h <;> linarith

/-- **The lattice letter is a flip fraction.** In `ym_gap/YMGap/LatticeLetter.lean` the letter of a link is
`letter β = 1 − ⟨price⟩_β ∈ [−1, 1]`, the eigenvalue of the one-link kinetic step relative to the vacuum, and by
`YangMills.plaquette_decay` a plaquette decays by `letter^{4t}` in `t` time steps. With `t₀ = ⟨price⟩/2 = (1 − r)/2`
the letter `r` is `1 − 2t₀`: the coefficient of the partial flip (`partial_flip_term` with `P = 1`). The half
flip `t₀ = 1/2` is `r = 0` (the mode is gone in one step), and the mode decays, `|r| < 1`, exactly when the flip
is partial, `0 < t₀ < 1`. -/
theorem letter_flip_fraction (r : ℝ) (h : -1 ≤ r ∧ r ≤ 1) :
    (0 ≤ (1 - r) / 2 ∧ (1 - r) / 2 ≤ 1) ∧ r = 1 - 2 * ((1 - r) / 2)
      ∧ (r = 0 ↔ (1 - r) / 2 = 1 / 2) ∧ (|r| < 1 ↔ 0 < (1 - r) / 2 ∧ (1 - r) / 2 < 1) := by
  refine ⟨⟨by linarith [h.2], by linarith [h.1]⟩, by ring, ⟨fun h0 => by rw [h0]; norm_num, fun h0 => by linarith⟩, ?_⟩
  rw [abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- A partial flip gives decay at every step: if `|r| < 1` then `|r|^{4t} < 1` for `t ≥ 1`, and the rate per
step, `−4 log |r|`, is positive when `r ≠ 0`. -/
theorem partial_flip_decays (r : ℝ) (hr : |r| < 1) (t : ℕ) (ht : 1 ≤ t) :
    |r| ^ (4 * t) < 1 ∧ (r ≠ 0 → 0 < -(4 * Real.log |r|)) := by
  constructor
  · exact pow_lt_one₀ (abs_nonneg r) hr (by omega)
  · intro h0
    have hpos : 0 < |r| := abs_pos.mpr h0
    have := Real.log_neg hpos hr
    linarith

/-! ## The letter through the potential (2026-11-16)

The transfer step of the Wilson theory is `T = D K D`: the kinetic step `K` (a product over links; relative to
its vacuum it is the projection on the constants plus a part contracted by the largest nontrivial letter `ℓ`)
between two copies of the multiplication `D = e^{−V/2}` by the spatial potential, `0 ≤ V`. -/

/-- **The letter survives the potential as an absolute bound.** Let `K` lie between the projection on a vector
`e` and that projection plus `ℓ` times the rest, and let `D` be a symmetric contraction. Then on every `f`
with `D f ⟂ e` the form of `T = D K D` is at most `ℓ ‖f‖²`, whatever `D` is; and on `e` itself it is at least
`⟪D e, e⟫²`. So the second eigenvalue of the transfer step is at most `ℓ` in every volume and for every
potential; what the potential changes is the top eigenvalue, bounded below only by `⟪D e, e⟫²`. -/
theorem letter_through_potential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K D : E →L[ℝ] E) (e : E) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hD_sa : ∀ u v, inner ℝ (D u) v = inner ℝ u (D v))
    (hD_le : ∀ v, ‖D v‖ ≤ ‖v‖)
    (hK_up : ∀ v, inner ℝ v (K v) ≤ (inner ℝ v e) ^ 2 + ℓ * (‖v‖ ^ 2 - (inner ℝ v e) ^ 2))
    (hK_lo : ∀ v, (inner ℝ v e) ^ 2 ≤ inner ℝ v (K v)) :
    (∀ f, inner ℝ (D f) e = 0 → inner ℝ f (D (K (D f))) ≤ ℓ * ‖f‖ ^ 2)
      ∧ (inner ℝ (D e) e) ^ 2 ≤ inner ℝ e (D (K (D e))) := by
  constructor
  · intro f hf
    have h1 : inner ℝ f (D (K (D f))) = inner ℝ (D f) (K (D f)) := (hD_sa f (K (D f))).symm
    have h2 := hK_up (D f)
    rw [hf] at h2
    have h3 : ‖D f‖ ^ 2 ≤ ‖f‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hD_le f) 2
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left h3 hℓ]
  · have h1 : inner ℝ e (D (K (D e))) = inner ℝ (D e) (K (D e)) := (hD_sa e (K (D e))).symm
    rw [h1]
    exact hK_lo (D e)

end Framework.Substrate.SpinlessBootstrap
