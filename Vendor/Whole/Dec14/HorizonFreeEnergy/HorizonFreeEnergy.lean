import Vendor.Whole.Dec14.HorizonHecke.HorizonHecke
import Vendor.Whole.Dec14.KerrCFT.KerrCFT

/-!
# The black hole's off-shell free energy, the thesis's horizon variable, and the Hecke factor

`RH.HorizonHecke` puts the Schwarzschild hole of `AdS_{d+1}` (`d > 2`, horizon radius `r₊ = ρR`) on the Hecke factor of
degree `q = d/(d − 2)` (`degree`) at eigenvalue `λ = 4πRT/(d − 2)` (`hecke`): `1 − λρ + qρ² = 0`. This module adds five
things, each stated in `hecke` terms; the physical reading is in the docstrings only.

**1. The off-shell free energy** (`offShell`). Held at temperature `λ` with the horizon radius free,

  `F(ρ; λ) = (ρ^(d−2) + ρ^d)/(d − 2) − λρ^(d−1)/(d − 1)`  (real powers, `ρ > 0`).

* `hasDerivAt_offShell`: `dF/dρ = ρ^(d−3)(1 − λρ + qρ²)`: its slope is the Hecke factor; `deriv_offShell_eq_zero_iff`:
  the stationary points with `ρ > 0` are exactly the horizons, `hecke d ρ = λ`.
* `offShell_hecke`: on the horizon `F = freeEnergy/((d − 1)(d − 2))`, exactly (the reader's normalisation is right).
* `offShell_mass_sub_heat_entropy`: `(d − 1)(d − 2)F = (d − 1)(ρ^d + ρ^(d−2)) − 4πRT·ρ^(d−1)`, which is `M − TS` with
  `M ∝ (d − 1)(ρ^d + ρ^(d−2))`, `S ∝ 4πρ^(d−1)` (the reading).
* `offShell_photon`: at the photon `λ = q + 1`, `F = ρ^(d−2)(1 − ρ)²/(d − 2)`, a perfect square, `≥ 0`, with its double
  zero at Hawking–Page `ρ = 1` (`offShell_photon_eq_zero_iff`, `hasDerivAt_offShell_photon_one`).
* `hasDerivAt_offShell_edge`: at the Ramanujan edge `λ = 2√q`, `dF/dρ = ρ^(d−3)(1 − √q ρ)² ≥ 0`;
  `offShell_monotoneOn`: for every `λ ≤ 2√q`, `F` is monotone on `ρ > 0` (below `T_min` only thermal AdS is stationary).
* `offShell_ads5`, `offShell_ads5_photon`: at `d = 4`, `(3/2)F = ¾ρ² − (λ/2)ρ³ + ¾ρ⁴`, `= ¾[ρ(1 − ρ)]²` at `λ = 3`
  (thesis Ch 12 §12.4.1d, l.2730–2737).

**2. The thesis's horizon variable** (Ch 6 §6.1.3, l.271–316; thesis Lean `hp_mode_factor_in_horizon_variable`). The
hopping `u = 1/λ` at the horizon `ρ` is `u = ρ/(1 + qρ²)` (`inv_hecke`; at `q = 2`, `u = t/(1 + 2t²)`, `1/u = 2t + 1/t`:
`hecke_ads5`, `inv_hecke_ads5`). Each mode factor is `1 − λ/hecke = (1 − λρ + qρ²)/(1 + qρ²)` (`mode_factor`). For a
square matrix `B` of size `n`: `det(1 − uB) = (1 + qρ²)^(−n) det(1 − ρB + qρ²)` (`det_horizon_variable`, by
`Matrix.det_smul`), `det(1 − ρB + qρ²) = ρⁿ·χ_B(λ)` (`det_pencil_eq_charpoly`), and when `χ_B` splits it is the product
of the horizon polynomials `1 − λ_aρ + qρ²` of the eigenvalues (`det_pencil_eq_prod`).

**3. The Wilson fermion is the horizon equation** (Ch 10 l.1329–1357, l.2440–2470).
* `critical_hopping`: `κ_c = 1/hecke d 1 = (d − 2)/(2(d − 1))`, the photon's cost; `wilson_split`:
  `1 − uB = (1 − cu)·1 + u(c·1 − B)`.
* `wilsonMass_horizon`, `wilsonMass_heat`: the Wilson mass `½(κ⁻¹ − κ_c⁻¹)` at `κ = 1/hecke d ρ` is
  `½(hecke d ρ − hecke d 1) = 4πR(T − T_HP)/(2(d − 2))`; at `q = 2` it is `½(x − 3)` (`wilsonMass_ads5`).
* `wilsonMass_eq_zero_iff`: massless exactly at the two Hawking–Page holes `ρ = 1`, `ρ = 1/q`; `wilsonMass_pos_iff`:
  positive exactly above `T_HP`; `hecke_factor_split`, `transfer_massless`: the transfer is `(1 − qρz)(1 − z/ρ)`, the
  Eisenstein factor `(1 − z)(1 − qz)` when massless.
* The companion transfer `T = [[λ, −q], [1, 0]]` keeps `M = [[1, −λ/2], [−λ/2, q]]` up to `q` (`transfer_form_invariant`);
  `det M = q − λ²/4` (`det_transferForm`), positive iff `|λ| < 2√q` (`det_transferForm_pos_iff`), and then `M` is positive
  definite (`transferForm_pos`) and `T` has no real eigenvalue (`transfer_no_real_eigen`). On every horizon
  `det M = −((qρ − 1/ρ)/2)² ≤ 0` (`det_transferForm_hecke`), zero only at `ρ = 1/√q`, `T_min`
  (`det_transferForm_hecke_eq_zero_iff`); there `T` has the real eigenvectors `(qρ, 1)`, `(1/ρ, 1)`
  (`transfer_eigen_horizon`), eigenvalues `q` and `1` at Hawking–Page (`transfer_eigen_hawkingPage`).

**4. The AdS radii are the reciprocals of the Kerr/CFT Frobenius pair.** With `α, β = √q·2π(T_L ± T_R)` on the Kerr hole
`(λ/4, √q/2)` of `RH.KerrCFT` and `λ² ≥ 4q`: `1 − λρ + qρ² = (1 − ρα)(1 − ρβ)` (`horizon_factor_frobenius`), so
`hecke d ρ = λ ↔ ρβ = 1 ∨ ρα = 1` (`hecke_eq_iff_frobenius`); for `λ > 0`, `0 < β ≤ √q ≤ α` (`frob_order`), so the large
hole is `1/β` and the small `1/α` (`large_small_holes`). The rapidities agree: on the horizon `ρ`,
`2π(T_L, T_R) = (cosh χ, |sinh χ|)` with `χ = η + log ρ`, the rapidity of `RH.HorizonHecke.hecke_cosh`
(`twoPi_temps_horizon`); `χ ≥ 0` exactly on the large hole (`horizon_rapidity_nonneg_iff`, `large_hole_temps`) and the
small hole carries `−χ` (`exchange_rapidity`). `d − 1 = coth η` (`coth_rapidity_degree`), so at the photon
`T_R/T_L = 1/(d − 1)` (`photon_temp_ratio_dim`).

**5. Five-dimensional two-spin Myers–Perry.** In `x = r²` the horizon function `(x + a²)(x + b²) − μx` (`mp5`) is the
Hecke-type quadratic `x² − (μ − a² − b²)x + (ab)²`, "q" `= (ab)²` (`mp5_eq_hecke`), with discriminant
`(μ − (a + b)²)(μ − (a − b)²)` (`mp5_disc`). Its "Ramanujan bound" `μ − a² − b² ≥ 2√((ab)²)` is the extremality bound
`μ ≥ (|a| + |b|)²` (`ramanujan_iff_extremal`); exactly then both roots are real and nonnegative (`mp5_real_horizons_iff`),
and, when `ab ≠ 0`, a horizon `x > 0` exists (`mp5_pos_root_iff`). At extremality the two horizons meet at
`x = |a||b|` (`mp5_extremal`). The tree had no two-spin definition (`Vendor/Dec12/MyersPerry.lean` counts rotation planes;
`RH.KerrComplexTime.myersPerry_at_most_one_horizon` is one spin), so `mp5` is defined here.

Sources: new-physics `thesis_final` Chapter 12 §12.4.1d (l.2724–2740), Chapter 6 §6.1.3 (l.271–316), Chapter 10
(l.1329–1357, l.2440–2470) and `lean/Framework/Substrate/HagedornGibbsBias.lean` (`hp_mode_factor_in_horizon_variable`,
`wilson_temporal_transfer_is_horizon_equation`, `wilson_transfer_invariant_form`), there polynomial identities at `q = 2`;
the readers' Sage checks (`dig2/blackholes/checks.py` §2, §4, `checks2.py`). The Myers–Perry horizon function
`(r² + a²)(r² + b²) − μr²` (Myers–Perry 1986) and the Castro–Maloney–Strominger temperatures are cited; they are
definitions here.
-/

set_option autoImplicit false

namespace RH.HorizonFreeEnergy

open Real RH.BoostRotation RH.HorizonHecke RH.KerrCFT
open scoped Matrix

/-! ## 1. The off-shell free energy -/

/-- The off-shell free energy of the hole held at temperature `λ` with horizon radius `ρ` free, up to the positive factor
`(d − 1)(d − 2)` (see `offShell_mass_sub_heat_entropy`): `F(ρ; λ) = (ρ^(d−2) + ρ^d)/(d − 2) − λρ^(d−1)/(d − 1)`. -/
noncomputable def offShell (d lam ρ : ℝ) : ℝ := (ρ ^ (d - 2) + ρ ^ d) / (d - 2) - lam * ρ ^ (d - 1) / (d - 1)

section

variable {d : ℝ}

/-- The Hecke factor at any `λ` against the horizon's: `1 − λρ + qρ² = (hecke d ρ − λ)ρ`. -/
theorem factor_eq (hd : 2 < d) {ρ : ℝ} (hρ : ρ ≠ 0) (lam : ℝ) :
    1 - lam * ρ + degree d * ρ ^ 2 = (hecke d ρ - lam) * ρ := by
  have := horizon_is_hecke_factor hd hρ
  linear_combination this

/-- **The slope of the off-shell free energy is the Hecke factor**: `dF/dρ = ρ^(d−3)(1 − λρ + qρ²)`. -/
theorem hasDerivAt_offShell (hd : 2 < d) (lam : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (offShell d lam) (ρ ^ (d - 3) * (1 - lam * ρ + degree d * ρ ^ 2)) ρ := by
  have h2 : d - 2 ≠ 0 := by linarith
  have h1 : d - 1 ≠ 0 := by linarith
  have hA := hasDerivAt_rpow_const (x := ρ) (p := d - 2) (Or.inl hρ.ne')
  have hB := hasDerivAt_rpow_const (x := ρ) (p := d) (Or.inl hρ.ne')
  have hC := hasDerivAt_rpow_const (x := ρ) (p := d - 1) (Or.inl hρ.ne')
  have H := ((hA.add hB).div_const (d - 2)).sub ((hC.const_mul lam).div_const (d - 1))
  have e1 : ρ ^ (d - 2 - 1) = ρ ^ (d - 3) := by congr 1; ring
  have e2 : ρ ^ (d - 1) = ρ ^ (d - 3) * ρ ^ 2 := by
    rw [← rpow_two, ← rpow_add hρ]; congr 1; ring
  have e3 : ρ ^ (d - 1 - 1) = ρ ^ (d - 3) * ρ := by
    rw [← rpow_add_one hρ.ne']; congr 1; ring
  rw [e1, e2, e3] at H
  show HasDerivAt (fun x => (x ^ (d - 2) + x ^ d) / (d - 2) - lam * x ^ (d - 1) / (d - 1)) _ ρ
  refine H.congr_deriv ?_
  unfold degree
  field_simp
  ring

/-- **The stationary points with `ρ > 0` are exactly the horizons**: `F'(ρ) = 0 ↔ hecke d ρ = λ`. -/
theorem deriv_offShell_eq_zero_iff (hd : 2 < d) {lam ρ : ℝ} (hρ : 0 < ρ) :
    deriv (offShell d lam) ρ = 0 ↔ hecke d ρ = lam := by
  have h1 : ρ ^ (d - 3) ≠ 0 := (rpow_pos_of_pos hρ _).ne'
  rw [(hasDerivAt_offShell hd lam hρ).deriv, factor_eq hd hρ.ne', mul_eq_zero, mul_eq_zero, sub_eq_zero]
  simp [h1, hρ.ne']

theorem rpow_eq_mul_sq {ρ : ℝ} (hρ : 0 < ρ) (d : ℝ) : ρ ^ d = ρ ^ (d - 2) * ρ ^ 2 := by
  rw [← rpow_two, ← rpow_add hρ]; congr 1; ring

theorem rpow_sub_one_eq {ρ : ℝ} (hρ : 0 < ρ) (d : ℝ) : ρ ^ (d - 1) = ρ ^ (d - 2) * ρ := by
  rw [← rpow_add_one hρ.ne']; congr 1; ring

/-- **On the horizon the off-shell free energy is the free energy**: `F(ρ; hecke d ρ) = ρ^(d−2)(1 − ρ²)/((d − 1)(d − 2))`. -/
theorem offShell_hecke (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    offShell d (hecke d ρ) ρ = freeEnergy d ρ / ((d - 1) * (d - 2)) := by
  have h2 : d - 2 ≠ 0 := by linarith
  have h1 : d - 1 ≠ 0 := by linarith
  unfold offShell freeEnergy
  rw [hecke_eq hd hρ.ne', rpow_eq_mul_sq hρ d, rpow_sub_one_eq hρ d, degree]
  field_simp
  ring

/-- `(d − 1)(d − 2)F` at `4πRT = H` is `(d − 1)(ρ^d + ρ^(d−2)) − Hρ^(d−1)`: with the mass `∝ (d − 1)(ρ^d + ρ^(d−2))` and the
entropy `∝ 4πρ^(d−1)` of the AdS–Schwarzschild hole this is `M − TS` (the reading; the formula is exact). -/
theorem offShell_mass_sub_heat_entropy (hd : 2 < d) (H ρ : ℝ) :
    (d - 1) * (d - 2) * offShell d (H / (d - 2)) ρ = (d - 1) * (ρ ^ d + ρ ^ (d - 2)) - H * ρ ^ (d - 1) := by
  have h2 : d - 2 ≠ 0 := by linarith
  have h1 : d - 1 ≠ 0 := by linarith
  unfold offShell
  field_simp
  ring

/-- **At the photon the off-shell free energy is a perfect square**: `F(ρ; q + 1) = ρ^(d−2)(1 − ρ)²/(d − 2)`. -/
theorem offShell_photon (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    offShell d (degree d + 1) ρ = ρ ^ (d - 2) * (1 - ρ) ^ 2 / (d - 2) := by
  have h2 : d - 2 ≠ 0 := by linarith
  have h1 : d - 1 ≠ 0 := by linarith
  unfold offShell
  rw [rpow_eq_mul_sq hρ d, rpow_sub_one_eq hρ d, degree]
  field_simp
  ring

/-- The same at `λ = hecke d 1`, the Hawking–Page temperature. -/
theorem offShell_hawkingPage (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    offShell d (hecke d 1) ρ = ρ ^ (d - 2) * (1 - ρ) ^ 2 / (d - 2) := by
  rw [hecke_one hd, offShell_photon hd hρ]

theorem offShell_photon_nonneg (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ offShell d (degree d + 1) ρ := by
  rw [offShell_photon hd hρ]
  have : 0 < d - 2 := by linarith
  have := rpow_pos_of_pos hρ (d - 2)
  positivity

/-- The photon's off-shell free energy vanishes only at Hawking–Page, `ρ = 1`. -/
theorem offShell_photon_eq_zero_iff (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    offShell d (degree d + 1) ρ = 0 ↔ ρ = 1 := by
  have h2 : d - 2 ≠ 0 := by linarith
  have hp : ρ ^ (d - 2) ≠ 0 := (rpow_pos_of_pos hρ _).ne'
  rw [offShell_photon hd hρ, div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
  simp [hp, h2, eq_comm]

/-- **The zero at Hawking–Page is double**: the photon's `F` has slope `0` at `ρ = 1`. -/
theorem hasDerivAt_offShell_photon_one (hd : 2 < d) : HasDerivAt (offShell d (degree d + 1)) 0 1 := by
  convert hasDerivAt_offShell hd (degree d + 1) one_pos using 1
  simp

/-- **At the Ramanujan edge the slope is a square**: `F'(ρ; 2√q) = ρ^(d−3)(1 − √q ρ)²`. -/
theorem hasDerivAt_offShell_edge (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (offShell d (2 * √(degree d))) (ρ ^ (d - 3) * (1 - √(degree d) * ρ) ^ 2) ρ := by
  have hss : √(degree d) ^ 2 = degree d := sq_sqrt (degree_pos hd).le
  convert hasDerivAt_offShell hd (2 * √(degree d)) hρ using 1
  linear_combination (ρ ^ (d - 3) * ρ ^ 2) * hss

theorem deriv_offShell_edge_nonneg (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ deriv (offShell d (2 * √(degree d))) ρ := by
  rw [(hasDerivAt_offShell_edge hd hρ).deriv]
  exact mul_nonneg (rpow_nonneg hρ.le _) (sq_nonneg _)

/-- **Below `T_min` nothing but thermal AdS is stationary**: for `λ ≤ 2√q` the off-shell free energy is monotone on
`ρ > 0`. -/
theorem offShell_monotoneOn (hd : 2 < d) {lam : ℝ} (hlam : lam ≤ 2 * √(degree d)) :
    MonotoneOn (offShell d lam) (Set.Ioi 0) := by
  have hss : √(degree d) ^ 2 = degree d := sq_sqrt (degree_pos hd).le
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · exact fun x hx => (hasDerivAt_offShell hd lam hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun x hx => (hasDerivAt_offShell hd lam hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [(hasDerivAt_offShell hd lam hx0).deriv]
    refine mul_nonneg (rpow_nonneg hx0.le _) ?_
    nlinarith [sq_nonneg (1 - √(degree d) * x)]

/-- `AdS₅`: `(3/2)F = ¾ρ² − (λ/2)ρ³ + ¾ρ⁴`, the thesis's Landau function `(R/N²)F(ρ; T)`. -/
theorem offShell_ads5 (lam ρ : ℝ) :
    3 / 2 * offShell 4 lam ρ = 3 / 4 * ρ ^ 2 - lam / 2 * ρ ^ 3 + 3 / 4 * ρ ^ 4 := by
  unfold offShell
  norm_num
  ring

/-- `AdS₅` at the photon `λ = 3`: the perfect square `¾[ρ(1 − ρ)]²`. -/
theorem offShell_ads5_photon (ρ : ℝ) : 3 / 2 * offShell 4 3 ρ = 3 / 4 * (ρ * (1 - ρ)) ^ 2 := by
  rw [offShell_ads5]
  ring

end

/-! ## 2. The thesis's horizon variable -/

section

variable {d : ℝ}

theorem one_add_degree_sq_pos (hd : 2 < d) (ρ : ℝ) : 0 < 1 + degree d * ρ ^ 2 :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (degree_pos hd).le (sq_nonneg ρ))

/-- **The hopping at the horizon**: `u = 1/λ = ρ/(1 + qρ²)`. -/
theorem inv_hecke (hd : 2 < d) {ρ : ℝ} (hρ : ρ ≠ 0) : 1 / hecke d ρ = ρ / (1 + degree d * ρ ^ 2) := by
  have h1 : degree d * ρ + 1 / ρ = (1 + degree d * ρ ^ 2) / ρ := by
    field_simp
    ring
  rw [hecke_eq hd hρ, h1, one_div_div]

/-- `AdS₅`: `1/u = 2t + 1/t`, the change of variable of the thesis. -/
theorem hecke_ads5 {t : ℝ} (ht : t ≠ 0) : hecke 4 t = 2 * t + 1 / t := by
  rw [hecke_eq (by norm_num) ht, degree_four]

/-- `AdS₅`: `u = t/(1 + 2t²)`. -/
theorem inv_hecke_ads5 {t : ℝ} (ht : t ≠ 0) : 1 / hecke 4 t = t / (1 + 2 * t ^ 2) := by
  rw [inv_hecke (by norm_num) ht, degree_four]

/-- **Each mode factor in the horizon variable**: `1 − λ/hecke d ρ = (1 − λρ + qρ²)/(1 + qρ²)`. -/
theorem mode_factor (hd : 2 < d) {ρ : ℝ} (hρ : ρ ≠ 0) (lam : ℝ) :
    1 - lam / hecke d ρ = (1 - lam * ρ + degree d * ρ ^ 2) / (1 + degree d * ρ ^ 2) := by
  have hc := (one_add_degree_sq_pos hd ρ).ne'
  rw [div_eq_mul_one_div lam, inv_hecke hd hρ, eq_div_iff hc, sub_mul, one_mul, mul_assoc,
    div_mul_cancel₀ _ hc]
  ring

/-- The thesis's form, cleared: `(1 − λu)(1 + qρ²) = 1 − λρ + qρ²` at `u = 1/hecke d ρ`. -/
theorem mode_factor_cleared (hd : 2 < d) {ρ : ℝ} (hρ : ρ ≠ 0) (lam : ℝ) :
    (1 - lam * (1 / hecke d ρ)) * (1 + degree d * ρ ^ 2) = 1 - lam * ρ + degree d * ρ ^ 2 := by
  have hc := (one_add_degree_sq_pos hd ρ).ne'
  rw [← div_eq_mul_one_div, mode_factor hd hρ, div_mul_cancel₀ _ hc]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The determinant in the horizon variable**: `det(1 − uB) = (1 + qρ²)^(−n) det(1 − ρB + qρ²)`, `u = 1/hecke d ρ`. -/
theorem det_horizon_variable (hd : 2 < d) {ρ : ℝ} (hρ : ρ ≠ 0) (B : Matrix n n ℝ) :
    (1 - (1 / hecke d ρ) • B).det =
      ((1 + degree d * ρ ^ 2) ^ Fintype.card n)⁻¹ *
        (1 - ρ • B + (degree d * ρ ^ 2) • (1 : Matrix n n ℝ)).det := by
  have hc := (one_add_degree_sq_pos hd ρ).ne'
  have e : (1 : Matrix n n ℝ) - (1 / hecke d ρ) • B =
      (1 + degree d * ρ ^ 2)⁻¹ • (1 - ρ • B + (degree d * ρ ^ 2) • (1 : Matrix n n ℝ)) := by
    have e1 : (1 : Matrix n n ℝ) - ρ • B + (degree d * ρ ^ 2) • (1 : Matrix n n ℝ) =
        (1 + degree d * ρ ^ 2) • (1 : Matrix n n ℝ) - ρ • B := by
      rw [add_smul, one_smul]
      abel
    rw [inv_hecke hd hρ, e1, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, inv_mul_eq_div]
  rw [e, Matrix.det_smul, inv_pow]

/-- The pencil is the characteristic polynomial at the temperature: `det(1 − ρB + qρ²) = ρⁿ·χ_B(hecke d ρ)`. -/
theorem det_pencil_eq_charpoly (hd : 2 < d) {ρ : ℝ} (hρ : ρ ≠ 0) (B : Matrix n n ℝ) :
    (1 - ρ • B + (degree d * ρ ^ 2) • (1 : Matrix n n ℝ)).det =
      ρ ^ Fintype.card n * B.charpoly.eval (hecke d ρ) := by
  rw [Matrix.eval_charpoly, ← Matrix.det_smul]
  congr 1
  rw [hecke_eq hd hρ]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> field_simp <;> ring

/-- **The pencil is the product of the horizon polynomials of the eigenvalues** (when `χ_B` splits):
`det(1 − ρB + qρ²) = ∏_a (1 − λ_a ρ + qρ²)`. -/
theorem det_pencil_eq_prod (hd : 2 < d) {ρ : ℝ} (hρ : ρ ≠ 0) (B : Matrix n n ℝ) (hB : B.charpoly.Splits) :
    (1 - ρ • B + (degree d * ρ ^ 2) • (1 : Matrix n n ℝ)).det =
      (B.charpoly.roots.map fun a => 1 - a * ρ + degree d * ρ ^ 2).prod := by
  rw [det_pencil_eq_charpoly hd hρ, hB.eval_eq_prod_roots_of_monic (Matrix.charpoly_monic B)]
  have hcard : Multiset.card B.charpoly.roots = Fintype.card n := by
    rw [← hB.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
  have e : ∀ a : ℝ, 1 - a * ρ + degree d * ρ ^ 2 = ρ * (hecke d ρ - a) := fun a => by
    rw [factor_eq hd hρ]; ring
  simp_rw [e]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard]

end

/-! ## 3. The Wilson fermion is the horizon equation -/

section

variable {d : ℝ}

/-- **The critical hopping is the photon's cost**: `κ_c = 1/λ_max = 1/hecke d 1 = (d − 2)/(2(d − 1))`. -/
theorem critical_hopping (hd : 2 < d) : 1 / hecke d 1 = (d - 2) / (2 * (d - 1)) := by
  rw [hecke_one hd]
  exact photon_cost hd

/-- The Wilson split: `1 − uB = (1 − cu)·1 + u(c·1 − B)`, bare mass times the identity plus hopping times the Laplacian
`c·1 − B`. -/
theorem wilson_split {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℝ) (c u : ℝ) :
    1 - u • B = (1 - c * u) • (1 : Matrix n n ℝ) + u • (c • (1 : Matrix n n ℝ) - B) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The Wilson bare mass in lattice units, `a m_W = ½(κ⁻¹ − κ_c⁻¹)`. -/
noncomputable def wilsonMass (κ κc : ℝ) : ℝ := (1 / κ - 1 / κc) / 2

/-- **The Wilson mass is half the distance above Hawking–Page**: at `κ = 1/hecke d ρ`, `κ_c = 1/hecke d 1`,
`a m_W = ½(hecke d ρ − hecke d 1)`. -/
theorem wilsonMass_horizon (ρ : ℝ) :
    wilsonMass (1 / hecke d ρ) (1 / hecke d 1) = (hecke d ρ - hecke d 1) / 2 := by
  simp [wilsonMass]

/-- In temperature units: `a m_W = 4πR(T − T_HP)/(2(d − 2))`. -/
theorem wilsonMass_heat (hd : 2 < d) (ρ : ℝ) :
    wilsonMass (1 / hecke d ρ) (1 / hecke d 1) = (heat d ρ - heat d 1) / (2 * (d - 2)) := by
  have h2 : d - 2 ≠ 0 := by linarith
  rw [wilsonMass_horizon]
  unfold hecke
  field_simp

/-- `AdS₅` (`q = 2`): `a m_W = ½(x − 3)` with `x = hecke 4 ρ = 2πRT`. -/
theorem wilsonMass_ads5 (ρ : ℝ) : wilsonMass (1 / hecke 4 ρ) (1 / hecke 4 1) = (hecke 4 ρ - 3) / 2 := by
  rw [wilsonMass_horizon, hecke_one (by norm_num), degree_four]
  norm_num

theorem hecke_sub_photon (hd : 2 < d) {ρ : ℝ} (hρ : ρ ≠ 0) :
    hecke d ρ - hecke d 1 = (degree d * ρ - 1) * (ρ - 1) / ρ := by
  rw [hecke_one hd, hecke_eq hd hρ]
  field_simp
  ring

/-- **Massless is Hawking–Page**: the Wilson mass vanishes exactly at the two holes of `T_HP`, `ρ = 1` and `ρ = 1/q`. -/
theorem wilsonMass_eq_zero_iff (hd : 2 < d) {ρ : ℝ} (hρ : ρ ≠ 0) :
    wilsonMass (1 / hecke d ρ) (1 / hecke d 1) = 0 ↔ ρ = 1 ∨ ρ = 1 / degree d := by
  have hq := (degree_pos hd).ne'
  rw [wilsonMass_horizon, hecke_sub_photon hd hρ, div_eq_zero_iff, div_eq_zero_iff, mul_eq_zero]
  simp only [hρ, two_ne_zero, or_false, sub_eq_zero]
  rw [eq_div_iff hq]
  constructor
  · rintro (h | h)
    · right; linarith
    · left; exact h
  · rintro (h | h)
    · right; exact h
    · left; linarith

/-- **A positive Wilson mass is a temperature above Hawking–Page**: `a m_W > 0 ↔ ρ < 1/q ∨ ρ > 1`. -/
theorem wilsonMass_pos_iff (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < wilsonMass (1 / hecke d ρ) (1 / hecke d 1) ↔ ρ < 1 / degree d ∨ 1 < ρ := by
  have hq := one_lt_degree hd
  have hq0 := degree_pos hd
  rw [wilsonMass_horizon, hecke_sub_photon hd hρ.ne', div_pos_iff_of_pos_right two_pos,
    div_pos_iff_of_pos_right hρ, mul_pos_iff, lt_div_iff₀ hq0]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; linarith
    · left; linarith
  · rintro (h | h)
    · right; constructor <;> nlinarith
    · left; constructor <;> nlinarith

/-- **The transfer factors through the two horizons**: `1 − λz + qz² = (1 − qρz)(1 − z/ρ)` at `λ = hecke d ρ`. -/
theorem hecke_factor_split (hd : 2 < d) {ρ : ℝ} (hρ : ρ ≠ 0) (z : ℝ) :
    1 - hecke d ρ * z + degree d * z ^ 2 = (1 - degree d * ρ * z) * (1 - z / ρ) := by
  rw [hecke_eq hd hρ]
  field_simp
  ring

/-- **Massless, the transfer is the Eisenstein factor** `(1 − z)(1 − qz)`, horizons `R` and `R/q`. -/
theorem transfer_massless (hd : 2 < d) (z : ℝ) :
    1 - hecke d 1 * z + degree d * z ^ 2 = (1 - z) * (1 - degree d * z) := by
  rw [hecke_one hd]
  ring

/-- The companion transfer of `x² − λx + q`: `T = [[λ, −q], [1, 0]]`. -/
def transfer (q lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![lam, -q; 1, 0]

/-- Its invariant form `M = [[1, −λ/2], [−λ/2, q]]`. -/
noncomputable def transferForm (q lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, -lam / 2; -lam / 2, q]

/-- **`TᵀMT = qM`**. -/
theorem transfer_form_invariant (q lam : ℝ) :
    (transfer q lam)ᵀ * transferForm q lam * transfer q lam = q • transferForm q lam := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transfer, transferForm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring

theorem det_transferForm (q lam : ℝ) : (transferForm q lam).det = q - lam ^ 2 / 4 := by
  rw [transferForm, Matrix.det_fin_two_of]
  ring

/-- **The form is positive exactly below the Ramanujan bound**: `det M > 0 ↔ |λ| < 2√q`. -/
theorem det_transferForm_pos_iff {q : ℝ} (hq : 0 ≤ q) (lam : ℝ) :
    0 < (transferForm q lam).det ↔ |lam| < 2 * √q := by
  have h4 : 4 * q = (2 * √q) ^ 2 := by rw [mul_pow, sq_sqrt hq]; norm_num
  have h2 : 0 ≤ 2 * √q := by positivity
  rw [det_transferForm, sub_pos, div_lt_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm, h4, sq_lt_sq,
    abs_of_nonneg h2]

theorem transferForm_quadratic (q lam : ℝ) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (transferForm q lam *ᵥ v) = v 0 ^ 2 - lam * v 0 * v 1 + q * v 1 ^ 2 := by
  simp [transferForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Below the Ramanujan bound the invariant form is positive definite. -/
theorem transferForm_pos {q lam : ℝ} (h : lam ^ 2 < 4 * q) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (transferForm q lam *ᵥ v) := by
  rw [transferForm_quadratic]
  by_cases h1 : v 1 = 0
  · have h0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      ext i
      fin_cases i <;> simp [h0, h1]
    rw [h1]
    have := pow_pos (abs_pos.2 h0) 2
    rw [sq_abs] at this
    nlinarith
  · have := pow_pos (abs_pos.2 h1) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (v 0 - lam * v 1 / 2)]

/-- **Below the Ramanujan bound the transfer has no real eigenvalue**: no real horizon. -/
theorem transfer_no_real_eigen {q lam : ℝ} (h : lam ^ 2 < 4 * q) (c : ℝ) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    transfer q lam *ᵥ v ≠ c • v := by
  intro he
  have e0 := congrFun he 0
  have e1 := congrFun he 1
  simp [transfer, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
  have h1 : v 1 ≠ 0 := by
    intro h1
    apply hv
    ext i
    fin_cases i <;> simp [e1, h1]
  have key : (c ^ 2 - lam * c + q) * v 1 = 0 := by
    rw [e1] at e0
    linear_combination -e0
  rcases mul_eq_zero.1 key with k | k
  · nlinarith [sq_nonneg (c - lam / 2)]
  · exact h1 k

/-- **On every horizon the form is degenerate or indefinite**: `det M = −((qρ − 1/ρ)/2)²` at `λ = hecke d ρ`. -/
theorem det_transferForm_hecke (hd : 2 < d) {ρ : ℝ} (hρ : ρ ≠ 0) :
    (transferForm (degree d) (hecke d ρ)).det = -((degree d * ρ - 1 / ρ) / 2) ^ 2 := by
  rw [det_transferForm, hecke_eq hd hρ]
  field_simp
  ring

/-- **The form degenerates exactly at `T_min`**, `ρ = 1/√q`, where the two holes are born. -/
theorem det_transferForm_hecke_eq_zero_iff (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    (transferForm (degree d) (hecke d ρ)).det = 0 ↔ ρ = 1 / √(degree d) := by
  rw [det_transferForm, sub_eq_zero, ← hecke_eq_ramanujan_iff hd hρ]
  have hmin := ramanujan_le_hecke hd hρ
  have hs : 0 ≤ √(degree d) := sqrt_nonneg _
  have hss : √(degree d) ^ 2 = degree d := sq_sqrt (degree_pos hd).le
  constructor
  · intro h
    have h' : hecke d ρ ^ 2 = (2 * √(degree d)) ^ 2 := by rw [mul_pow, hss]; linarith
    have := (sq_eq_sq₀ (by linarith) (by positivity)).1 h'
    exact this
  · intro h
    rw [h, mul_pow, hss]
    ring

theorem transfer_mulVec (q lam x y : ℝ) : transfer q lam *ᵥ ![x, y] = ![lam * x - q * y, x] := by
  funext i
  fin_cases i <;> simp [transfer, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- **On a horizon the transfer is hyperbolic**: its eigenvectors are `(qρ, 1)` and `(1/ρ, 1)`, with eigenvalues the
reciprocals `qρ = 1/ρ'` and `1/ρ` of the two horizon radii `ρ' = 1/(qρ)` and `ρ`. -/
theorem transfer_eigen_horizon (hd : 2 < d) {ρ : ℝ} (hρ : ρ ≠ 0) :
    transfer (degree d) (hecke d ρ) *ᵥ ![degree d * ρ, 1] = (degree d * ρ) • ![degree d * ρ, 1] ∧
      transfer (degree d) (hecke d ρ) *ᵥ ![1 / ρ, 1] = (1 / ρ) • ![1 / ρ, 1] := by
  rw [transfer_mulVec, transfer_mulVec, hecke_eq hd hρ]
  constructor <;> funext i <;> fin_cases i <;> simp <;> field_simp <;> ring

/-- At Hawking–Page the transfer's eigenvalues are `q` and `1`. -/
theorem transfer_eigen_hawkingPage (hd : 2 < d) :
    transfer (degree d) (hecke d 1) *ᵥ ![degree d, 1] = degree d • ![degree d, 1] ∧
      transfer (degree d) (hecke d 1) *ᵥ ![1, 1] = (1 : ℝ) • ![1, 1] := by
  have := transfer_eigen_horizon hd one_ne_zero
  simpa using this

end

/-! ## 4. The AdS radii are the reciprocals of the Kerr/CFT Frobenius pair -/

/-- The Frobenius root `α = √q·2π(T_L + T_R)` of the Kerr hole `(M, a) = (λ/4, √q/2)` (`RH.KerrCFT.frobenius_of_temps`). -/
noncomputable def frobAlpha (q lam : ℝ) : ℝ :=
  √q * (2 * π * tL (lam / 4) (√q / 2) + 2 * π * tR (lam / 4) (√q / 2))

/-- The Frobenius root `β = √q·2π(T_L − T_R)`. -/
noncomputable def frobBeta (q lam : ℝ) : ℝ :=
  √q * (2 * π * tL (lam / 4) (√q / 2) - 2 * π * tR (lam / 4) (√q / 2))

theorem frob_sum_prod {q lam : ℝ} (hq : 0 < q) (h : 4 * q ≤ lam ^ 2) :
    frobAlpha q lam + frobBeta q lam = lam ∧ frobAlpha q lam * frobBeta q lam = q :=
  ⟨(frobenius_of_temps hq h).1, (frobenius_of_temps hq h).2.1⟩

/-- **The horizon polynomial factors through the Frobenius pair**: `1 − λρ + qρ² = (1 − ρα)(1 − ρβ)`. -/
theorem horizon_factor_frobenius {q lam : ℝ} (hq : 0 < q) (h : 4 * q ≤ lam ^ 2) (ρ : ℝ) :
    1 - lam * ρ + q * ρ ^ 2 = (1 - ρ * frobAlpha q lam) * (1 - ρ * frobBeta q lam) := by
  obtain ⟨hs, hp⟩ := frob_sum_prod hq h
  linear_combination ρ * hs - ρ ^ 2 * hp

section

variable {d : ℝ}

/-- **The AdS horizons are the reciprocals of the Frobenius pair**: `hecke d ρ = λ ↔ ρβ = 1 ∨ ρα = 1`. -/
theorem hecke_eq_iff_frobenius (hd : 2 < d) {lam ρ : ℝ} (hρ : ρ ≠ 0) (h : 4 * degree d ≤ lam ^ 2) :
    hecke d ρ = lam ↔ ρ * frobBeta (degree d) lam = 1 ∨ ρ * frobAlpha (degree d) lam = 1 := by
  have e := horizon_factor_frobenius (degree_pos hd) h ρ
  rw [factor_eq hd hρ] at e
  constructor
  · intro hl
    rw [hl, sub_self, zero_mul, eq_comm, mul_eq_zero] at e
    rcases e with e | e
    · right; linarith
    · left; linarith
  · intro hor
    have : (hecke d ρ - lam) * ρ = 0 := by
      rw [e]
      rcases hor with h1 | h1 <;> simp [h1]
    rcases mul_eq_zero.1 this with h2 | h2
    · linarith
    · exact absurd h2 hρ

end

/-- For `λ > 0` with real horizons: `0 < β ≤ √q ≤ α`. -/
theorem frob_order {q lam : ℝ} (hq : 0 < q) (hl : 0 < lam) (h : 4 * q ≤ lam ^ 2) :
    0 < frobBeta q lam ∧ frobBeta q lam ≤ √q ∧ √q ≤ frobAlpha q lam := by
  obtain ⟨hs, hp⟩ := frob_sum_prod hq h
  have hsq : 0 < √q := sqrt_pos.2 hq
  have hss : √q * √q = q := mul_self_sqrt hq.le
  have hR : 0 ≤ 2 * π * tR (lam / 4) (√q / 2) := by
    rw [twoPi_tR_hole hq]; positivity
  have hab : frobBeta q lam ≤ frobAlpha q lam := by
    unfold frobAlpha frobBeta
    nlinarith [mul_nonneg hsq.le hR]
  have ha : 0 < frobAlpha q lam := by linarith
  have hb : 0 < frobBeta q lam := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le hc]
  refine ⟨hb, ?_, ?_⟩
  · by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul'' (lt_of_lt_of_le hc hab) hc hsq.le hsq.le
    linarith
  · by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul'' hc (lt_of_le_of_lt hab hc) ha.le hb.le
    linarith

section

variable {d : ℝ}

/-- **The large hole is `1/β`, the small hole `1/α`**: both are horizons at `λ`, and `1/α ≤ 1/√q ≤ 1/β`. -/
theorem large_small_holes (hd : 2 < d) {lam : ℝ} (hl : 0 < lam) (h : 4 * degree d ≤ lam ^ 2) :
    hecke d (1 / frobBeta (degree d) lam) = lam ∧ hecke d (1 / frobAlpha (degree d) lam) = lam ∧
      1 / frobAlpha (degree d) lam ≤ 1 / √(degree d) ∧ 1 / √(degree d) ≤ 1 / frobBeta (degree d) lam := by
  have hq := degree_pos hd
  obtain ⟨hb, hbs, hsa⟩ := frob_order hq hl h
  have hsq : 0 < √(degree d) := sqrt_pos.2 hq
  have ha : 0 < frobAlpha (degree d) lam := lt_of_lt_of_le hsq hsa
  refine ⟨?_, ?_, one_div_le_one_div_of_le hsq hsa, one_div_le_one_div_of_le hb hbs⟩
  · exact (hecke_eq_iff_frobenius hd (one_div_pos.2 hb).ne' h).2 (Or.inl (one_div_mul_cancel hb.ne'))
  · exact (hecke_eq_iff_frobenius hd (one_div_pos.2 ha).ne' h).2 (Or.inr (one_div_mul_cancel ha.ne'))

/-- **The rapidities agree**: on the horizon `ρ`, `2π(T_L, T_R) = (cosh χ, |sinh χ|)` with `χ = η + log ρ`, the rapidity of
`RH.HorizonHecke.hecke_cosh`. -/
theorem twoPi_temps_horizon (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    2 * π * tL (hecke d ρ / 4) (√(degree d) / 2) = cosh (rapidity (degree d) + Real.log ρ) ∧
      2 * π * tR (hecke d ρ / 4) (√(degree d) / 2) = |sinh (rapidity (degree d) + Real.log ρ)| := by
  have hq := degree_pos hd
  have hs : 0 < √(degree d) := sqrt_pos.2 hq
  have hss : √(degree d) ^ 2 = degree d := sq_sqrt hq.le
  have hc := hecke_cosh hd hρ
  constructor
  · rw [twoPi_tL_hole hq, hc]
    field_simp
  · rw [twoPi_tR_hole hq, hc]
    have e : (2 * √(degree d) * cosh (rapidity (degree d) + Real.log ρ)) ^ 2 - 4 * degree d =
        (2 * √(degree d) * |sinh (rapidity (degree d) + Real.log ρ)|) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hss, sq_abs, cosh_sq]
      ring
    rw [e, sqrt_sq (by positivity)]
    field_simp

/-- `η + log ρ = log(√q ρ)`. -/
theorem horizon_rapidity_eq_log (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    rapidity (degree d) + Real.log ρ = Real.log (√(degree d) * ρ) := by
  have hq := degree_pos hd
  rw [Real.log_mul (sqrt_pos.2 hq).ne' hρ.ne', Real.log_sqrt hq.le, rapidity]

/-- The horizon rapidity is nonnegative exactly on the large hole, `ρ ≥ 1/√q`. -/
theorem horizon_rapidity_nonneg_iff (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ rapidity (degree d) + Real.log ρ ↔ 1 / √(degree d) ≤ ρ := by
  have hs : 0 < √(degree d) := sqrt_pos.2 (degree_pos hd)
  rw [horizon_rapidity_eq_log hd hρ, Real.log_nonneg_iff (mul_pos hs hρ), div_le_iff₀ hs, mul_comm]

/-- **On the large hole the Kerr/CFT pair is the boost of the horizon rapidity**: `2π(T_L, T_R) = (cosh χ, sinh χ)`. -/
theorem large_hole_temps (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) (hl : 1 / √(degree d) ≤ ρ) :
    2 * π * tL (hecke d ρ / 4) (√(degree d) / 2) = cosh (rapidity (degree d) + Real.log ρ) ∧
      2 * π * tR (hecke d ρ / 4) (√(degree d) / 2) = sinh (rapidity (degree d) + Real.log ρ) := by
  obtain ⟨h1, h2⟩ := twoPi_temps_horizon hd hρ
  refine ⟨h1, ?_⟩
  rw [h2, abs_of_nonneg (Real.sinh_nonneg_iff.2 ((horizon_rapidity_nonneg_iff hd hρ).2 hl))]

/-- **The small hole carries the opposite rapidity**: `η + log(1/(qρ)) = −(η + log ρ)`. -/
theorem exchange_rapidity (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    rapidity (degree d) + Real.log (1 / (degree d * ρ)) = -(rapidity (degree d) + Real.log ρ) := by
  have hq := degree_pos hd
  rw [one_div, Real.log_inv, Real.log_mul hq.ne' hρ.ne', rapidity]
  ring

/-- **`d − 1 = coth η`** with `q = d/(d − 2)`. -/
theorem coth_rapidity_degree (hd : 2 < d) :
    cosh (rapidity (degree d)) / sinh (rapidity (degree d)) = d - 1 := by
  have hq := degree_pos hd
  have hq1 : degree d - 1 ≠ 0 := by linarith [one_lt_degree hd]
  have hs : 2 * √(degree d) ≠ 0 := by positivity
  have h := degree_sub_one_mul hd
  rw [cosh_rapidity hq, sinh_rapidity hq, div_div_div_cancel_right₀ hs, div_eq_iff hq1]
  linear_combination (-1 : ℝ) * h

/-- **At the photon `T_R/T_L = 1/(d − 1)`**. -/
theorem photon_temp_ratio_dim (hd : 2 < d) :
    tR ((degree d + 1) / 4) (√(degree d) / 2) / tL ((degree d + 1) / 4) (√(degree d) / 2) = 1 / (d - 1) := by
  rw [photon_velocity (one_lt_degree hd), Real.tanh_eq_sinh_div_cosh, ← coth_rapidity_degree hd, one_div_div]

end

/-! ## 5. Five-dimensional two-spin Myers–Perry -/

/-- The horizon function of the five-dimensional Myers–Perry hole with spins `a, b` and mass parameter `μ`, in `x = r²`:
`Δ = (x + a²)(x + b²) − μx`. -/
def mp5 (μ a b x : ℝ) : ℝ := (x + a ^ 2) * (x + b ^ 2) - μ * x

section

variable {μ a b : ℝ}

/-- **It is a Hecke-type quadratic** with eigenvalue `μ − a² − b²` and "q" `= (ab)²`. -/
theorem mp5_eq_hecke (x : ℝ) : mp5 μ a b x = x ^ 2 - (μ - a ^ 2 - b ^ 2) * x + (a * b) ^ 2 := by
  unfold mp5
  ring

theorem mp5_disc : (μ - a ^ 2 - b ^ 2) ^ 2 - 4 * (a * b) ^ 2 = (μ - (a + b) ^ 2) * (μ - (a - b) ^ 2) := by
  ring

/-- **The Ramanujan bound is extremality**: `μ − a² − b² ≥ 2√((ab)²) ↔ μ ≥ (|a| + |b|)²`. -/
theorem ramanujan_iff_extremal :
    2 * √((a * b) ^ 2) ≤ μ - a ^ 2 - b ^ 2 ↔ (|a| + |b|) ^ 2 ≤ μ := by
  have e : (|a| + |b|) ^ 2 = a ^ 2 + b ^ 2 + 2 * (|a| * |b|) := by
    rw [add_sq, sq_abs, sq_abs]; ring
  rw [sqrt_sq_eq_abs, abs_mul, e]
  constructor <;> intro h <;> linarith

/-- **Real nonnegative horizons exactly at or beyond extremality**: `Δ = (x − x₊)(x − x₋)` with `0 ≤ x₋ ≤ x₊` iff
`μ ≥ (|a| + |b|)²`. -/
theorem mp5_real_horizons_iff :
    (∃ xp xm : ℝ, 0 ≤ xm ∧ xm ≤ xp ∧ ∀ x, mp5 μ a b x = (x - xp) * (x - xm)) ↔ (|a| + |b|) ^ 2 ≤ μ := by
  rw [← ramanujan_iff_extremal, sqrt_sq_eq_abs]
  constructor
  · rintro ⟨xp, xm, hm, hmp, hf⟩
    have h0 := hf 0
    have h1 := hf 1
    simp only [mp5] at h0 h1
    have hprod : xp * xm = (a * b) ^ 2 := by linarith
    have hsum : xp + xm = μ - a ^ 2 - b ^ 2 := by nlinarith
    have hab : |a * b| ^ 2 = xp * xm := by rw [sq_abs]; linarith
    have hp : 0 ≤ xp := le_trans hm hmp
    rw [← hsum]
    nlinarith [sq_nonneg (xp - xm), abs_nonneg (a * b), sq_nonneg (xp + xm - 2 * |a * b|)]
  · intro h
    obtain ⟨L, hL⟩ : ∃ L, L = μ - a ^ 2 - b ^ 2 := ⟨_, rfl⟩
    rw [← hL] at h
    have hL0 : 0 ≤ L := le_trans (by positivity) h
    have hdisc : 0 ≤ L ^ 2 - 4 * (a * b) ^ 2 := by
      have : (2 * |a * b|) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) h 2
      rw [mul_pow, sq_abs] at this
      linarith
    obtain ⟨s, hs⟩ : ∃ s, s = √(L ^ 2 - 4 * (a * b) ^ 2) := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by rw [hs]; exact sqrt_nonneg _
    have hss : s ^ 2 = L ^ 2 - 4 * (a * b) ^ 2 := by rw [hs]; exact sq_sqrt hdisc
    have hsL : s ≤ L := by
      have : s ≤ √(L ^ 2) := by rw [hs]; exact sqrt_le_sqrt (by nlinarith [sq_nonneg (a * b)])
      rwa [sqrt_sq hL0] at this
    refine ⟨(L + s) / 2, (L - s) / 2, by linarith, by linarith, fun x => ?_⟩
    rw [mp5_eq_hecke, ← hL]
    linear_combination (1 / 4 : ℝ) * hss

/-- **With both spins nonzero, a horizon `x = r² > 0` exists exactly at or beyond extremality.** -/
theorem mp5_pos_root_iff (hab : a * b ≠ 0) :
    (∃ x : ℝ, 0 < x ∧ mp5 μ a b x = 0) ↔ (|a| + |b|) ^ 2 ≤ μ := by
  constructor
  · rintro ⟨x, hx, h0⟩
    rw [← ramanujan_iff_extremal, sqrt_sq_eq_abs]
    rw [mp5_eq_hecke] at h0
    have e : (a * b) ^ 2 = |a * b| ^ 2 := (sq_abs _).symm
    rw [e] at h0
    nlinarith [sq_nonneg (x - |a * b|)]
  · intro h
    obtain ⟨xp, xm, hm, hmp, hf⟩ := mp5_real_horizons_iff.2 h
    have h0 := hf 0
    simp only [mp5] at h0
    have hprod : 0 < xp * xm := by
      have : 0 < (a * b) ^ 2 := by positivity
      nlinarith
    have hp : 0 < xp := by
      rcases (le_trans hm hmp).lt_or_eq with h1 | h1
      · exact h1
      · rw [← h1, zero_mul] at hprod; exact absurd hprod (lt_irrefl 0)
    exact ⟨xp, hp, by rw [hf]; ring⟩

/-- **At extremality the two horizons meet** at `x = |a||b|`: `Δ = (x − |a||b|)²`. -/
theorem mp5_extremal (x : ℝ) : mp5 ((|a| + |b|) ^ 2) a b x = (x - |a| * |b|) ^ 2 := by
  rw [mp5_eq_hecke]
  have e1 : (|a| + |b|) ^ 2 - a ^ 2 - b ^ 2 = 2 * (|a| * |b|) := by
    rw [add_sq, sq_abs, sq_abs]; ring
  have e2 : (a * b) ^ 2 = (|a| * |b|) ^ 2 := by rw [← abs_mul, sq_abs]
  rw [e1, e2]
  ring

end

end RH.HorizonFreeEnergy
