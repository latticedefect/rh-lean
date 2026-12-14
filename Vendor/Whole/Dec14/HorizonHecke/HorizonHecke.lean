import Vendor.Whole.Dec13.BoostRotation.BoostRotation
import Vendor.Whole.Dec13.ClassGaugeBridge.ClassGaugeBridge

/-!
# The black hole's horizon equation is a Hecke factor, in every dimension

The Schwarzschild black hole in anti-de Sitter space `AdS_{d+1}` (boundary dimension `d > 2`, radius `R`) with horizon
radius `r₊ = ρR` has temperature `4πRT = dρ + (d − 2)/ρ` (`heat`). Put `q = d/(d − 2)` (`degree`) and
`λ = 4πRT/(d − 2)` (`hecke`). Then `λ = qρ + 1/ρ`, and the horizon equation is the Hecke factor of degree `q` at
eigenvalue `λ`:

  `1 − λρ + qρ² = 0`  (`horizon_is_hecke_factor`, `horizon_iff_root`).

What each Hecke quantity is on the black hole:

* `ρ = q^(s−1)` gives `λ = q^s + q^(1−s)`, the Hecke eigenvalue of spectral parameter `s` (`hecke_spectral`); the
  small and large holes at one temperature are exchanged by `ρ ↦ 1/(qρ)`, which is `s ↦ 1 − s` (`hecke_exchange`,
  `exchange_spectral`).
* The horizon radius is a rapidity: `λ = 2√q cosh(η + log ρ)`, `η = ½ log q` (`hecke_cosh`).
* The minimum temperature, where the two holes appear, is the Ramanujan bound: `λ ≥ 2√q`, with equality exactly at
  `ρ = 1/√q` (`hecke_sub_ramanujan`, `ramanujan_le_hecke`, `hecke_eq_ramanujan_iff`).
* The Hawking–Page point `r₊ = R` (`ρ = 1`), where the free energy `ρ^(d−2)(1 − ρ²)` changes sign (`freeEnergy_neg_iff`),
  is the Perron value, the photon: `λ = q + 1 = 2√q cosh η` (`hecke_one`, `hawkingPage_is_vacuum_boost`).
* The window between the two temperatures is the gap floor: `(q + 1) − 2√q = (√q − 1)²` (`window_eq_gap_floor`,
  `heat_window`).
* The ratio of the two temperatures is the time dilation: `T_min/T_HP = 2√q/(q + 1) = sech η` (`temp_ratio`), and it is
  the one-link SU(2) ratio at the class–gauge coupling `β*(q)` of `RH.ClassGaugeBridge` (`r1_couplingStar_eq_temp_ratio`).
* Every Ramanujan matter value `|λ| ≤ 2√q` is at or below the coldest black hole (`matter_le_hecke`).
* The degree is a whole number only for `(d, q) = (4, 2)` (`AdS₅`) and `(3, 3)` (`AdS₄`) (`degree_int`).
* The photon's cost per flip is `1/(q + 1) = (d − 2)/(2(d − 1))` (`photon_cost`).

Sources: the dictionary is `new-physics/thesis_final` Chapter 12 §12.4.1d (lines 2675–2690) and its
`lean/Framework/Substrate/HagedornGibbsBias.lean` (`hp_general_dimension`, `hp_degree_dimension`,
`hp_gap_floor_is_window`), there stated as polynomial identities; here the temperature, the minimum, the Hawking–Page
point and the bridges to `RH.BoostRotation` and `RH.ClassGaugeBridge` are proved. The temperature formula is the
standard one for the AdS–Schwarzschild hole (Hawking–Page 1983, Witten 1998).
-/

set_option autoImplicit false

namespace RH.HorizonHecke

open Real RH.BoostRotation RH.ClassGaugeBridge

/-! ## The dictionary -/

/-- `4πRT` of the Schwarzschild black hole in `AdS_{d+1}` with horizon radius `r₊ = ρR`. -/
noncomputable def heat (d ρ : ℝ) : ℝ := d * ρ + (d - 2) / ρ

/-- The degree of the Hecke factor in boundary dimension `d`: `q = d/(d − 2)`. -/
noncomputable def degree (d : ℝ) : ℝ := d / (d - 2)

/-- The Hecke eigenvalue the temperature stands for: `λ = 4πRT/(d − 2)`. -/
noncomputable def hecke (d ρ : ℝ) : ℝ := heat d ρ / (d - 2)

/-- The free energy of the hole against thermal AdS, up to a positive factor: `ρ^(d−2)(1 − ρ²)`. -/
noncomputable def freeEnergy (d ρ : ℝ) : ℝ := ρ ^ (d - 2) * (1 - ρ ^ 2)

section

variable {d : ℝ}

theorem degree_mul (hd : 2 < d) : degree d * (d - 2) = d := by
  unfold degree
  field_simp [show d - 2 ≠ 0 by linarith]

theorem degree_pos (hd : 2 < d) : 0 < degree d := div_pos (by linarith) (by linarith)

theorem one_lt_degree (hd : 2 < d) : 1 < degree d := by
  rw [degree, one_lt_div (by linarith)]
  linarith

/-- `q(d − 2) = d` is `(q − 1)(d − 2) = 2`. -/
theorem degree_sub_one_mul (hd : 2 < d) : (degree d - 1) * (d - 2) = 2 := by
  have := degree_mul hd
  linear_combination this

theorem hecke_eq (hd : 2 < d) {ρ : ℝ} (hρ : ρ ≠ 0) : hecke d ρ = degree d * ρ + 1 / ρ := by
  have h2 : d - 2 ≠ 0 := by linarith
  unfold hecke heat degree
  field_simp

/-- **The horizon equation is the Hecke factor**: `1 − λρ + qρ² = 0`. -/
theorem horizon_is_hecke_factor (hd : 2 < d) {ρ : ℝ} (hρ : ρ ≠ 0) :
    1 - hecke d ρ * ρ + degree d * ρ ^ 2 = 0 := by
  rw [hecke_eq hd hρ]
  field_simp
  ring

/-- At the temperature `4πRT = H`, the horizon radii are exactly the roots of the Hecke factor of eigenvalue
`H/(d − 2)`. -/
theorem horizon_iff_root (hd : 2 < d) {ρ H : ℝ} (hρ : ρ ≠ 0) :
    heat d ρ = H ↔ 1 - (H / (d - 2)) * ρ + degree d * ρ ^ 2 = 0 := by
  have h2 : d - 2 ≠ 0 := by linarith
  constructor
  · rintro rfl
    exact horizon_is_hecke_factor hd hρ
  · intro h
    have hq := degree_mul hd
    have e : (d - 2) * (1 - H / (d - 2) * ρ + degree d * ρ ^ 2) = (d - 2) - H * ρ + d * ρ ^ 2 := by
      field_simp
      linear_combination ρ ^ 2 * hq
    rw [h, mul_zero] at e
    unfold heat
    field_simp
    linarith

/-- The horizon radius `ρ = q^(s−1)` puts the Hecke eigenvalue of spectral parameter `s`: `λ = q^s + q^(1−s)`. -/
theorem hecke_spectral (hd : 2 < d) (s : ℝ) :
    hecke d (degree d ^ (s - 1)) = degree d ^ s + degree d ^ (1 - s) := by
  have hq := degree_pos hd
  have hρ : degree d ^ (s - 1) ≠ 0 := (rpow_pos_of_pos hq _).ne'
  rw [hecke_eq hd hρ]
  congr 1
  · rw [show degree d * degree d ^ (s - 1) = degree d ^ (1 + (s - 1)) by rw [rpow_add hq, rpow_one],
      add_sub_cancel]
  · rw [one_div, ← rpow_neg hq.le, neg_sub]

/-- **The small and large holes are exchanged by `ρ ↦ 1/(qρ)`**: same temperature. -/
theorem hecke_exchange (hd : 2 < d) {ρ : ℝ} (hρ : ρ ≠ 0) : hecke d (1 / (degree d * ρ)) = hecke d ρ := by
  have hq := (degree_pos hd).ne'
  rw [hecke_eq hd hρ, hecke_eq hd (by positivity)]
  field_simp
  ring

/-- In the spectral parameter the exchange is `s ↦ 1 − s`. -/
theorem exchange_spectral (hd : 2 < d) (s : ℝ) :
    1 / (degree d * degree d ^ (s - 1)) = degree d ^ ((1 - s) - 1) := by
  have hq := degree_pos hd
  rw [show degree d * degree d ^ (s - 1) = degree d ^ (1 + (s - 1)) by rw [rpow_add hq, rpow_one],
    one_div, ← rpow_neg hq.le]
  congr 1
  ring

/-- **The horizon radius is a rapidity**: `λ = 2√q cosh(η + log ρ)`, `η = ½ log q`. -/
theorem hecke_cosh (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    hecke d ρ = 2 * √(degree d) * cosh (rapidity (degree d) + Real.log ρ) := by
  have hq := degree_pos hd
  have hs : 0 < √(degree d) := sqrt_pos.2 hq
  have hss : √(degree d) ^ 2 = degree d := sq_sqrt hq.le
  rw [hecke_eq hd hρ.ne', Real.cosh_eq, Real.exp_neg, Real.exp_add, exp_rapidity hq, Real.exp_log hρ]
  field_simp
  rw [hss]
  ring

/-! ## The minimum temperature is the Ramanujan bound -/

/-- `λ − 2√q = (√q ρ − 1)²/ρ`. -/
theorem hecke_sub_ramanujan (hd : 2 < d) {ρ : ℝ} (hρ : ρ ≠ 0) :
    hecke d ρ - 2 * √(degree d) = (√(degree d) * ρ - 1) ^ 2 / ρ := by
  have hss : √(degree d) ^ 2 = degree d := sq_sqrt (degree_pos hd).le
  rw [hecke_eq hd hρ, eq_div_iff hρ]
  have h1 : 1 / ρ * ρ = 1 := one_div_mul_cancel hρ
  linear_combination (-ρ ^ 2) * hss + h1

/-- **No black hole is colder than the Ramanujan bound**: `λ ≥ 2√q` at every horizon. -/
theorem ramanujan_le_hecke (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) : 2 * √(degree d) ≤ hecke d ρ := by
  have := hecke_sub_ramanujan hd hρ.ne'
  have : 0 ≤ (√(degree d) * ρ - 1) ^ 2 / ρ := div_nonneg (sq_nonneg _) hρ.le
  linarith

/-- The minimum temperature is reached exactly at `ρ = 1/√q`, where the two horizons coincide. -/
theorem hecke_eq_ramanujan_iff (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    hecke d ρ = 2 * √(degree d) ↔ ρ = 1 / √(degree d) := by
  have hs : 0 < √(degree d) := sqrt_pos.2 (degree_pos hd)
  have h := hecke_sub_ramanujan hd hρ.ne'
  constructor
  · intro he
    rw [he, sub_self, eq_comm, div_eq_zero_iff, pow_eq_zero_iff two_ne_zero] at h
    rcases h with h | h
    · rw [eq_div_iff hs.ne']; linarith
    · exact absurd h hρ.ne'
  · intro he
    subst he
    rw [mul_one_div_cancel hs.ne', sub_self, zero_pow two_ne_zero, zero_div, sub_eq_zero] at h
    exact h

theorem hecke_min (hd : 2 < d) : hecke d (1 / √(degree d)) = 2 * √(degree d) :=
  (hecke_eq_ramanujan_iff hd (one_div_pos.2 (sqrt_pos.2 (degree_pos hd)))).2 rfl

/-- In temperature units: `4πR T_min = 2√(d(d − 2))`. -/
theorem heat_min (hd : 2 < d) : heat d (1 / √(degree d)) = 2 * √(d * (d - 2)) := by
  have h2 : 0 < d - 2 := by linarith
  have e : heat d (1 / √(degree d)) = (d - 2) * hecke d (1 / √(degree d)) := by
    unfold hecke; field_simp
  rw [e, hecke_min hd, degree, sqrt_div' _ h2.le]
  have hs : 0 < √(d - 2) := sqrt_pos.2 h2
  rw [sqrt_mul (by linarith)]
  field_simp
  rw [sq_sqrt h2.le]

/-! ## The Hawking–Page point is the photon -/

/-- The hole dominates thermal AdS exactly when it is larger than the AdS radius: `F < 0 ↔ ρ > 1`. -/
theorem freeEnergy_neg_iff {ρ : ℝ} (hρ : 0 < ρ) : freeEnergy d ρ < 0 ↔ 1 < ρ := by
  unfold freeEnergy
  have hp : 0 < ρ ^ (d - 2) := rpow_pos_of_pos hρ _
  rw [mul_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · nlinarith
    · linarith
  · intro h
    left
    exact ⟨hp, by nlinarith⟩

theorem freeEnergy_one : freeEnergy d 1 = 0 := by simp [freeEnergy]

/-- **At the Hawking–Page radius the Hecke value is the Perron value `q + 1`.** -/
theorem hecke_one (hd : 2 < d) : hecke d 1 = degree d + 1 := by
  rw [hecke_eq hd one_ne_zero]; ring

/-- `4πR T_HP = 2(d − 1)`. -/
theorem heat_one : heat d 1 = 2 * (d - 1) := by
  unfold heat; ring

/-- **The Hawking–Page point is the vacuum boost**: `λ = 2√q cosh η`. -/
theorem hawkingPage_is_vacuum_boost (hd : 2 < d) :
    hecke d 1 = 2 * √(degree d) * cosh (rapidity (degree d)) := by
  rw [hecke_one hd, vacuum_eq (degree_pos hd)]

/-- **The window between the two temperatures is the gap floor** `(√q − 1)²`. -/
theorem window_eq_gap_floor (hd : 2 < d) :
    hecke d 1 - hecke d (1 / √(degree d)) = (√(degree d) - 1) ^ 2 := by
  have hss : √(degree d) ^ 2 = degree d := sq_sqrt (degree_pos hd).le
  rw [hecke_one hd, hecke_min hd]
  linear_combination -hss

/-- The window in temperature units: `4πR (T_HP − T_min) = (d − 2)(√q − 1)²`. -/
theorem heat_window (hd : 2 < d) :
    heat d 1 - heat d (1 / √(degree d)) = (d - 2) * (√(degree d) - 1) ^ 2 := by
  have h2 : d - 2 ≠ 0 := by linarith
  have e : ∀ ρ, heat d ρ = (d - 2) * hecke d ρ := fun ρ => by unfold hecke; field_simp
  rw [e, e, ← mul_sub, window_eq_gap_floor hd]

/-- **The ratio of the two temperatures is the time dilation**: `T_min/T_HP = 2√q/(q + 1) = sech η`. -/
theorem temp_ratio (hd : 2 < d) :
    hecke d (1 / √(degree d)) / hecke d 1 = 1 / cosh (rapidity (degree d)) := by
  rw [hecke_min hd, hecke_one hd, sech_rapidity (degree_pos hd)]

/-- **The class–gauge coupling is the black hole's temperature ratio**: at `β*(q)` the one-link SU(2) spin-½ ratio is
`T_min/T_HP`. -/
theorem r1_couplingStar_eq_temp_ratio (hd : 2 < d) :
    r1 (couplingStar (degree d)) = hecke d (1 / √(degree d)) / hecke d 1 := by
  rw [temp_ratio hd]
  exact (couplingStar_spec (one_lt_degree hd)).2

/-- Every Ramanujan matter value is at or below the coldest black hole. -/
theorem matter_le_hecke (hd : 2 < d) {lam ρ : ℝ} (hR : |lam| ≤ 2 * √(degree d)) (hρ : 0 < ρ) :
    lam ≤ hecke d ρ :=
  (le_abs_self lam).trans (hR.trans (ramanujan_le_hecke hd hρ))

/-- The photon's cost per flip: `1/(q + 1) = (d − 2)/(2(d − 1))`. -/
theorem photon_cost (hd : 2 < d) : 1 / (degree d + 1) = (d - 2) / (2 * (d - 1)) := by
  have h2 : d - 2 ≠ 0 := by linarith
  have h1 : d - 1 ≠ 0 := by linarith
  unfold degree
  rw [div_add_one h2, one_div_div]
  congr 1
  ring

end

/-! ## Whole-number degrees: `AdS₅` and `AdS₄` -/

/-- **The degree is a whole number only in `AdS₅` (`q = 2`) and `AdS₄` (`q = 3`).** -/
theorem degree_int {d q : ℤ} (hd : 2 < d) (hq : q * (d - 2) = d) : (d = 4 ∧ q = 2) ∨ (d = 3 ∧ q = 3) := by
  have h : (q - 1) * (d - 2) = 2 := by linear_combination hq
  have hd2 : 0 < d - 2 := by omega
  have hq1 : 0 < q - 1 := by
    by_contra hc
    have := not_lt.mp hc
    nlinarith
  have hle : d - 2 ≤ 2 := by nlinarith
  have hd' : d = 3 ∨ d = 4 := by omega
  rcases hd' with rfl | rfl
  · right; refine ⟨rfl, ?_⟩; linarith
  · left; refine ⟨rfl, ?_⟩; linarith

theorem degree_four : degree 4 = 2 := by norm_num [degree]

theorem degree_three : degree 3 = 3 := by norm_num [degree]

/-- `AdS₅`: `T_min/T_HP = 2√2/3`. -/
theorem temp_ratio_ads5 : hecke 4 (1 / √(degree 4)) / hecke 4 1 = 2 * √2 / 3 := by
  rw [temp_ratio (by norm_num), degree_four, sech_rapidity (by norm_num)]
  norm_num

/-- `AdS₄`: `T_min/T_HP = √3/2`. -/
theorem temp_ratio_ads4 : hecke 3 (1 / √(degree 3)) / hecke 3 1 = √3 / 2 := by
  rw [temp_ratio (by norm_num), degree_three, sech_rapidity (by norm_num)]
  ring

/-- `AdS₅`: the photon's cost per flip is `1/3`, `AdS₄`: `1/4`. -/
theorem photon_cost_ads5 : 1 / (degree 4 + 1) = 1 / 3 := by rw [degree_four]; norm_num

theorem photon_cost_ads4 : 1 / (degree 3 + 1) = 1 / 4 := by rw [degree_three]; norm_num

end RH.HorizonHecke
