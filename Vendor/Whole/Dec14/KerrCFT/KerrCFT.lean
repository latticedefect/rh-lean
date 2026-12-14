import Vendor.Whole.Nov07.KerrComplexTime
import Vendor.Whole.Nov16.Bootstrap
import Vendor.Whole.Dec13.BoostRotation.BoostRotation

/-!
# The Kerr/CFT temperatures of the fabric's black hole are the vacuum boost

On the fabric (`RH.RhoDelta`, `Vendor/Whole/Dec13/RhoDelta/Fabric.lean`) a gluing eigenvalue `λ` at a prime with ward number
`q` is the Kerr hole of mass `M = λ/4` and spin `a = √q/2` (`RH.KerrComplexTime.rp`, `rm`). Its hidden conformal symmetry
(Castro–Maloney–Strominger 2010) has left and right temperatures

  `T_L = (r₊ + r₋)/(4πa)`,  `T_R = (r₊ − r₋)/(4πa)`  (`tL`, `tR`).

On the hole of `λ`:

* `twoPi_tL_hole`: `2πT_L = λ/(2√q)`, at every `λ`;
* `twoPi_tR_hole`: `2πT_R = √(λ² − 4q)/(2√q)` when the horizons are real (`λ² ≥ 4q`);
* `photon_temps`: at the photon `λ = q + 1`, `2π(T_L, T_R) = (cosh η, sinh η)`, `η = ½ log q`, the vacuum boost of
  `RH.BoostRotation`;
* `photon_velocity`: `T_R/T_L = tanh η = (q − 1)/(q + 1)`, the vacuum's velocity;
* `photon_left_inverse`: `1/(2πT_L) = sech η`, the time dilation;
* `edge_temps`: at the Ramanujan edge `λ = 2√q`, `2π(T_L, T_R) = (1, 0)`: `T_L = 1/2π`, the extremal Kerr value, the
  modular self-dual point;
* `frobenius_of_temps`: `√q · 2π(T_L ± T_R)` are the Frobenius pair, the two roots of `X² − λX + q`;
* `left_temp_decay`: for matter `λ = 2√q cos θ` the left temperature against the photon's is `cos θ / cosh η`, the decay
  ratio of `RH.BoostRotation.decay_ratio`.

For `|λ| < 2√q` the hole spins faster than extremal and `T_R` has no physical meaning (the record's `D` clamps the square
root to 0); only `T_L` is stated there.

Source: new-physics `thesis_final` Chapter 4 §4.1.4d addendum, lines 2429–2449 (extremal 4D Kerr has `T_L = 1/2π`, at the
modular self-dual point); the identification of the fabric's hole with the vacuum boost is new here. The temperature formulas
are cited from Castro, Maloney, Strominger, "Hidden conformal symmetry of the Kerr black hole", Phys. Rev. D 82 (2010)
024008; they are definitions here.
-/

set_option autoImplicit false

namespace RH.KerrCFT

open Real RH.KerrComplexTime RH.BoostRotation

/-- The left temperature of the hidden conformal symmetry: `T_L = (r₊ + r₋)/(4πa)`. -/
noncomputable def tL (M a : ℝ) : ℝ := (rp M a + rm M a) / (4 * π * a)

/-- The right temperature: `T_R = (r₊ − r₋)/(4πa)`. -/
noncomputable def tR (M a : ℝ) : ℝ := (rp M a - rm M a) / (4 * π * a)

/-- **The left temperature of the hole of `λ`**: `2πT_L = λ/(2√q)`. -/
theorem twoPi_tL_hole {q : ℝ} (hq : 0 < q) (lam : ℝ) : 2 * π * tL (lam / 4) (√q / 2) = lam / (2 * √q) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  unfold tL rp rm
  field_simp
  ring

/-- `√((λ/4)² − (√q/2)²) = √(λ² − 4q)/4`. -/
theorem hole_D {q lam : ℝ} (hq : 0 < q) : D (lam / 4) (√q / 2) = √(lam ^ 2 - 4 * q) / 4 := by
  have hss : √q ^ 2 = q := sq_sqrt hq.le
  unfold D
  rw [show (lam / 4) ^ 2 - (√q / 2) ^ 2 = (lam ^ 2 - 4 * q) / 4 ^ 2 by rw [div_pow, div_pow, hss]; ring,
    sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4 ^ 2), sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]

/-- **The right temperature of the hole of `λ`**: `2πT_R = √(λ² − 4q)/(2√q)`. -/
theorem twoPi_tR_hole {q : ℝ} (hq : 0 < q) (lam : ℝ) :
    2 * π * tR (lam / 4) (√q / 2) = √(lam ^ 2 - 4 * q) / (2 * √q) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  unfold tR
  rw [show rp (lam / 4) (√q / 2) - rm (lam / 4) (√q / 2) = 2 * D (lam / 4) (√q / 2) by unfold rp rm; ring, hole_D hq]
  field_simp
  ring

/-- **At the photon the temperatures are the vacuum boost**: `2π(T_L, T_R) = (cosh η, sinh η)`. -/
theorem photon_temps {q : ℝ} (hq : 1 < q) :
    2 * π * tL ((q + 1) / 4) (√q / 2) = cosh (rapidity q) ∧
      2 * π * tR ((q + 1) / 4) (√q / 2) = sinh (rapidity q) := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < √q := sqrt_pos.2 hq0
  obtain ⟨h1, h2⟩ := RH.Bootstrap.Kerr.rung_horizons hq
  rw [cosh_rapidity hq0, sinh_rapidity hq0]
  unfold tL tR
  rw [h1, h2]
  constructor <;> (field_simp; ring)

/-- The ratio of the temperatures at the photon is the vacuum's velocity: `T_R/T_L = tanh η = (q − 1)/(q + 1)`. -/
theorem photon_velocity {q : ℝ} (hq : 1 < q) :
    tR ((q + 1) / 4) (√q / 2) / tL ((q + 1) / 4) (√q / 2) = tanh (rapidity q) := by
  obtain ⟨hL, hR⟩ := photon_temps hq
  have hπ : (2 * π) ≠ 0 := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, ← hL, ← hR, mul_div_mul_left _ _ hπ]

/-- The left-moving inverse temperature at the photon is the time dilation: `1/(2πT_L) = sech η`. -/
theorem photon_left_inverse {q : ℝ} (hq : 1 < q) :
    1 / (2 * π * tL ((q + 1) / 4) (√q / 2)) = 2 * √q / (q + 1) := by
  rw [(photon_temps hq).1, cosh_rapidity (by linarith), one_div_div]

/-- **At the Ramanujan edge** `λ = 2√q`: `2πT_L = 1` and `T_R = 0`, the extremal hole at the self-dual point. -/
theorem edge_temps {q : ℝ} (hq : 0 < q) :
    2 * π * tL (2 * √q / 4) (√q / 2) = 1 ∧ tR (2 * √q / 4) (√q / 2) = 0 := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hss : √q ^ 2 = q := sq_sqrt hq.le
  refine ⟨?_, ?_⟩
  · rw [twoPi_tL_hole hq]; field_simp
  · have h := twoPi_tR_hole hq (2 * √q)
    rw [show (2 * √q) ^ 2 - 4 * q = 0 by rw [mul_pow, hss]; ring, sqrt_zero, zero_div] at h
    have hπ : (2 * π) ≠ 0 := by positivity
    exact (mul_eq_zero.1 h).resolve_left hπ

/-- **The temperatures carry the Frobenius pair**: with real horizons, `α = √q · 2π(T_L + T_R)` and
`β = √q · 2π(T_L − T_R)` have `α + β = λ` and `αβ = q`, so they are the two roots of `X² − λX + q`. -/
theorem frobenius_of_temps {q lam : ℝ} (hq : 0 < q) (h : 4 * q ≤ lam ^ 2) :
    let α := √q * (2 * π * tL (lam / 4) (√q / 2) + 2 * π * tR (lam / 4) (√q / 2))
    let β := √q * (2 * π * tL (lam / 4) (√q / 2) - 2 * π * tR (lam / 4) (√q / 2))
    α + β = lam ∧ α * β = q ∧ ∀ x : ℝ, x ^ 2 - lam * x + q = (x - α) * (x - β) := by
  intro α β
  have hs : 0 < √q := sqrt_pos.2 hq
  have hD : √(lam ^ 2 - 4 * q) ^ 2 = lam ^ 2 - 4 * q := sq_sqrt (by linarith)
  have hα : α = lam / 2 + √(lam ^ 2 - 4 * q) / 2 := by
    simp only [α]; rw [twoPi_tL_hole hq, twoPi_tR_hole hq]; field_simp
  have hβ : β = lam / 2 - √(lam ^ 2 - 4 * q) / 2 := by
    simp only [β]; rw [twoPi_tL_hole hq, twoPi_tR_hole hq]; field_simp
  have hsum : α + β = lam := by rw [hα, hβ]; ring
  have hprod : α * β = q := by rw [hα, hβ]; linear_combination (-1 / 4 : ℝ) * hD
  exact ⟨hsum, hprod, fun x => by rw [hα, hβ]; linear_combination (1 / 4 : ℝ) * hD⟩

/-- **Matter's left temperature against the photon's is the decay ratio**: `cos θ / cosh η`. -/
theorem left_temp_decay {q : ℝ} (hq : 0 < q) (θ : ℝ) :
    (2 * π * tL (2 * √q * cos θ / 4) (√q / 2)) / (2 * π * tL ((q + 1) / 4) (√q / 2)) =
      cos θ / cosh (rapidity q) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  rw [twoPi_tL_hole hq, twoPi_tL_hole hq, cosh_rapidity hq]
  have : q + 1 ≠ 0 := by linarith
  field_simp

end RH.KerrCFT
