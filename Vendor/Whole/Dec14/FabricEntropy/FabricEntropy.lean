import Vendor.Whole.Dec14.KerrCFT.KerrCFT
import Vendor.Whole.Dec14.HeckeAngleLaw.HeckeAngleLaw
import Vendor.Whole.Dec14.HorizonHecke.HorizonHecke

/-!
# The entropy and the charged primon gas of the fabric's black hole

Tom, 2026-12-14: "put it all in the tree".

On the fabric a gluing eigenvalue `λ` at a prime with ward number `q` is the Kerr hole of mass `M = λ/4` and spin
`a = √q/2` (`RH.KerrCFT`); its angular momentum is `J = Ma` (`angMom`), its Kerr/CFT central charge `c = 12J` (`charge`,
Guica–Hartman–Song–Strominger), its temperatures `T_L`, `T_R` those of `RH.KerrCFT` (Castro–Maloney–Strominger). Cardy's
formula `S = (π²/3)(c T_L + c T_R)` (`cardy`) and the horizon area `A = 4π(r₊² + a²)` (`area`) are definitions here.

**Absolute values are a convention.** Every absolute entropy below depends on the module's choice `M = λ/4` (with
`G = ħ = 1`) and is not physical; a different scale of `M` and `a` rescales them all. Only the ratios are meaningful:
`S/(2πJ)`, `S₊/S₋`, `S_R/S_L`, and the Plancherel average of `S_L` against the photon's.

## 1. Cardy is the area on the fabric's hole (real horizons, `λ² ≥ 4q`)

* `cardy_eq_area`: `S = (π²/3)(c T_L + c T_R) = π(r₊² + a²) = A/4`;
* `entropyL_cosh`, `entropyR_cosh`: with `λ = 2√q cosh ξ`, `ξ ≥ 0`: `S_L = 2πJ cosh ξ`, `S_R = 2πJ sinh ξ`;
* `cardy_frobenius`: `S = 2πJ · α/√q`, `α = (λ + √(λ² − 4q))/2` the larger Frobenius root (`frobA`);
* `cardy_cosh`, `inner_entropy_cosh`: `S = 2πJ e^ξ`, and the inner horizon's `S₋ = π(r₋² + a²) = 2πJ e^{−ξ}`;
* `entropy_product`: `S₊S₋ = (2πJ)² · αβ/q = (2πJ)²`, the Frobenius product `αβ = q`;
* at the photon `λ = q + 1` (`photon_*`): `S/(2πJ) = √q`, `S₊/S₋ = q`, `S_R/S_L = (q − 1)/(q + 1) = tanh η`;
* at the Ramanujan edge `λ = 2√q` (`edge_entropy`): `S = 2πJ`, `S_R = 0`, `S₊ = S₋` (extremal); this is the thesis's
  closed form `S = 2πJ · r₀/a` at `d = 4`, where extremal Kerr has `r₀ = a`.

## 2. The Plancherel average of `S_L`

`S_L = πλ²/8` at every `λ` (`entropyL_hole`). Over the Hecke angle law of `RH.HeckeAngleLaw`, `⟨λ²⟩ = ⟨a_{p²}⟩ + q = q + 1`
(`average_lam_sq`, from `average_heckePow`), so `⟨S_L⟩/S_L(photon) = 1/(q + 1)` (`average_entropyL_ratio`), the photon's
cost per flip of `RH.HorizonHecke.photon_cost`; in `AdS_{d+1}` it is `(d − 2)/(2(d − 1))` (`average_entropyL_cost`).

## 3. The one-prime charged primon gas

* `gas_hasSum`: `Σ_{m,n ≥ 0} α^m β^n ρ^{m+n} = 1/(1 − (α + β)ρ + αβρ²)` for `‖αρ‖, ‖βρ‖ < 1`, in any complete normed
  field; with `α + β = λ`, `αβ = q` it is `1/(1 − λρ + qρ²)` (`gas_frobenius`); for matter `α, β = √q e^{±iθ}` it
  converges for `|ρ| < 1/√q` (`gas_matter`, sufficiency only), Hartnoll–Yang's eq. (78) at one prime;
* `gas_summable_iff`, `gas_hole`: for real `α ≥ β > 0` and `ρ ≥ 0` it converges exactly when `ρ < 1/α`, the smaller root
  of `1 − λρ + qρ²` (`small_root`): the small hole; on the hole of `λ > 0` with real horizons `(α, β)` is
  (`frobA`, `frobB`);
* `gas_photon`: at the photon `(α, β) = (q, 1)` it converges exactly for `ρ < 1/q`, the small hole at the Hawking–Page
  temperature (`small_hole_at_hawkingPage`, from `RH.HorizonHecke.hecke_exchange`);
* `gas_edge`, `edge_poles_merge`: at the edge `α = β = √q`, `1 − 2√qρ + qρ² = (1 − √qρ)²`, the two poles merge at `1/√q`,
  and the gas converges exactly for `ρ < 1/√q`.

## 4. The CM/BPS attractor point is the complex horizon of the over-extremal hole

* `bpsV_deriv_x`, `bpsV_deriv_y`, `bpsV_critical_iff`: `V(x, y) = (x² + y² − Ax + q)/y` has, for `A² < 4q`, exactly one
  critical point in the upper half plane, `(A/2, √(4q − A²)/2)`, i.e. `z = (A + i√(4q − A²))/2` (`attractor`);
* `attractor_root`, `attractor_normSq`, `attractor_im_pos`, `attractor_polar`: `z² − Az + q = 0`, `|z|² = q`,
  `Im z > 0`, and with `A = 2√q cos θ`, `θ ∈ [0, π]`, `z = √q e^{iθ}`: the Frobenius `α`;
* `complex_horizon`, `overExtremal_iff`: `z/2` solves the Kerr horizon equation `r² − 2Mr + a² = 0` of `M = A/4`,
  `a = √q/2`, which is over-extremal (`|M| < a`) exactly when `A² < 4q`; in the real case `2r₊ = α` (`two_rp_hole`);
* `flow_radial`, `circle_invariant`: under the hyperbolic gradient flow `ż = −y²∇V`,
  `xẋ + yẏ = −y(x² + y² − q)`, so the circle `|z|² = q` is invariant;
* `moore_real`, `moore_overExtremal`: with `D = A² − 4q`, `π√|D| = 2π√q · |2πT_R|`. For real horizons `T_R` is
  `RH.KerrCFT.tR`. Over-extremal, the real `tR` is `0` (the record clamps the square root) and the identity holds with the
  complex `T_R = (r₊ − r₋)/(4πa)` of the complex horizons `z/2`, `z̄/2` (`tRC`), which is purely imaginary.

That `π√|D|` is the entropy of a BPS black hole with charge discriminant `D` (Moore, "Arithmetic and attractors",
hep-th/9807087) is cited, not proved; so is the reading of the BPS flow as a physical attractor flow.

Sources: new-physics `thesis_final` Chapter 4 (`04_substrate/chapter.md`) §4.1.4 lines 709–727 (Kerr/CFT of the cell:
Cardy entropy matching, `c_i` from `J_i`) and §4.1.4d lines 2128–2150 (the `c = 12J` calibration at `d = 4`, GHSS; the
closed forms `S = 2πJ · r₀/a`, `2πT = n_s a/r₀`); `E8_CM_BPS_HARTNOLL_BRIDGE_2026-09-06.md` §4, lines 149–185 (the
potential `V`, its critical point, the invariant circle, Moore cited); `DERIVATION_FROM_HARTNOLL_PRIMON_2026-09-07.md` §A.3,
lines 105–147 (Hartnoll–Yang eqs. (78)–(80), the charged-boson factor at one prime). The identifications on the fabric's
hole (`M = λ/4`, `a = √q/2`) are new here. On `RH.KerrCFT`, `RH.HeckeAngleLaw`, `RH.HorizonHecke` and Mathlib, rh-lean's
pin.
-/

set_option autoImplicit false

namespace RH.FabricEntropy

open Real RH.KerrComplexTime RH.BoostRotation RH.KerrCFT

/-! ## Definitions -/

/-- The angular momentum of the Kerr hole, `J = Ma` (`G = 1`). -/
noncomputable def angMom (M a : ℝ) : ℝ := M * a

/-- The Kerr/CFT central charge, `c = 12J`. -/
noncomputable def charge (M a : ℝ) : ℝ := 12 * angMom M a

/-- The left-moving Cardy entropy, `S_L = (π²/3) c T_L`. -/
noncomputable def entropyL (M a : ℝ) : ℝ := π ^ 2 / 3 * (charge M a * tL M a)

/-- The right-moving Cardy entropy, `S_R = (π²/3) c T_R`. -/
noncomputable def entropyR (M a : ℝ) : ℝ := π ^ 2 / 3 * (charge M a * tR M a)

/-- **Cardy's formula of Kerr/CFT**, `S = (π²/3)(c T_L + c T_R)`, a definition here. -/
noncomputable def cardy (M a : ℝ) : ℝ := π ^ 2 / 3 * (charge M a * tL M a + charge M a * tR M a)

/-- The area of the outer horizon, `A = 4π(r₊² + a²)`. -/
noncomputable def area (M a : ℝ) : ℝ := 4 * π * (rp M a ^ 2 + a ^ 2)

/-- The area of the inner horizon, `4π(r₋² + a²)`. -/
noncomputable def innerArea (M a : ℝ) : ℝ := 4 * π * (rm M a ^ 2 + a ^ 2)

/-- The larger Frobenius root, `α = (λ + √(λ² − 4q))/2`. -/
noncomputable def frobA (q lam : ℝ) : ℝ := (lam + √(lam ^ 2 - 4 * q)) / 2

/-- The smaller Frobenius root, `β = (λ − √(λ² − 4q))/2`. -/
noncomputable def frobB (q lam : ℝ) : ℝ := (lam - √(lam ^ 2 - 4 * q)) / 2

/-! ## 1. Cardy and the area -/

theorem cardy_eq_add (M a : ℝ) : cardy M a = entropyL M a + entropyR M a := by
  unfold cardy entropyL entropyR; ring

/-- `S_L = 2πJ · 2πT_L`. -/
theorem entropyL_eq (M a : ℝ) : entropyL M a = 2 * π * angMom M a * (2 * π * tL M a) := by
  unfold entropyL charge; ring

/-- `S_R = 2πJ · 2πT_R`. -/
theorem entropyR_eq (M a : ℝ) : entropyR M a = 2 * π * angMom M a * (2 * π * tR M a) := by
  unfold entropyR charge; ring

/-- `S = 2πJ · 2π(T_L + T_R)`. -/
theorem cardy_eq (M a : ℝ) : cardy M a = 2 * π * angMom M a * (2 * π * tL M a + 2 * π * tR M a) := by
  unfold cardy charge; ring

/-- `S = A/4 = π(r₊² + a²)`. -/
theorem area_div_four (M a : ℝ) : area M a / 4 = π * (rp M a ^ 2 + a ^ 2) := by
  unfold area; ring

theorem frob_add (q lam : ℝ) : frobA q lam + frobB q lam = lam := by
  unfold frobA frobB; ring

theorem frob_mul {q lam : ℝ} (h : 4 * q ≤ lam ^ 2) : frobA q lam * frobB q lam = q := by
  have hD : √(lam ^ 2 - 4 * q) ^ 2 = lam ^ 2 - 4 * q := sq_sqrt (by linarith)
  unfold frobA frobB
  linear_combination (-1 / 4 : ℝ) * hD

/-- `α = √q · 2π(T_L + T_R)`: the Frobenius root of `RH.KerrCFT.frobenius_of_temps`. -/
theorem frobA_eq_temps {q : ℝ} (hq : 0 < q) (lam : ℝ) :
    frobA q lam = √q * (2 * π * tL (lam / 4) (√q / 2) + 2 * π * tR (lam / 4) (√q / 2)) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  rw [twoPi_tL_hole hq, twoPi_tR_hole hq]
  unfold frobA
  field_simp

/-- The outer horizon of the hole of `λ` is half the larger Frobenius root: `r₊ = α/2`. -/
theorem rp_hole {q : ℝ} (hq : 0 < q) (lam : ℝ) : rp (lam / 4) (√q / 2) = frobA q lam / 2 := by
  unfold rp frobA; rw [hole_D hq]; ring

/-- `2r₊ = α`. -/
theorem two_rp_hole {q : ℝ} (hq : 0 < q) (lam : ℝ) : 2 * rp (lam / 4) (√q / 2) = frobA q lam := by
  rw [rp_hole hq]; ring

/-- The inner horizon is half the smaller Frobenius root: `r₋ = β/2`. -/
theorem rm_hole {q : ℝ} (hq : 0 < q) (lam : ℝ) : rm (lam / 4) (√q / 2) = frobB q lam / 2 := by
  unfold rm frobB; rw [hole_D hq]; ring

/-- `2πJ = πλ√q/4` on the hole of `λ`. -/
theorem twoPi_angMom_hole (q lam : ℝ) : 2 * π * angMom (lam / 4) (√q / 2) = π * lam * √q / 4 := by
  unfold angMom; ring

/-- **The left Cardy entropy of the hole of `λ`**: `S_L = πλ²/8`, at every `λ`. -/
theorem entropyL_hole {q : ℝ} (hq : 0 < q) (lam : ℝ) : entropyL (lam / 4) (√q / 2) = π * lam ^ 2 / 8 := by
  have hs : 0 < √q := sqrt_pos.2 hq
  rw [entropyL_eq, twoPi_tL_hole hq, twoPi_angMom_hole]
  field_simp
  ring

/-- **The right Cardy entropy of the hole of `λ`**: `S_R = πλ√(λ² − 4q)/8`. -/
theorem entropyR_hole {q : ℝ} (hq : 0 < q) (lam : ℝ) :
    entropyR (lam / 4) (√q / 2) = π * lam * √(lam ^ 2 - 4 * q) / 8 := by
  have hs : 0 < √q := sqrt_pos.2 hq
  rw [entropyR_eq, twoPi_tR_hole hq, twoPi_angMom_hole]
  field_simp
  ring

/-- `π(r₊² + a²) = πλα/4` with real horizons. -/
theorem outer_entropy_hole {q lam : ℝ} (hq : 0 < q) (h : 4 * q ≤ lam ^ 2) :
    area (lam / 4) (√q / 2) / 4 = π * lam * frobA q lam / 4 := by
  have hss : √q ^ 2 = q := sq_sqrt hq.le
  have hD : √(lam ^ 2 - 4 * q) ^ 2 = lam ^ 2 - 4 * q := sq_sqrt (by linarith)
  rw [area_div_four, rp_hole hq]
  unfold frobA
  linear_combination (π / 16) * hD + (π / 4) * hss

/-- `π(r₋² + a²) = πλβ/4` with real horizons. -/
theorem inner_entropy_hole {q lam : ℝ} (hq : 0 < q) (h : 4 * q ≤ lam ^ 2) :
    innerArea (lam / 4) (√q / 2) / 4 = π * lam * frobB q lam / 4 := by
  have hss : √q ^ 2 = q := sq_sqrt hq.le
  have hD : √(lam ^ 2 - 4 * q) ^ 2 = lam ^ 2 - 4 * q := sq_sqrt (by linarith)
  unfold innerArea
  rw [rm_hole hq]
  unfold frobB
  linear_combination (π / 16) * hD + (π / 4) * hss

/-- **Cardy is the area on the fabric's hole**: with real horizons (`λ² ≥ 4q`),
`(π²/3)(c T_L + c T_R) = A/4 = π(r₊² + a²)`, `c = 12J`, `M = λ/4`, `a = √q/2`. -/
theorem cardy_eq_area {q lam : ℝ} (hq : 0 < q) (h : 4 * q ≤ lam ^ 2) :
    cardy (lam / 4) (√q / 2) = area (lam / 4) (√q / 2) / 4 ∧
      area (lam / 4) (√q / 2) / 4 = π * (rp (lam / 4) (√q / 2) ^ 2 + (√q / 2) ^ 2) := by
  refine ⟨?_, area_div_four _ _⟩
  have hs : 0 < √q := sqrt_pos.2 hq
  rw [outer_entropy_hole hq h, cardy_eq, twoPi_tL_hole hq, twoPi_tR_hole hq, twoPi_angMom_hole]
  unfold frobA
  field_simp

/-- **The entropy per unit of spin is the Frobenius root over `√q`**: `S = 2πJ · α/√q`. With real horizons `α` is the
larger root of `X² − λX + q`; below the edge both sides carry the record's clamped square root and `α` is only `λ/2`. -/
theorem cardy_frobenius {q : ℝ} (hq : 0 < q) (lam : ℝ) :
    cardy (lam / 4) (√q / 2) = 2 * π * angMom (lam / 4) (√q / 2) * (frobA q lam / √q) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  rw [cardy_eq, frobA_eq_temps hq]
  field_simp

/-- **The inner horizon's entropy** is `2πJ · β/√q` (real horizons). -/
theorem inner_entropy_frobenius {q lam : ℝ} (hq : 0 < q) (h : 4 * q ≤ lam ^ 2) :
    innerArea (lam / 4) (√q / 2) / 4 = 2 * π * angMom (lam / 4) (√q / 2) * (frobB q lam / √q) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  rw [inner_entropy_hole hq h, twoPi_angMom_hole]
  field_simp

/-- **The product of the two horizon entropies is `(2πJ)²`**: `S₊S₋ = (2πJ)² · αβ/q` and `αβ = q`. -/
theorem entropy_product {q lam : ℝ} (hq : 0 < q) (h : 4 * q ≤ lam ^ 2) :
    area (lam / 4) (√q / 2) / 4 * (innerArea (lam / 4) (√q / 2) / 4) =
        (2 * π * angMom (lam / 4) (√q / 2)) ^ 2 * (frobA q lam * frobB q lam / q) ∧
      frobA q lam * frobB q lam = q ∧
      area (lam / 4) (√q / 2) / 4 * (innerArea (lam / 4) (√q / 2) / 4) =
        (2 * π * angMom (lam / 4) (√q / 2)) ^ 2 := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hss : √q ^ 2 = q := sq_sqrt hq.le
  have h1 : area (lam / 4) (√q / 2) / 4 * (innerArea (lam / 4) (√q / 2) / 4) =
      (2 * π * angMom (lam / 4) (√q / 2)) ^ 2 * (frobA q lam * frobB q lam / q) := by
    rw [(cardy_eq_area hq h).1.symm, cardy_frobenius hq, inner_entropy_frobenius hq h]
    field_simp
    rw [hss]
    ring
  refine ⟨h1, frob_mul h, ?_⟩
  rw [h1, frob_mul h, div_self hq.ne', mul_one]

/-- With `λ = 2√q cosh ξ`, `ξ ≥ 0`: `√(λ² − 4q) = 2√q sinh ξ`. -/
theorem sqrt_disc_cosh {q ξ : ℝ} (hq : 0 < q) (hξ : 0 ≤ ξ) :
    √((2 * √q * cosh ξ) ^ 2 - 4 * q) = 2 * √q * sinh ξ := by
  have hss : √q ^ 2 = q := sq_sqrt hq.le
  have hsh : 0 ≤ sinh ξ := sinh_nonneg_iff.2 hξ
  rw [show (2 * √q * cosh ξ) ^ 2 - 4 * q = (2 * √q * sinh ξ) ^ 2 by
    rw [mul_pow, mul_pow, hss, mul_pow, mul_pow, hss, cosh_sq]; ring]
  exact sqrt_sq (by positivity)

/-- **The left entropy is the boost's `cosh`**: with `λ = 2√q cosh ξ`, `S_L = 2πJ cosh ξ`. -/
theorem entropyL_cosh {q ξ : ℝ} (hq : 0 < q) :
    entropyL (2 * √q * cosh ξ / 4) (√q / 2) = 2 * π * angMom (2 * √q * cosh ξ / 4) (√q / 2) * cosh ξ := by
  have hs : 0 < √q := sqrt_pos.2 hq
  rw [entropyL_eq, twoPi_tL_hole hq]
  field_simp

/-- **The right entropy is the boost's `sinh`**: with `λ = 2√q cosh ξ`, `ξ ≥ 0`, `S_R = 2πJ sinh ξ`. -/
theorem entropyR_cosh {q ξ : ℝ} (hq : 0 < q) (hξ : 0 ≤ ξ) :
    entropyR (2 * √q * cosh ξ / 4) (√q / 2) = 2 * π * angMom (2 * √q * cosh ξ / 4) (√q / 2) * sinh ξ := by
  have hs : 0 < √q := sqrt_pos.2 hq
  rw [entropyR_eq, twoPi_tR_hole hq, sqrt_disc_cosh hq hξ]
  field_simp

theorem frobA_cosh {q ξ : ℝ} (hq : 0 < q) (hξ : 0 ≤ ξ) : frobA q (2 * √q * cosh ξ) = √q * exp ξ := by
  unfold frobA; rw [sqrt_disc_cosh hq hξ, ← cosh_add_sinh]; ring

theorem frobB_cosh {q ξ : ℝ} (hq : 0 < q) (hξ : 0 ≤ ξ) : frobB q (2 * √q * cosh ξ) = √q * exp (-ξ) := by
  unfold frobB; rw [sqrt_disc_cosh hq hξ, ← cosh_sub_sinh]; ring

theorem four_q_le_cosh {q ξ : ℝ} (hq : 0 < q) : 4 * q ≤ (2 * √q * cosh ξ) ^ 2 := by
  have hss : √q ^ 2 = q := sq_sqrt hq.le
  have hc : 1 ≤ cosh ξ ^ 2 := by nlinarith [one_le_cosh ξ]
  rw [mul_pow, mul_pow, hss]
  nlinarith

/-- **The outer entropy is `2πJ e^ξ`.** -/
theorem cardy_cosh {q ξ : ℝ} (hq : 0 < q) (hξ : 0 ≤ ξ) :
    cardy (2 * √q * cosh ξ / 4) (√q / 2) = 2 * π * angMom (2 * √q * cosh ξ / 4) (√q / 2) * exp ξ := by
  have hs : 0 < √q := sqrt_pos.2 hq
  rw [cardy_frobenius hq, frobA_cosh hq hξ]
  field_simp

/-- **The inner horizon's entropy is `2πJ e^{−ξ}`.** -/
theorem inner_entropy_cosh {q ξ : ℝ} (hq : 0 < q) (hξ : 0 ≤ ξ) :
    innerArea (2 * √q * cosh ξ / 4) (√q / 2) / 4 =
      2 * π * angMom (2 * √q * cosh ξ / 4) (√q / 2) * exp (-ξ) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  rw [inner_entropy_frobenius hq (four_q_le_cosh hq), frobB_cosh hq hξ]
  field_simp

/-! ### At the photon -/

/-- At the photon `λ = q + 1` the Frobenius pair is `(q, 1)`. -/
theorem frob_photon {q : ℝ} (hq : 1 ≤ q) : frobA q (q + 1) = q ∧ frobB q (q + 1) = 1 := by
  have h : √((q + 1) ^ 2 - 4 * q) = q - 1 := by
    rw [show (q + 1) ^ 2 - 4 * q = (q - 1) ^ 2 by ring]; exact sqrt_sq (by linarith)
  unfold frobA frobB
  rw [h]
  constructor <;> ring

theorem four_q_le_photon (q : ℝ) : 4 * q ≤ (q + 1) ^ 2 := by nlinarith [sq_nonneg (q - 1)]

/-- **At the photon the entropy per unit of spin is `√q`**: `S/(2πJ) = √q`. -/
theorem photon_entropy_per_spin {q : ℝ} (hq : 1 ≤ q) :
    cardy ((q + 1) / 4) (√q / 2) / (2 * π * angMom ((q + 1) / 4) (√q / 2)) = √q := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < √q := sqrt_pos.2 hq0
  have hss : √q ^ 2 = q := sq_sqrt hq0.le
  have hJ : 2 * π * angMom ((q + 1) / 4) (√q / 2) ≠ 0 := by
    rw [twoPi_angMom_hole]; have : 0 < q + 1 := by linarith
    positivity
  rw [cardy_frobenius hq0, (frob_photon hq).1, mul_div_cancel_left₀ _ hJ]
  rw [div_eq_iff hs.ne', ← sq, hss]

/-- **At the photon the two horizon entropies are in the ratio `q`**: `S₊/S₋ = q`. -/
theorem photon_horizon_ratio {q : ℝ} (hq : 1 ≤ q) :
    (area ((q + 1) / 4) (√q / 2) / 4) / (innerArea ((q + 1) / 4) (√q / 2) / 4) = q := by
  have hq0 : 0 < q := by linarith
  rw [outer_entropy_hole hq0 (four_q_le_photon q), inner_entropy_hole hq0 (four_q_le_photon q),
    (frob_photon hq).1, (frob_photon hq).2]
  have : 0 < q + 1 := by linarith
  field_simp

/-- **At the photon `S_R/S_L = (q − 1)/(q + 1)`**, the vacuum's velocity `tanh η`. -/
theorem photon_right_left {q : ℝ} (hq : 1 ≤ q) :
    entropyR ((q + 1) / 4) (√q / 2) / entropyL ((q + 1) / 4) (√q / 2) = (q - 1) / (q + 1) ∧
      (q - 1) / (q + 1) = tanh (rapidity q) := by
  have hq0 : 0 < q := by linarith
  refine ⟨?_, (tanh_rapidity hq0).symm⟩
  have h : √((q + 1) ^ 2 - 4 * q) = q - 1 := by
    rw [show (q + 1) ^ 2 - 4 * q = (q - 1) ^ 2 by ring]; exact sqrt_sq (by linarith)
  rw [entropyR_hole hq0, entropyL_hole hq0, h]
  have : 0 < q + 1 := by linarith
  field_simp

/-- At the photon the outer entropy is `πq(q + 1)/4` (an absolute value: convention-dependent). -/
theorem photon_entropy {q : ℝ} (hq : 1 ≤ q) : cardy ((q + 1) / 4) (√q / 2) = π * q * (q + 1) / 4 := by
  have hq0 : 0 < q := by linarith
  rw [(cardy_eq_area hq0 (four_q_le_photon q)).1, outer_entropy_hole hq0 (four_q_le_photon q), (frob_photon hq).1]
  ring

/-! ### At the Ramanujan edge -/

/-- **At the edge `λ = 2√q` the hole is extremal**: `S = 2πJ`, `S_R = 0`, and the two horizons have one area. -/
theorem edge_entropy {q : ℝ} (hq : 0 < q) :
    cardy (2 * √q / 4) (√q / 2) = 2 * π * angMom (2 * √q / 4) (√q / 2) ∧
      entropyR (2 * √q / 4) (√q / 2) = 0 ∧
      area (2 * √q / 4) (√q / 2) = innerArea (2 * √q / 4) (√q / 2) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hss : √q ^ 2 = q := sq_sqrt hq.le
  have h0 : √((2 * √q) ^ 2 - 4 * q) = 0 := by
    rw [show (2 * √q) ^ 2 - 4 * q = 0 by rw [mul_pow, hss]; ring, sqrt_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [cardy_frobenius hq]
    unfold frobA
    rw [h0]
    field_simp
    ring
  · rw [entropyR_eq, (edge_temps hq).2, mul_zero, mul_zero]
  · unfold area innerArea
    rw [rp_hole hq, rm_hole hq]
    unfold frobA frobB
    rw [h0]
    ring

/-! ## 2. The Plancherel average of `S_L` -/

open RH.HeckeAngleLaw in
/-- **The average of `λ²` over the Hecke angle law**: `∫ (2√q cos θ)² dμ_q = q + 1`, from `⟨a_{p²}⟩ = 1` and the mass. -/
theorem average_lam_sq {q : ℝ} (hq : 1 < q) :
    ∫ θ in (0 : ℝ)..π, (2 * √q * cos θ) ^ 2 * plancherel q θ = q + 1 := by
  have hc : Continuous (plancherel q) := continuous_law (abs_inv_lt_one hq)
  have e : (fun θ => (2 * √q * cos θ) ^ 2 * plancherel q θ) =
      fun θ => heckePow q (2 * √q * cos θ) 2 * plancherel q θ + q * plancherel q θ := by
    funext θ
    simp only [heckePow]
    ring
  rw [e, intervalIntegral.integral_add, intervalIntegral.integral_const_mul, average_heckePow hq,
    plancherel_mass hq, if_pos (by decide)]
  · ring
  · apply Continuous.intervalIntegrable
    simp only [heckePow]
    fun_prop
  · exact (hc.const_smul q).intervalIntegrable _ _

/-- `S_L` of matter `λ = 2√q cos θ` is `π(2√q cos θ)²/8`. -/
theorem entropyL_matter {q : ℝ} (hq : 0 < q) (θ : ℝ) :
    entropyL (2 * √q * cos θ / 4) (√q / 2) = π / 8 * (2 * √q * cos θ) ^ 2 := by
  rw [entropyL_hole hq]; ring

open RH.HeckeAngleLaw in
/-- **The Plancherel average of the left entropy**: `∫ S_L(2√q cos θ) dμ_q = π(q + 1)/8`. -/
theorem average_entropyL {q : ℝ} (hq : 1 < q) :
    ∫ θ in (0 : ℝ)..π, entropyL (2 * √q * cos θ / 4) (√q / 2) * plancherel q θ = π * (q + 1) / 8 := by
  have hq0 : 0 < q := by linarith
  have e : (fun θ => entropyL (2 * √q * cos θ / 4) (√q / 2) * plancherel q θ) =
      fun θ => π / 8 * ((2 * √q * cos θ) ^ 2 * plancherel q θ) := by
    funext θ; rw [entropyL_matter hq0]; ring
  rw [e, intervalIntegral.integral_const_mul, average_lam_sq hq]
  ring

open RH.HeckeAngleLaw in
/-- **The average left entropy against the photon's is the photon's cost per flip**:
`⟨S_L⟩_{μ_q} / S_L(q + 1) = 1/(q + 1)`. -/
theorem average_entropyL_ratio {q : ℝ} (hq : 1 < q) :
    (∫ θ in (0 : ℝ)..π, entropyL (2 * √q * cos θ / 4) (√q / 2) * plancherel q θ) /
      entropyL ((q + 1) / 4) (√q / 2) = 1 / (q + 1) := by
  have hq0 : 0 < q := by linarith
  rw [average_entropyL hq, entropyL_hole hq0]
  have : 0 < q + 1 := by linarith
  have hπ := pi_pos
  field_simp

open RH.HeckeAngleLaw RH.HorizonHecke in
/-- In `AdS_{d+1}` (`q = d/(d − 2)`, `RH.HorizonHecke`) the ratio is `(d − 2)/(2(d − 1))`. -/
theorem average_entropyL_cost {d : ℝ} (hd : 2 < d) :
    (∫ θ in (0 : ℝ)..π, entropyL (2 * √(degree d) * cos θ / 4) (√(degree d) / 2) * plancherel (degree d) θ) /
      entropyL ((degree d + 1) / 4) (√(degree d) / 2) = (d - 2) / (2 * (d - 1)) := by
  rw [average_entropyL_ratio (one_lt_degree hd), photon_cost hd]

/-! ## 3. The one-prime charged primon gas -/

/-- The one-prime charged primon gas, term by term: `α^m β^n ρ^{m+n}` (Hartnoll–Yang eq. (78) with `α, β` the Frobenius
pair and `ρ` the Boltzmann factor). -/
def gas {K : Type*} [Monoid K] (α β ρ : K) (p : ℕ × ℕ) : K := α ^ p.1 * β ^ p.2 * ρ ^ (p.1 + p.2)

/-- The Hecke factor splits over the two poles: `1 − (α + β)ρ + αβρ² = (1 − αρ)(1 − βρ)`. -/
theorem hecke_factor_split {K : Type*} [CommRing K] (α β ρ : K) :
    1 - (α + β) * ρ + α * β * ρ ^ 2 = (1 - α * ρ) * (1 - β * ρ) := by ring

/-- **The one-prime charged gas sums to the inverse Hecke factor**: for `‖αρ‖ < 1`, `‖βρ‖ < 1`,
`Σ_{m,n} α^m β^n ρ^{m+n} = 1/(1 − (α + β)ρ + αβρ²)`. -/
theorem gas_hasSum {K : Type*} [NormedField K] [CompleteSpace K] {α β ρ : K} (hα : ‖α * ρ‖ < 1)
    (hβ : ‖β * ρ‖ < 1) : HasSum (gas α β ρ) (1 / (1 - (α + β) * ρ + α * β * ρ ^ 2)) := by
  have e : gas α β ρ = fun p : ℕ × ℕ => (α * ρ) ^ p.1 * (β * ρ) ^ p.2 := by
    funext p; simp only [gas, mul_pow, pow_add]; ring
  have hs : Summable fun p : ℕ × ℕ => (α * ρ) ^ p.1 * (β * ρ) ^ p.2 :=
    summable_mul_of_summable_norm (by simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hα)
      (by simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hβ)
  have hα1 : 1 - α * ρ ≠ 0 := fun h => by
    rw [sub_eq_zero] at h; rw [← h, norm_one] at hα; exact lt_irrefl _ hα
  have hβ1 : 1 - β * ρ ≠ 0 := fun h => by
    rw [sub_eq_zero] at h; rw [← h, norm_one] at hβ; exact lt_irrefl _ hβ
  rw [e, hecke_factor_split, one_div, mul_inv]
  exact (hasSum_geometric_of_norm_lt_one hα).mul (hasSum_geometric_of_norm_lt_one hβ) hs

/-- **With the Frobenius pair** (`α + β = λ`, `αβ = q`) the gas is `1/(1 − λρ + qρ²)`, the inverse Hecke factor. -/
theorem gas_frobenius {K : Type*} [NormedField K] [CompleteSpace K] {α β ρ lam q : K} (hsum : α + β = lam)
    (hprod : α * β = q) (hα : ‖α * ρ‖ < 1) (hβ : ‖β * ρ‖ < 1) :
    HasSum (gas α β ρ) (1 / (1 - lam * ρ + q * ρ ^ 2)) := by
  rw [← hsum, ← hprod]; exact gas_hasSum hα hβ

/-- **Matter at one prime**: for `α, β = √q e^{±iθ}` and `|ρ| < 1/√q` the gas is `1/(1 − 2√q cos θ ρ + qρ²)`. -/
theorem gas_matter {q : ℝ} (hq : 0 < q) (θ : ℝ) {ρ : ℂ} (hρ : ‖ρ‖ < 1 / √q) :
    HasSum (gas ((√q : ℂ) * Complex.exp (θ * Complex.I)) ((√q : ℂ) * Complex.exp (-(θ * Complex.I))) ρ)
      (1 / (1 - ((2 * √q * cos θ : ℝ) : ℂ) * ρ + (q : ℂ) * ρ ^ 2)) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hss : ((√q : ℝ) : ℂ) ^ 2 = q := by rw [← Complex.ofReal_pow, sq_sqrt hq.le]
  have hnorm : ∀ z : ℂ, ‖z‖ = 1 → ‖(√q : ℂ) * z * ρ‖ < 1 := by
    intro z hz
    rw [norm_mul, norm_mul, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, mul_one]
    rw [lt_div_iff₀ hs] at hρ
    linarith
  have h1 : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have h2 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
    rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-θ)
  apply gas_frobenius _ _ (hnorm _ h1) (hnorm _ h2)
  · rw [← mul_add, show -((θ : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I by ring, ← Complex.two_cos]
    push_cast
    ring
  · rw [show (√q : ℂ) * Complex.exp (θ * Complex.I) * ((√q : ℂ) * Complex.exp (-(θ * Complex.I))) =
        (√q : ℂ) ^ 2 * (Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I))) by ring,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one, hss]

/-- The smaller pole is `1/α`: it is a root of `1 − λρ + qρ²`. -/
theorem small_root {α β : ℝ} (hα : α ≠ 0) : 1 - (α + β) * (1 / α) + α * β * (1 / α) ^ 2 = 0 := by
  field_simp; ring

/-- **For a real pair `α ≥ β > 0` the gas converges exactly below the small pole**: for `ρ ≥ 0`,
`Σ α^m β^n ρ^{m+n} < ∞ ↔ ρ < 1/α`. -/
theorem gas_summable_iff {α β ρ : ℝ} (hβ : 0 < β) (hαβ : β ≤ α) (hρ : 0 ≤ ρ) :
    Summable (gas α β ρ) ↔ ρ < 1 / α := by
  have hα : 0 < α := hβ.trans_le hαβ
  rw [lt_div_iff₀ hα]
  constructor
  · intro h
    have h' : Summable fun m : ℕ => gas α β ρ (m, 0) :=
      h.comp_injective (fun a b hab => by simpa using hab)
    have h'' : Summable fun m : ℕ => (α * ρ) ^ m := by
      refine h'.congr fun m => ?_
      simp [gas, mul_pow]
    rw [summable_geometric_iff_norm_lt_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h''
    linarith [mul_comm α ρ]
  · intro h
    have h1 : α * ρ < 1 := by linarith [mul_comm α ρ]
    have h2 : β * ρ ≤ α * ρ := mul_le_mul_of_nonneg_right hαβ hρ
    refine (gas_hasSum ?_ ?_).summable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact h1
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith

/-- For `λ > 0` the smaller Frobenius root is positive. -/
theorem frobB_pos {q lam : ℝ} (hq : 0 < q) (hl : 0 < lam) : 0 < frobB q lam := by
  unfold frobB
  have : √(lam ^ 2 - 4 * q) < lam := by
    rw [sqrt_lt' hl]; linarith
  linarith

/-- **The gas of the hole of `λ`** (real horizons, `λ > 0`, `ρ ≥ 0`): it converges exactly for `ρ < 1/α`, the small
pole, and there sums to `1/(1 − λρ + qρ²)`. -/
theorem gas_hole {q lam ρ : ℝ} (hq : 0 < q) (hl : 0 < lam) (h : 4 * q ≤ lam ^ 2) (hρ : 0 ≤ ρ) :
    (Summable (gas (frobA q lam) (frobB q lam) ρ) ↔ ρ < 1 / frobA q lam) ∧
      (ρ < 1 / frobA q lam →
        HasSum (gas (frobA q lam) (frobB q lam) ρ) (1 / (1 - lam * ρ + q * ρ ^ 2))) := by
  have hB := frobB_pos hq hl
  have hBA : frobB q lam ≤ frobA q lam := by
    unfold frobA frobB; linarith [sqrt_nonneg (lam ^ 2 - 4 * q)]
  have hA : 0 < frobA q lam := hB.trans_le hBA
  refine ⟨gas_summable_iff hB hBA hρ, fun hr => ?_⟩
  have h1 : frobA q lam * ρ < 1 := by rwa [lt_div_iff₀ hA, mul_comm] at hr
  have h2 : frobB q lam * ρ ≤ frobA q lam * ρ := mul_le_mul_of_nonneg_right hBA hρ
  exact gas_frobenius (frob_add q lam) (frob_mul h)
    (by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA.le hρ)]; exact h1)
    (by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hB.le hρ)]; linarith)

/-- **At the photon the gas converges exactly for `ρ < 1/q`**, and sums to `1/(1 − (q + 1)ρ + qρ²)` there. -/
theorem gas_photon {q ρ : ℝ} (hq : 1 ≤ q) (hρ : 0 ≤ ρ) :
    (Summable (gas q 1 ρ) ↔ ρ < 1 / q) ∧
      (ρ < 1 / q → HasSum (gas q 1 ρ) (1 / (1 - (q + 1) * ρ + q * ρ ^ 2))) := by
  have hq0 : 0 < q := by linarith
  refine ⟨gas_summable_iff one_pos hq hρ, fun h => ?_⟩
  have h1 : q * ρ < 1 := by rwa [lt_div_iff₀ hq0, mul_comm] at h
  have h2 : 1 * ρ ≤ q * ρ := mul_le_mul_of_nonneg_right hq hρ
  have := gas_hasSum (K := ℝ) (α := q) (β := 1) (ρ := ρ)
    (by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact h1)
    (by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith)
  simpa using this

open RH.HorizonHecke in
/-- **The small pole at the photon is the small hole at the Hawking–Page temperature**: in `AdS_{d+1}`, `q = d/(d − 2)`,
the radius `ρ = 1/q` has the Hawking–Page temperature `λ = q + 1` (`RH.HorizonHecke.hecke_exchange`). -/
theorem small_hole_at_hawkingPage {d : ℝ} (hd : 2 < d) : hecke d (1 / degree d) = degree d + 1 := by
  have h := hecke_exchange hd (ρ := 1) one_ne_zero
  rw [mul_one, hecke_one hd] at h
  exact h

/-- **At the edge the two poles merge at `1/√q`**: `1 − 2√qρ + qρ² = (1 − √qρ)²`, and the real Frobenius roots coincide
exactly at `λ² = 4q`. -/
theorem edge_poles_merge {q : ℝ} (hq : 0 < q) :
    (∀ ρ : ℝ, 1 - 2 * √q * ρ + q * ρ ^ 2 = (1 - √q * ρ) ^ 2) ∧
      frobA q (2 * √q) = √q ∧ frobB q (2 * √q) = √q ∧
      (∀ lam : ℝ, 4 * q ≤ lam ^ 2 → (frobA q lam = frobB q lam ↔ lam ^ 2 = 4 * q)) := by
  have hss : √q ^ 2 = q := sq_sqrt hq.le
  have h0 : √((2 * √q) ^ 2 - 4 * q) = 0 := by
    rw [show (2 * √q) ^ 2 - 4 * q = 0 by rw [mul_pow, hss]; ring, sqrt_zero]
  refine ⟨fun ρ => by linear_combination (-ρ ^ 2) * hss, ?_, ?_, fun lam h => ?_⟩
  · unfold frobA; rw [h0]; ring
  · unfold frobB; rw [h0]; ring
  · unfold frobA frobB
    constructor
    · intro he
      have : √(lam ^ 2 - 4 * q) = 0 := by linarith
      rw [sqrt_eq_zero (by linarith)] at this
      linarith
    · intro he
      rw [show lam ^ 2 - 4 * q = 0 by linarith, sqrt_zero]
      ring

/-- **At the edge the gas converges exactly for `ρ < 1/√q`.** -/
theorem gas_edge {q ρ : ℝ} (hq : 0 < q) (hρ : 0 ≤ ρ) : Summable (gas (√q) (√q) ρ) ↔ ρ < 1 / √q :=
  gas_summable_iff (sqrt_pos.2 hq) le_rfl hρ

/-! ## 4. The CM/BPS attractor point is the complex horizon of the over-extremal hole -/

/-- The BPS potential of a positive binary charge form `[1, −A, q]` on the upper half plane:
`V(x, y) = (x² + y² − Ax + q)/y`. -/
noncomputable def bpsV (A q x y : ℝ) : ℝ := (x ^ 2 + y ^ 2 - A * x + q) / y

theorem bpsV_deriv_x (A q x y : ℝ) : HasDerivAt (fun x => bpsV A q x y) ((2 * x - A) / y) x := by
  unfold bpsV
  have h : HasDerivAt (fun x : ℝ => x ^ 2 + y ^ 2 - A * x + q) (2 * x - A) x :=
    ((((hasDerivAt_id' (x := x)).fun_pow 2).add_const (y ^ 2)).fun_sub
      ((hasDerivAt_id' (x := x)).const_mul A)).add_const q |>.congr_deriv (by norm_num)
  exact h.div_const y

theorem bpsV_deriv_y (A q x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun y => bpsV A q x y) ((y ^ 2 - x ^ 2 + A * x - q) / y ^ 2) y := by
  unfold bpsV
  have hn : HasDerivAt (fun y : ℝ => x ^ 2 + y ^ 2 - A * x + q) (2 * y) y :=
    ((((hasDerivAt_id' (x := y)).fun_pow 2).const_add (x ^ 2)).sub_const (A * x)).add_const q
      |>.congr_deriv (by norm_num)
  exact (hn.fun_div (hasDerivAt_id' (x := y)) hy).congr_deriv (by ring)

/-- **The critical point of the BPS potential**: for `A² < 4q` and `y > 0`, both partial derivatives vanish exactly at
`(A/2, √(4q − A²)/2)`. -/
theorem bpsV_critical_iff {A q x y : ℝ} (hy : 0 < y) (hA : A ^ 2 < 4 * q) :
    ((2 * x - A) / y = 0 ∧ (y ^ 2 - x ^ 2 + A * x - q) / y ^ 2 = 0) ↔
      x = A / 2 ∧ y = √(4 * q - A ^ 2) / 2 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x = A / 2 := by
      rcases div_eq_zero_iff.1 h1 with h | h
      · linarith
      · linarith
    have h2' : y ^ 2 - x ^ 2 + A * x - q = 0 := by
      rcases div_eq_zero_iff.1 h2 with h | h
      · exact h
      · exact absurd h (by positivity)
    refine ⟨hx, ?_⟩
    subst hx
    rw [show 4 * q - A ^ 2 = (2 * y) ^ 2 by linarith, sqrt_sq (by linarith)]
    ring
  · rintro ⟨rfl, rfl⟩
    have hs : √(4 * q - A ^ 2) ^ 2 = 4 * q - A ^ 2 := sq_sqrt (by linarith)
    refine ⟨by rw [div_eq_zero_iff]; left; ring, ?_⟩
    rw [div_eq_zero_iff]
    left
    linear_combination (1 / 4 : ℝ) * hs

/-- The attractor point `z = (A + i√(4q − A²))/2`. -/
noncomputable def attractor (A q : ℝ) : ℂ := ⟨A / 2, √(4 * q - A ^ 2) / 2⟩

/-- **The attractor point is a Frobenius root**: `z² − Az + q = 0`. -/
theorem attractor_root {A q : ℝ} (hA : A ^ 2 ≤ 4 * q) :
    attractor A q ^ 2 - (A : ℂ) * attractor A q + (q : ℂ) = 0 := by
  have hs : √(4 * q - A ^ 2) ^ 2 = 4 * q - A ^ 2 := sq_sqrt (by linarith)
  unfold attractor
  set s := √(4 * q - A ^ 2)
  apply Complex.ext
  · simp [sq]
    linear_combination (-1 / 4 : ℝ) * hs
  · simp [sq]
    ring

/-- **The attractor point lies on the circle `|z|² = q`.** -/
theorem attractor_normSq {A q : ℝ} (hA : A ^ 2 ≤ 4 * q) : Complex.normSq (attractor A q) = q := by
  have hs : √(4 * q - A ^ 2) ^ 2 = 4 * q - A ^ 2 := sq_sqrt (by linarith)
  rw [Complex.normSq_apply]
  simp only [attractor]
  linear_combination (1 / 4 : ℝ) * hs

theorem attractor_im_pos {A q : ℝ} (hA : A ^ 2 < 4 * q) : 0 < (attractor A q).im := by
  simp only [attractor]
  have : 0 < √(4 * q - A ^ 2) := sqrt_pos.2 (by linarith)
  positivity

/-- **The attractor point is the Frobenius `α = √q e^{iθ}`** of the matter eigenvalue `A = 2√q cos θ`, `θ ∈ [0, π]`. -/
theorem attractor_polar {q θ : ℝ} (hq : 0 ≤ q) (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    attractor (2 * √q * cos θ) q = (√q : ℂ) * Complex.exp (θ * Complex.I) := by
  have hss : √q ^ 2 = q := sq_sqrt hq
  have hsin : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 hπ
  have hD : √(4 * q - (2 * √q * cos θ) ^ 2) = 2 * √q * sin θ := by
    rw [show 4 * q - (2 * √q * cos θ) ^ 2 = (2 * √q * sin θ) ^ 2 by
      rw [mul_pow, mul_pow, hss, mul_pow, mul_pow, hss]; linear_combination (-4 * q) * sin_sq_add_cos_sq θ]
    exact sqrt_sq (by positivity)
  apply Complex.ext
  · simp only [attractor, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
    ring
  · simp only [attractor, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
    rw [hD]; ring

/-- The hole of `M = A/4`, `a = √q/2` is over-extremal (`|M| < a`) exactly when `A² < 4q`. -/
theorem overExtremal_iff {A q : ℝ} (hq : 0 ≤ q) : (A / 4) ^ 2 < (√q / 2) ^ 2 ↔ A ^ 2 < 4 * q := by
  rw [div_pow, div_pow, sq_sqrt hq]
  constructor <;> intro h <;> linarith

/-- **The attractor point is twice the complex horizon**: `r = z/2` solves the Kerr horizon equation
`r² − 2Mr + a² = 0` of `M = A/4`, `a = √q/2` (and so does `z̄/2`). -/
theorem complex_horizon {A q : ℝ} (hq : 0 ≤ q) (hA : A ^ 2 ≤ 4 * q) :
    (attractor A q / 2) ^ 2 - 2 * ((A / 4 : ℝ) : ℂ) * (attractor A q / 2) + ((√q / 2 : ℝ) : ℂ) ^ 2 = 0 ∧
      ((starRingEnd ℂ) (attractor A q) / 2) ^ 2 - 2 * ((A / 4 : ℝ) : ℂ) * ((starRingEnd ℂ) (attractor A q) / 2) +
        ((√q / 2 : ℝ) : ℂ) ^ 2 = 0 := by
  have hss : ((√q : ℝ) : ℂ) ^ 2 = q := by rw [← Complex.ofReal_pow, sq_sqrt hq]
  have hr := attractor_root hA
  have hc : (starRingEnd ℂ) (attractor A q) ^ 2 - (A : ℂ) * (starRingEnd ℂ) (attractor A q) + (q : ℂ) = 0 := by
    have := congrArg (starRingEnd ℂ) hr
    simpa [map_sub, map_add, map_mul, map_pow, Complex.conj_ofReal] using this
  push_cast
  constructor
  · linear_combination (1 / 4 : ℂ) * hr + (1 / 4 : ℂ) * hss
  · linear_combination (1 / 4 : ℂ) * hc + (1 / 4 : ℂ) * hss

/-- **The radial identity of the BPS gradient flow** `ẋ = −y(2x − A)`, `ẏ = −(y² − x² + Ax − q)` (that is,
`ż = −y² ∇V`): `xẋ + yẏ = −y(x² + y² − q)`. -/
theorem flow_radial (A q x y : ℝ) :
    x * (-(y * (2 * x - A))) + y * (-(y ^ 2 - x ^ 2 + A * x - q)) = -y * (x ^ 2 + y ^ 2 - q) := by ring

/-- The flow is the hyperbolic gradient: `(ẋ, ẏ) = −y² (∂ₓV, ∂ᵧV)`. -/
theorem flow_eq_grad (A q x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    -(y ^ 2 * ((2 * x - A) / y)) = -(y * (2 * x - A)) ∧
      -(y ^ 2 * ((y ^ 2 - x ^ 2 + A * x - q) / y ^ 2)) = -(y ^ 2 - x ^ 2 + A * x - q) := by
  constructor <;> field_simp

/-- **The circle `|z|² = q` is invariant under the BPS gradient flow**: a solution that meets it stays on it. -/
theorem circle_invariant {A q : ℝ} {x y : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (-(y t * (2 * x t - A))) t)
    (hy : ∀ t, HasDerivAt y (-(y t ^ 2 - x t ^ 2 + A * x t - q)) t)
    {t₀ : ℝ} (h0 : x t₀ ^ 2 + y t₀ ^ 2 = q) (t : ℝ) : x t ^ 2 + y t ^ 2 = q := by
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  have hY : ∀ t, HasDerivAt (fun t => ∫ s in t₀..t, y s) (y t) t := fun t =>
    (hyc.integral_hasStrictDerivAt t₀ t).hasDerivAt
  have hg : ∀ t, HasDerivAt (fun t => (x t ^ 2 + y t ^ 2 - q) * exp (2 * ∫ s in t₀..t, y s)) 0 t := by
    intro t
    have h1 := ((((hx t).fun_pow 2).fun_add ((hy t).fun_pow 2)).sub_const q)
    have h2 := ((hY t).const_mul 2).exp
    exact (h1.fun_mul h2).congr_deriv (by norm_num; ring)
  have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) t t₀
  simp only [h0, sub_self, zero_mul] at hconst
  have he := exp_pos (2 * ∫ s in t₀..t, y s)
  have := (mul_eq_zero.1 hconst).resolve_right he.ne'
  linarith

/-- **Moore's `π√|D|` with real horizons**: for `D = A² − 4q ≥ 0`, `π√|D| = 2π√q · |2πT_R|`, `T_R` of `RH.KerrCFT`. -/
theorem moore_real {q A : ℝ} (hq : 0 < q) (h : 4 * q ≤ A ^ 2) :
    π * √|A ^ 2 - 4 * q| = 2 * π * √q * |2 * π * tR (A / 4) (√q / 2)| := by
  have hs : 0 < √q := sqrt_pos.2 hq
  rw [twoPi_tR_hole hq, abs_of_nonneg (show 0 ≤ √(A ^ 2 - 4 * q) / (2 * √q) by positivity),
    abs_of_nonneg (show (0 : ℝ) ≤ A ^ 2 - 4 * q by linarith)]
  field_simp

/-- Over-extremal the record's real `T_R` vanishes (its square root is clamped to `0`). -/
theorem tR_overExtremal {q A : ℝ} (hq : 0 < q) (h : A ^ 2 ≤ 4 * q) : tR (A / 4) (√q / 2) = 0 := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have := twoPi_tR_hole hq A
  rw [sqrt_eq_zero'.2 (show A ^ 2 - 4 * q ≤ 0 by linarith), zero_div] at this
  have hπ : (2 * π) ≠ 0 := by positivity
  exact (mul_eq_zero.1 this).resolve_left hπ

/-- The complex right temperature of the over-extremal hole: `T_R = (r₊ − r₋)/(4πa)` with the complex horizons
`r₊ = z/2`, `r₋ = z̄/2`. -/
noncomputable def tRC (A q : ℝ) : ℂ :=
  (attractor A q / 2 - (starRingEnd ℂ) (attractor A q) / 2) / ((4 * π * (√q / 2) : ℝ) : ℂ)

/-- `r₊ − r₋ = z/2 − z̄/2 = i√(4q − A²)/2`. -/
theorem attractor_sub_conj (A q : ℝ) :
    attractor A q / 2 - (starRingEnd ℂ) (attractor A q) / 2 = ((√(4 * q - A ^ 2) / 2 : ℝ) : ℂ) * Complex.I := by
  unfold attractor
  set s := √(4 * q - A ^ 2)
  apply Complex.ext
  · simp
  · simp; ring

theorem tRC_eq {A q : ℝ} (hq : 0 < q) :
    tRC A q = ((√(4 * q - A ^ 2) / (4 * π * √q) : ℝ) : ℂ) * Complex.I := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hπ := pi_pos
  have h1 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hπ.ne'
  have h2 : ((√q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hne : ((4 * π * (√q / 2) : ℝ) : ℂ) ≠ 0 := by push_cast; simp [h1, h2]
  unfold tRC
  rw [attractor_sub_conj, div_eq_iff hne]
  push_cast
  field_simp

/-- **Moore's `π√|D|` over-extremal**: for `D = A² − 4q < 0`, `π√|D| = 2π√q · |2πT_R|` with the complex
`T_R = (r₊ − r₋)/(4πa)`, which is purely imaginary; the real `T_R` of the record is `0` there. -/
theorem moore_overExtremal {q A : ℝ} (hq : 0 < q) (h : A ^ 2 < 4 * q) :
    π * √|A ^ 2 - 4 * q| = 2 * π * √q * ‖2 * π * tRC A q‖ ∧ (tRC A q).re = 0 ∧
      tR (A / 4) (√q / 2) = 0 := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hπ := pi_pos
  have h1 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hπ.ne'
  have h2 : ((√q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  refine ⟨?_, ?_, tR_overExtremal hq h.le⟩
  · have e : 2 * (π : ℂ) * tRC A q = ((√(4 * q - A ^ 2) / (2 * √q) : ℝ) : ℂ) * Complex.I := by
      rw [tRC_eq hq]; push_cast; field_simp; ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ √(4 * q - A ^ 2) / (2 * √q) by positivity),
      abs_of_neg (show A ^ 2 - 4 * q < 0 by linarith), show -(A ^ 2 - 4 * q) = 4 * q - A ^ 2 by ring]
    field_simp
  · rw [tRC_eq hq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

end RH.FabricEntropy
