# fabric_entropy: the entropy and the charged primon gas of the fabric's black hole (2026-12-14)

Tom, 2026-12-14: "put it all in the tree".

The Lean is in the tree, not here: `Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean`, module
`Vendor.Whole.Dec14.FabricEntropy.FabricEntropy`, namespace `RH.FabricEntropy`. It imports `RH.KerrCFT` (and through it
`RH.KerrComplexTime`, `RH.BoostRotation`), `RH.HeckeAngleLaw` and `RH.HorizonHecke`. It is not yet imported by
`Vendor.lean` (a shared file; the parent session adds the line). Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Built
with `lake build Vendor.Whole.Dec14.FabricEntropy.FabricEntropy`; `Axioms.lean` here prints the axioms of its 69 theorems
into `axioms.out`: 68 are `[propext, Classical.choice, Quot.sound]`, one (`hecke_factor_split`, a `ring` identity) is
`[propext, Quot.sound]`. No `sorry`, no `axiom`, no `native_decide`. No numerical receipt was asked for or written.

## Sources

* new-physics `thesis_final`, Chapter 4 (`04_substrate/chapter.md`):
  * §4.1.4, lines 709–727: Kerr/CFT of the cell, the Cardy entropy-matching relation that fixes `c_i` from `J_i`;
  * §4.1.4d, lines 2128–2150: the calibration `c = 12J` at `d = 4` (Guica–Hartman–Song–Strominger), and the closed forms
    `S_BH = 2πJ · r₀/a`, `2πT = n_s a/r₀` of extremal Myers–Perry.
* `E8_CM_BPS_HARTNOLL_BRIDGE_2026-09-06.md` §4, lines 149–185: the potential `V(x, y) = (x² + y² − Ax + q)/y`, its
  critical point `(A + i√(4q − A²))/2`, the gradient flow, `xẋ + yẏ = −y(x² + y² − q)` and the invariant circle `|z|² = q`;
  Moore's CM/BPS theorem cited (hep-th/9807087).
* `DERIVATION_FROM_HARTNOLL_PRIMON_2026-09-07.md` §A.3, lines 105–147: Hartnoll–Yang's charged-boson factor at one prime,
  eqs. (78)–(80), `L^{(p)} = Σ_{m,n} e^{−s(m+n)log p + iθ(m−n)}`.
* The reader's Sage checks `../thesis_dig/scratch/blackholes/checks.py` (§1 Cardy vs area, `S = πλα/4`, `S₋ = πλβ/4`,
  `S₊S₋ = (2πJ)²`, `S_L`, `S_R`, the photon and edge values, the Plancherel average `⟨λ²⟩ = q + 1`; §6 the critical points
  of `V`; §7 `S/(2πJ) = √q` at the photon) and `checks2.py` (the one-prime charged gas at the photon, `q = 3`). Each of those
  identities is proved here. Not addressed: §7's question whether `e^S` is near an integer, and the other sections (the AdS
  Landau free energy, the averaged Witten index, BTZ, 5D Myers–Perry, `25/27`), which are outside this module.
* Definitions cited, not derived: the Kerr/CFT temperatures `T_L`, `T_R` (Castro–Maloney–Strominger 2010, already
  `RH.KerrCFT.tL`, `tR`), the central charge `c = 12J` (GHSS 2009), Cardy's formula `S = (π²/3)(c T_L + c T_R)`, the Kerr
  horizon area `A = 4π(r₊² + a²)`.

## What it says

The fabric's hole: `M = λ/4`, `a = √q/2`, `J = Ma` (`angMom`), `c = 12J` (`charge`). `α, β = (λ ± √(λ² − 4q))/2`
(`frobA`, `frobB`). Absolute entropies depend on the choice `M = λ/4` and are not physical; only the ratios are.

### 1. Cardy is the area

| Theorem | Statement |
|---|---|
| `cardy_eq_add`, `entropyL_eq`, `entropyR_eq`, `cardy_eq` | `S = S_L + S_R`; `S_{L,R} = 2πJ · 2πT_{L,R}` |
| `area_div_four` | `A/4 = π(r₊² + a²)` |
| `frob_add`, `frob_mul` | `α + β = λ`; `αβ = q` with real horizons |
| `frobA_eq_temps` | `α = √q · 2π(T_L + T_R)` (the root of `RH.KerrCFT.frobenius_of_temps`) |
| `rp_hole`, `two_rp_hole`, `rm_hole` | `r₊ = α/2`, `2r₊ = α`, `r₋ = β/2` |
| `twoPi_angMom_hole` | `2πJ = πλ√q/4` |
| `entropyL_hole`, `entropyR_hole` | `S_L = πλ²/8` at every `λ`; `S_R = πλ√(λ² − 4q)/8` |
| `outer_entropy_hole`, `inner_entropy_hole` | `π(r₊² + a²) = πλα/4`, `π(r₋² + a²) = πλβ/4` (real horizons) |
| `cardy_eq_area` | **`(π²/3)(c T_L + c T_R) = A/4 = π(r₊² + a²)`** for `λ² ≥ 4q` |
| `cardy_frobenius` | `S = 2πJ · α/√q` |
| `inner_entropy_frobenius` | `S₋ = 2πJ · β/√q` (real horizons) |
| `entropy_product` | `S₊S₋ = (2πJ)² · αβ/q`, `αβ = q`, so `S₊S₋ = (2πJ)²` |
| `sqrt_disc_cosh`, `frobA_cosh`, `frobB_cosh`, `four_q_le_cosh` | with `λ = 2√q cosh ξ`, `ξ ≥ 0`: `√(λ² − 4q) = 2√q sinh ξ`, `α = √q e^ξ`, `β = √q e^{−ξ}` |
| `entropyL_cosh`, `entropyR_cosh` | `S_L = 2πJ cosh ξ`, `S_R = 2πJ sinh ξ` |
| `cardy_cosh`, `inner_entropy_cosh` | `S = 2πJ e^ξ`, `S₋ = 2πJ e^{−ξ}` |
| `frob_photon`, `four_q_le_photon` | at the photon `λ = q + 1` (`q ≥ 1`): `(α, β) = (q, 1)` |
| `photon_entropy_per_spin` | `S/(2πJ) = √q` |
| `photon_horizon_ratio` | `S₊/S₋ = q` |
| `photon_right_left` | `S_R/S_L = (q − 1)/(q + 1) = tanh η` |
| `photon_entropy` | `S = πq(q + 1)/4` (absolute: convention-dependent) |
| `edge_entropy` | at `λ = 2√q`: `S = 2πJ`, `S_R = 0`, `A₊ = A₋` (extremal; the thesis's `S = 2πJ r₀/a` at `d = 4`, `r₀ = a`) |

### 2. The Plancherel average of `S_L`

| Theorem | Statement |
|---|---|
| `average_lam_sq` | `∫₀^π (2√q cos θ)² dμ_q = q + 1`, from `RH.HeckeAngleLaw.average_heckePow` (`⟨a_{p²}⟩ = 1`) and `plancherel_mass` |
| `entropyL_matter`, `average_entropyL` | `S_L(2√q cos θ) = (π/8)(2√q cos θ)²`; `⟨S_L⟩_{μ_q} = π(q + 1)/8` |
| `average_entropyL_ratio` | **`⟨S_L⟩_{μ_q} / S_L(q + 1) = 1/(q + 1)`**, the photon's cost per flip |
| `average_entropyL_cost` | in `AdS_{d+1}`, `q = d/(d − 2)`: the ratio is `(d − 2)/(2(d − 1))` (`RH.HorizonHecke.photon_cost`) |

### 3. The one-prime charged primon gas, `gas α β ρ (m, n) = α^m β^n ρ^{m+n}`

| Theorem | Statement |
|---|---|
| `hecke_factor_split` | `1 − (α + β)ρ + αβρ² = (1 − αρ)(1 − βρ)` |
| `gas_hasSum` | in any complete normed field, `‖αρ‖, ‖βρ‖ < 1` ⟹ `Σ_{m,n} α^m β^n ρ^{m+n} = 1/(1 − (α + β)ρ + αβρ²)` |
| `gas_frobenius` | with `α + β = λ`, `αβ = q`: the sum is `1/(1 − λρ + qρ²)` |
| `gas_matter` | `α, β = √q e^{±iθ}`, `ρ ∈ ℂ`, `‖ρ‖ < 1/√q` ⟹ sum `1/(1 − 2√q cos θ ρ + qρ²)` (Hartnoll–Yang eq. (78) at one prime) |
| `small_root` | `1/α` is a root of `1 − (α + β)ρ + αβρ²` |
| `gas_summable_iff` | **real `α ≥ β > 0`, `ρ ≥ 0`: summable ⟺ `ρ < 1/α`** |
| `frobB_pos`, `gas_hole` | on the hole of `λ > 0` with real horizons: summable ⟺ `ρ < 1/α`, and then sum `1/(1 − λρ + qρ²)` |
| `gas_photon` | at `(α, β) = (q, 1)`: summable ⟺ `ρ < 1/q`, sum `1/(1 − (q + 1)ρ + qρ²)` |
| `small_hole_at_hawkingPage` | `RH.HorizonHecke.hecke d (1/q) = q + 1`: `ρ = 1/q` is the small hole at the Hawking–Page temperature |
| `edge_poles_merge` | `1 − 2√qρ + qρ² = (1 − √qρ)²`; at `λ = 2√q`, `α = β = √q`; with real horizons `α = β ⟺ λ² = 4q` |
| `gas_edge` | at the edge: summable ⟺ `ρ < 1/√q` |

### 4. The CM/BPS attractor point is the complex horizon of the over-extremal hole

| Theorem | Statement |
|---|---|
| `bpsV_deriv_x`, `bpsV_deriv_y` | `∂ₓV = (2x − A)/y`, `∂ᵧV = (y² − x² + Ax − q)/y²` (`y ≠ 0`) |
| `bpsV_critical_iff` | for `y > 0`, `A² < 4q`: both vanish ⟺ `(x, y) = (A/2, √(4q − A²)/2)` |
| `attractor_root`, `attractor_normSq`, `attractor_im_pos` | `z = (A + i√(4q − A²))/2`: `z² − Az + q = 0`, `|z|² = q`, `Im z > 0` |
| `attractor_polar` | `A = 2√q cos θ`, `θ ∈ [0, π]` ⟹ `z = √q e^{iθ}`, the Frobenius `α` |
| `overExtremal_iff` | `|M| < a` for `M = A/4`, `a = √q/2` ⟺ `A² < 4q` |
| `complex_horizon` | `z/2` and `z̄/2` solve `r² − 2Mr + a² = 0`: the attractor is twice the complex outer horizon |
| `flow_eq_grad`, `flow_radial` | the flow `(ẋ, ẏ) = −y²∇V`; `xẋ + yẏ = −y(x² + y² − q)` |
| `circle_invariant` | a solution of the flow on all of `ℝ` that meets `|z|² = q` once stays on it |
| `moore_real` | `D = A² − 4q ≥ 0`: `π√|D| = 2π√q · |2πT_R|`, `T_R = RH.KerrCFT.tR` |
| `tR_overExtremal` | `D ≤ 0`: the record's real `T_R` is `0` |
| `attractor_sub_conj`, `tRC_eq` | the complex `T_R = (z/2 − z̄/2)/(4πa) = i√(4q − A²)/(4π√q)` |
| `moore_overExtremal` | `D < 0`: `π√|D| = 2π√q · |2πT_R|` with the complex `T_R`, which is purely imaginary; the real `tR` is `0` |

## Proved, cited, identified

* **Proved:** every row above, as stated.
* **Cited, not proved:** that `π√|D|` is the entropy of a BPS black hole of charge discriminant `D` (Moore); that
  `T_L`, `T_R`, `c = 12J` and Cardy's formula are the Kerr/CFT data (CMS, GHSS); these are definitions here. The reading of
  `V`'s gradient flow as a physical attractor flow is cited from the source note, not derived.
* **Identifications only:** the fabric's hole `M = λ/4`, `a = √q/2` (from `RH.KerrCFT`); `ρ` as the gas's Boltzmann
  factor and as the AdS horizon radius of `RH.HorizonHecke` (the same polynomial `1 − λρ + qρ²`, a shared root set, not a
  derived equivalence); "the photon's cost per flip" for `1/(q + 1)`.
* **Convention:** every absolute entropy (`entropyL_hole`, `photon_entropy`, ...) depends on `M = λ/4`; only the ratios
  (`S/(2πJ)`, `S₊/S₋`, `S_R/S_L`, the Plancherel ratio) are meaningful.

## Not done, and why

* **`π√|D| = 2π√q·|2πT_R|` with the record's real `T_R` is false over-extremal**: `tR` clamps the square root, so it is `0`
  there (`tR_overExtremal`) while `π√|D| > 0`. The identity is proved with the real `T_R` for `D ≥ 0` and with the complex
  `T_R` of the complex horizons for `D < 0`; there is no single real statement covering both.
* **`gas_matter` gives convergence, not the converse.** For complex `α, β` with `|α| = |β| = √q` the gas should converge
  exactly for `|ρ| < 1/√q` (by absolute convergence); only the sufficient direction is in Lean.
* **`circle_invariant` assumes a solution defined for all times**; existence of the flow is not proved.
* **Not asked and not formalized from the source note:** the positive Hessian of `V` at the attractor, the boxed flow on the
  circle `θ̇ = λ − A`, `λ̇ = −√(4q − λ²)(λ − A)`, and the non-increase of `V` along the flow.
* **`cardy_frobenius` is stated at every `λ`**, but `α = frobA q λ` is the Frobenius root only with real horizons; below the
  edge both sides carry the record's clamped square root.
