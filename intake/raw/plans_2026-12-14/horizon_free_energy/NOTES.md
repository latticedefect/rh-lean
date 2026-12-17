# horizon_free_energy: the black hole's off-shell free energy and the thesis's horizon variables, on the Hecke factor (2026-12-14)

Tom, 2026-12-14: "put it all in the tree".

The Lean is in the tree, not here: `Vendor/Whole/Dec14/HorizonFreeEnergy/HorizonFreeEnergy.lean`, module
`Vendor.Whole.Dec14.HorizonFreeEnergy.HorizonFreeEnergy`, namespace `RH.HorizonFreeEnergy`. It imports
`RH.HorizonHecke` (`Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean`) and `RH.KerrCFT`
(`Vendor/Whole/Dec14/KerrCFT/KerrCFT.lean`), and through them `RH.BoostRotation` and Mathlib. It is not yet imported by
`Vendor.lean` (a shared file; the parent session adds it). Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Built with
`lake build Vendor.Whole.Dec14.HorizonFreeEnergy.HorizonFreeEnergy`; `Axioms.lean` here prints the axioms of its 65
theorems into `axioms.out`: every one is `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `native_decide`.

Numerical receipt: `compute/receipts/2026-12-14_horizon_free_energy/` (script
`compute/sage/horizon_free_energy/horizon_free_energy.py`), VERDICT positive, 146 of 146 checks.

## Sources

- `new-physics/thesis_final`, Chapter 12 §12.4.1d (`12_cosmology_gravity/chapter.md`, lines 2724–2740): the `q = 2`
  thermodynamics and the Landau function `(R/N²)F(ρ; T) = ¾ρ² − (λ/2)ρ³ + ¾ρ⁴`, `∂_ρF ∝ ρ(1 − λρ + 2ρ²)`, a perfect
  square `¾[ρ(1 − ρ)]²` at `λ = 3`.
- Chapter 6 §6.1.3 (`06_alpha/chapter.md`, lines 271–316): the horizon-variable table, `t = u(1 + 2t²)`,
  `det(I − uB) = det(I − tB + 2t²)/(1 + 2t²)^15`, the mode factors `D_a = 1 − λ_a t + 2t²`.
- Chapter 10 (`10_sm_lagrangian/chapter.md`, lines 1329–1357): `κ_c = 1/λ_max = 1/(q + 1)`, `K = I − uB = (1 − 3u)I + uL`,
  the Wilson mass `a m_W = ½(κ⁻¹ − κ_c⁻¹) = ½(x − 3)`; lines 2440–2470: the D4 temporal transfer `1 − λz + 2z²` is the
  `AdS₅` horizon equation, massless is Hawking–Page, the companion transfer `T_λ = [[λ, −2], [1, 0]]` keeps
  `M_λ` with `det M_λ = 2 − λ²/4`, its threshold is `T_min`.
- The thesis's Lean `lean/Framework/Substrate/HagedornGibbsBias.lean`: `hp_mode_factor_in_horizon_variable` (l.334),
  `hp_hopping_is_inverse_temperature`, `hp_flip_cost_in_dimension`, `wilson_temporal_transfer_is_horizon_equation`,
  `wilson_transfer_invariant_form`: polynomial identities at `q = 2`.
- The two readers' Sage checks, `../thesis_dig/scratch/blackholes/checks.py` §2 (off-shell free energy), §4 (AdS radii and Frobenius pair,
  `d − 1 = coth η`) and `checks2.py` (Myers–Perry). They are not receipts; their claims are re-checked in the receipt.
- Cited, used as definitions: the AdS–Schwarzschild temperature (Hawking–Page 1983, Witten 1998, via `RH.HorizonHecke`);
  the Castro–Maloney–Strominger temperatures (via `RH.KerrCFT`); the five-dimensional Myers–Perry horizon function
  `(r² + a²)(r² + b²) − μr²` (Myers–Perry 1986). `Vendor/` had no two-spin definition: `Vendor/Dec12/MyersPerry.lean`
  counts rotation planes and `RH.KerrComplexTime.myersPerry_at_most_one_horizon` is the one-spin case, so `mp5` is new.

## What it says

`d > 2`, `q = degree d = d/(d − 2)`, `λ = hecke d ρ = qρ + 1/ρ`, `η = rapidity q = ½ log q`.
Definitions: `offShell d λ ρ = (ρ^(d−2) + ρ^d)/(d − 2) − λρ^(d−1)/(d − 1)` (real powers); `wilsonMass κ κc = ½(κ⁻¹ − κc⁻¹)`;
`transfer q λ = [[λ, −q], [1, 0]]`, `transferForm q λ = [[1, −λ/2], [−λ/2, q]]`; `frobAlpha q λ`, `frobBeta q λ` =
`√q·2π(T_L ± T_R)` on the Kerr hole `(λ/4, √q/2)`; `mp5 μ a b x = (x + a²)(x + b²) − μx`.

### 1. The off-shell free energy

| Theorem | Statement |
|---|---|
| `factor_eq` | `1 − λρ + qρ² = (hecke d ρ − λ)ρ` |
| `hasDerivAt_offShell` | for `ρ > 0`, `dF/dρ = ρ^(d−3)(1 − λρ + qρ²)`: the slope is the Hecke factor |
| `deriv_offShell_eq_zero_iff` | for `ρ > 0`, `F'(ρ) = 0 ↔ hecke d ρ = λ`: the stationary points are the horizons |
| `rpow_eq_mul_sq`, `rpow_sub_one_eq` | `ρ^d = ρ^(d−2)ρ²`, `ρ^(d−1) = ρ^(d−2)ρ` (`ρ > 0`) |
| `offShell_hecke` | on the horizon `F(ρ; hecke d ρ) = freeEnergy d ρ/((d − 1)(d − 2))`: the reader's normalisation is exactly right |
| `offShell_mass_sub_heat_entropy` | `(d − 1)(d − 2)F(ρ; H/(d − 2)) = (d − 1)(ρ^d + ρ^(d−2)) − Hρ^(d−1)` (all `ρ`) |
| `offShell_photon`, `offShell_hawkingPage` | at `λ = q + 1 = hecke d 1`, `F = ρ^(d−2)(1 − ρ)²/(d − 2)` |
| `offShell_photon_nonneg`, `offShell_photon_eq_zero_iff`, `hasDerivAt_offShell_photon_one` | that `F` is `≥ 0`, zero only at `ρ = 1`, with slope 0 there: a double zero at Hawking–Page |
| `hasDerivAt_offShell_edge`, `deriv_offShell_edge_nonneg` | at `λ = 2√q`, `dF/dρ = ρ^(d−3)(1 − √qρ)² ≥ 0` |
| `offShell_monotoneOn` | for every `λ ≤ 2√q`, `F` is monotone on `ρ > 0` |
| `offShell_ads5`, `offShell_ads5_photon` | `(3/2)F(ρ; λ) = ¾ρ² − (λ/2)ρ³ + ¾ρ⁴` at `d = 4`; `= ¾(ρ(1 − ρ))²` at `λ = 3` |

### 2. The thesis's horizon variable

| Theorem | Statement |
|---|---|
| `one_add_degree_sq_pos` | `1 + qρ² > 0` |
| `inv_hecke` | `u = 1/hecke d ρ = ρ/(1 + qρ²)` |
| `hecke_ads5`, `inv_hecke_ads5` | `AdS₅`: `1/u = 2t + 1/t`, `u = t/(1 + 2t²)` |
| `mode_factor`, `mode_factor_cleared` | `1 − λ/hecke d ρ = (1 − λρ + qρ²)/(1 + qρ²)`; cleared, `(1 − λu)(1 + qρ²) = 1 − λρ + qρ²` (`hp_mode_factor_in_horizon_variable` at every `q`) |
| `det_horizon_variable` | for `B` of size `n`: `det(1 − uB) = (1 + qρ²)^(−n) det(1 − ρB + qρ²·1)` (`Matrix.det_smul`) |
| `det_pencil_eq_charpoly` | `det(1 − ρB + qρ²·1) = ρⁿ χ_B(hecke d ρ)` |
| `det_pencil_eq_prod` | if `χ_B` splits, `det(1 − ρB + qρ²·1) = ∏_a (1 − λ_aρ + qρ²)` over the roots with multiplicity |

### 3. The Wilson fermion is the horizon equation

| Theorem | Statement |
|---|---|
| `critical_hopping` | `κ_c = 1/hecke d 1 = (d − 2)/(2(d − 1))` (the photon's cost, `RH.HorizonHecke.photon_cost`) |
| `wilson_split` | `1 − uB = (1 − cu)·1 + u(c·1 − B)` for any matrix `B` and scalar `c` |
| `wilsonMass_horizon`, `wilsonMass_heat`, `wilsonMass_ads5` | at `κ = 1/hecke d ρ`, `κ_c = 1/hecke d 1`: `a m_W = ½(hecke d ρ − hecke d 1) = (heat d ρ − heat d 1)/(2(d − 2))`; at `d = 4`, `½(x − 3)` |
| `hecke_sub_photon` | `hecke d ρ − hecke d 1 = (qρ − 1)(ρ − 1)/ρ` |
| `wilsonMass_eq_zero_iff` | `a m_W = 0 ↔ ρ = 1 ∨ ρ = 1/q` (the two holes at `T_HP`) |
| `wilsonMass_pos_iff` | for `ρ > 0`, `a m_W > 0 ↔ ρ < 1/q ∨ ρ > 1` (temperature above `T_HP`) |
| `hecke_factor_split`, `transfer_massless` | `1 − λz + qz² = (1 − qρz)(1 − z/ρ)` at `λ = hecke d ρ`; at `ρ = 1`, `(1 − z)(1 − qz)` |
| `transfer_form_invariant` | `TᵀMT = qM` |
| `det_transferForm`, `det_transferForm_pos_iff` | `det M = q − λ²/4`; positive iff `|λ| < 2√q` (`q ≥ 0`) |
| `transferForm_quadratic`, `transferForm_pos` | `vᵀMv = v₀² − λv₀v₁ + qv₁²`; positive definite when `λ² < 4q` |
| `transfer_no_real_eigen` | when `λ² < 4q`, `T` has no real eigenvalue |
| `det_transferForm_hecke`, `det_transferForm_hecke_eq_zero_iff` | on the horizon `det M = −((qρ − 1/ρ)/2)² ≤ 0`, zero iff `ρ = 1/√q` (`T_min`) |
| `transfer_mulVec`, `transfer_eigen_horizon`, `transfer_eigen_hawkingPage` | on the horizon `T(qρ, 1) = qρ·(qρ, 1)`, `T(1/ρ, 1) = (1/ρ)(1/ρ, 1)`; at Hawking–Page eigenvalues `q` and `1` |

### 4. The AdS radii are the reciprocals of the Kerr/CFT Frobenius pair

| Theorem | Statement |
|---|---|
| `frob_sum_prod` | `α + β = λ`, `αβ = q` for `λ² ≥ 4q` (from `RH.KerrCFT.frobenius_of_temps`) |
| `horizon_factor_frobenius` | `1 − λρ + qρ² = (1 − ρα)(1 − ρβ)` |
| `hecke_eq_iff_frobenius` | `ρ ≠ 0`, `λ² ≥ 4q`: `hecke d ρ = λ ↔ ρβ = 1 ∨ ρα = 1`, i.e. `ρ·√q·2π(T_L ∓ T_R) = 1` |
| `frob_order` | `λ > 0`: `0 < β ≤ √q ≤ α` |
| `large_small_holes` | `hecke d (1/β) = hecke d (1/α) = λ` and `1/α ≤ 1/√q ≤ 1/β`: `ρ_large = 1/β`, `ρ_small = 1/α` |
| `twoPi_temps_horizon` | on the horizon `ρ > 0`: `2πT_L = cosh(η + log ρ)`, `2πT_R = |sinh(η + log ρ)|` |
| `horizon_rapidity_eq_log`, `horizon_rapidity_nonneg_iff` | `η + log ρ = log(√qρ)`, `≥ 0 ↔ ρ ≥ 1/√q` |
| `large_hole_temps` | on the large hole `2π(T_L, T_R) = (cosh χ, sinh χ)`, `χ = η + log ρ` |
| `exchange_rapidity` | the small hole `1/(qρ)` has rapidity `−(η + log ρ)` |
| `coth_rapidity_degree` | `cosh η / sinh η = d − 1` |
| `photon_temp_ratio_dim` | at the photon `T_R/T_L = 1/(d − 1)` |

### 5. Five-dimensional two-spin Myers–Perry

| Theorem | Statement |
|---|---|
| `mp5_eq_hecke` | `(x + a²)(x + b²) − μx = x² − (μ − a² − b²)x + (ab)²`: Hecke type, "q" `= (ab)²` |
| `mp5_disc` | discriminant `(μ − a² − b²)² − 4(ab)² = (μ − (a + b)²)(μ − (a − b)²)` |
| `ramanujan_iff_extremal` | `2√((ab)²) ≤ μ − a² − b² ↔ (|a| + |b|)² ≤ μ` |
| `mp5_real_horizons_iff` | `Δ = (x − x₊)(x − x₋)` with `0 ≤ x₋ ≤ x₊` ⟺ `μ ≥ (|a| + |b|)²` |
| `mp5_pos_root_iff` | `ab ≠ 0`: a root `x > 0` exists ⟺ `μ ≥ (|a| + |b|)²` |
| `mp5_extremal` | at `μ = (|a| + |b|)²`, `Δ = (x − |a||b|)²` |

## Proved, cited, identified

Proved (Lean, no physics assumed): everything in the tables, as real-variable identities and inequalities about the
defined functions.

Where the statement asked for was adjusted, and why:

- **Item 1, "F relates to `freeEnergy`".** The reader's normalisation `F = freeEnergy/((d − 1)(d − 2))` is exactly true;
  no other normalisation was needed (`offShell_hecke`).
- **Item 4, "the two rapidities agree".** No reader note says which two rapidities; the reading taken here:
  the Kerr/CFT pair is a boost, `2π(T_L, T_R) = (cosh χ, sinh χ)` (its `(2πT_L)² − (2πT_R)² = 1`), and `χ` is the
  horizon rapidity `η + log ρ` of `RH.HorizonHecke.hecke_cosh` on the large hole, `−χ` on the small one
  (`twoPi_temps_horizon`, `large_hole_temps`, `exchange_rapidity`). If the reader meant another pair of rapidities, it is
  not covered.
- **Item 5, "real nonnegative roots exactly then".** When `ab = 0` the quadratic always has the root `x = 0`, so "a real
  nonnegative root exists" holds for every `μ` and is not equivalent to extremality. The true statement proved is "both
  roots real and nonnegative" (`mp5_real_horizons_iff`). For a positive horizon the equivalence needs `ab ≠ 0`
  (`mp5_pos_root_iff`): at `a = 0`, `μ = b²` the only root is the double `x = 0` (receipt, last line of §5).
- **Item 3, the transfer.** The thesis says that below `T_min` `T_λ` is "√2 times a rotation". Proved instead: `M` is
  positive definite there and `T` has no real eigenvalue (`transferForm_pos`, `transfer_no_real_eigen`); the
  conjugacy to `√q` times a rotation is not proved.

Cited, or only an identification (docstrings only, not theorems):

- That `F` is the free energy held at temperature `T` with the radius free (a Landau function), and that
  `(d − 1)(ρ^d + ρ^(d−2))` and `4πρ^(d−1)` are the hole's mass and entropy up to positive factors: the AdS–Schwarzschild
  thermodynamics, cited. The Lean proves only the algebraic identity `offShell_mass_sub_heat_entropy`. The `AdS₅` factor
  `3/2` (`R/N² · F` with `G₅ = πR³/2N²`) is the thesis's normalisation, matched, not derived.
- That the lepton kernel `I − uB` is a Wilson fermion on the Brandt graph, that `κ = m_e/m`, and that the companion
  matrix is the D4 Wilson temporal transfer: the thesis's identifications (Ch 10). The Lean proves the algebra in `hecke`
  terms for any matrix `B`. That `B_2(p)` has Perron value `q + 1 = 3` is checked in the receipt at `p = 167` only.
- The Myers–Perry horizon function and the name "Ramanujan bound" for its real-root condition: the function is cited;
  the name is an analogy, the theorem is the inequality.
- The orientation question the thesis leaves open (which side of the temperature axis is physical) is untouched.

Not done: nothing asked was dropped; the adjustments above are the only departures.
