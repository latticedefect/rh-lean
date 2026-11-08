# zq_switch + sonin_fourier — notes (2026-11-07)

Tom: "stop here and lets get this all into intake plase". When written, nothing here was in `Theorems/`, `dag/nodes.yaml` or the
lock; since then `SwitchAlgebra`, `HyperbolicKappa`, `OneWindow`, `RungMagic` were sealed in unit 46 and `sonin_fourier/` in unit 47
(`dag/backlog.tsv`). `MagicMap.lean` (below) is intake only. Every `.lean` file below compiles with `lake env lean <file>` at the pin (recompiled 2026-11-07, 0 errors, no `sorry`), and
every theorem depends on at most `[propext, Classical.choice, Quot.sound]`. Origin: hints register H98 (the ± plane switch of
*Z is Diophantine in Q*, elliotglazer/diophantine-z-q) and the chase toward `widen_core` that followed.

## Files
**`../sonin_fourier/`**
* `SoninFourier.lean` — the Fourier transform is an involution on even Schwartz functions and preserves Sonin's space; every Sonin
  function splits into Fourier `+1` and `−1` Sonin parts (`isSonin_pm_split`).
* `ThetaFourier.lean` — Fourier transform of a dilation (`fourier_comp_div`); even windows commute with the Fourier transform
  (`fourier_theta`), so they keep each Fourier sign (`fourier_theta_of_eigen`).
* `SectorSplit.lean` — a projection commuting with a self-adjoint involution splits into two orthogonal sector projections, each
  form `U P U*` `≥ 0` (`sectorPlus/Minus_isStarProjection`, `sector_mul`, `sector_form_nonneg`): the exact Fourier-sector split of
  the semilocal Sonin double.

**`zq_switch/`**
* `SwitchAlgebra.lean` — the finite pieces of the Z-in-Q switch: Lagrangian subspaces of hyperbolic planes (`hyp_lagrangian`,
  `two_plane_lagrangian`, `two_plane_lagrangian_finrank`: dim 2), polarisation (`polar_vanish`, `polar_detect`), sign-count
  bookkeeping (parity invariant; odd totals reach 1, even totals stop at 2; `(1,1)` and total 1 are final), central-scalar
  cocycles are coboundaries (`cocycle_identity`, `cocycle_coboundary`).
* `HyperbolicKappa.lean` — one Hermitian hyperbolic plane over `W` has no negative plane iff `W` is positive (`no_negPlane_iff`):
  the converse shape of the sealed `offline_pair_negPlane`.
* `OneWindow.lean` — the window form, one window at a time, and the photon energy `R = c·x₀` (`A₀ x₀ = c`):
  * one-window criterion (`pfm_option_iff`, Schur complement `s`, pole defect `δ`); photon depth `−1/R` (`deep_iff`); the step
    `0 ≤ R(Rs + δ²)` (`pfm_step_iff`); photon update `R' = R + δ²/s` (`photon_step`); chain while `R < 0` (`chain_iff`,
    `chain_crossing`); Weil-form versions for `PFMat`; `gram_symm`;
  * classification: photon-free positivity is "≤ 1 negative square" when `c ≠ 0` has a photon of energy `≤ 0`, else `A₀ ⪰ 0`
    (`pfm_iff_energy`, `widenCore_iff_energy`); whole-form positivity is photon-free positivity plus `R ≤ −1/2`
    (`posM_iff_pfm_energy`, `posSpan_iff_energy`, extending the sealed `R = −1/2` case); RH by photon energy (`rh_iff_energy`,
    `mathlibRH_iff_energy`, through the sealed `stability_iff_rh` and `RH.Hub.hub`); margin chain without a photon
    (`posSpan_step_iff`); one-window value `R(1 + 2R)` (`posSpan_iff_photon_window`, `base_level_two_iff_energy`);
  * no-gos and links: photon-free data cannot decide the margin (`photonFree_data_blind`, so N1/N2/`photonFree_le_two` cannot);
    a flip is a zero of the photon energy (`nondegOn_iff_energy`, `pfMat_of_energy_dilation`, `rung_two_of_energy`);
  * the energy as a minimum on `{M₀ = 1}` (`inv_energy_le`, `pfm_of_bddBelow`, `posM_iff_ge_neg_two`); exact energy change
    (`energy_change`) and the prime-2 shift (`gram_two_sub`, `energy_prime_two`, collars `crossAutocorr_eq_zero_of_sep`);
  * RH as a lower bound: `widen_core_of_bddBelow`, `rh_iff_bddBelow` (any constant bound on `{M₀ = 1}` per rung);
  * magic certificates: the photon constant is the photon depth (`weilForm_ge_of_magicP`: `weilForm ≥ (2 − c)M₀²`;
    `energy_le_of_magicP`; `fullLevel_of_magicP`).
* `RungMagic.lean` — each rung is one pointwise certificate for the old kernel: `K_{n+1} = K_n −` the new prime's cosine at the
  endpoint `log(n+1)`, which reads nothing (`Kx_succ`, `spectral_cos_ge`); `RungMagic n` (`K_n` + cosines at frequencies
  `≥ log(n+1)` + `c` × photon kernel at `log(n+1)` `≥ 0`) gives the rung (`weilForm_ge_of_rungMagic`, `widen_core_of_rungMagic`), and
  one per rung gives RH (`riemannHypothesis_of_rungMagic`). The new prime never enters its own rung.

## Open after this session
* No `RungMagic n` (or `WeilMagicP`) certificate is constructed for any `n`. For `n = 2` the target is
  `K₂(τ) + Σ dⱼ cos(τ sⱼ) + c Π_{log 3}(τ) ≥ 0`, `sⱼ ≥ log 3`, any `c`. Coefficients need a search or a structural construction.
* By Krein extension a certificate exists exactly when the rung holds; the structural source in the repo is the Brandt/Hecke side
  (`KreinLanger` orbit kernels, `hodgeRealisation_of_magicP`, unit 44's `windowRealisation_tower`).
* Scope of the band route: `dag/plans/2026-11-07_rung_two_band_scope.md` (routes B–D, corrections).

## Finding, not proved in Lean: `windowRealisation_tower` cannot hold as frozen
`RH.NaturalHodgeWiring.WindowRealisationTower` asks, at every level `x > 1`, for a linear map `v x` from windows into
`ℂ^{(B x).H}` (finite) with `weilForm x g = Re ⟪v x g, v x g⟫` on every photon-free level-`x` window. Then `weilForm x` has rank
`≤ 2·(B x).H` on the photon-free level-`x` windows, an infinite-dimensional space, so some nonzero photon-free window `g` has
`v x g = 0` and `weilForm x g = 0`. At a level `1 < x ≤ 2` the sealed band base gives strict positivity on nonzero photon-free
windows: the cumulative bathtub of `Vendor/Nov01/Stitch.lean` bounds `∫ (τ²+¼)² k ĥ²` below by `S · π ∫ h²` with
`S = phiQ 64 + Σ min(0, Δφ) θ ≈ 10.22 > 0` (`numeric_cert64` states only `0 ≤ S`). So the structure is empty and the open
statement is false at every `x ∈ (1, 2]`. A Lean proof needs: `0 < S` by the same `decide +kernel` evaluation; `poleMoment (Qh) = 0`
for `Qh = h/4 − h''`; `2H + 1` linearly independent photon-free windows (`Qh` for even bumps with disjoint supports); the
finite-dimension pigeonhole. Stopped here at Tom's word, before any of it was written.

## MagicMap.lean: Viazovska's 8D sign mechanism read on a rung (2026-11-07, Tom: "Yes, map it")
Intake only. 18 theorems, no `sorry`, every one `[propext, Classical.choice, Quot.sound]` (`lake env lean`, `#print axioms`).

| Dim8 port (`sphere_packing_mathinc/port/.../g/CohnElkies/`) | rung `n`, `L = log(n+1)` |
|---|---|
| `gRadial_eq_integral_A`, `fourier_g_eq_integral_B`: `sin²(πu/2) · ∫₀^∞ (profile) e^{−πut} dt` | sealed `termK_eq_integral`, `pairing_term`, `weilForm_eq_ground_state`: `k(τ) − k(0) = ∑ₖ ∫₀^∞ 2e^{−(2k+½)u}(1 − cos τu) du` |
| `A_neg`, `B_pos` (`Delta_imag_axis_pos`, `FG_inequality_1`): one-signed profile | `levyTerm_nonneg`, `combEnergy_nonneg`: every jump weight `≥ 0` |
| `g_nonpos_of_norm_sq_ge_two`: the lattice sees past the first shell, `g ≤ 0` there | `levyTerm_split`: a jump longer than `L` is exact mass `farTerm L k · ‖g‖²` |
| `LinearProgrammingBound`: positive diagonal, off-diagonal `≤ 0` | `weilForm_rung_mass`: diagonal `rungMass n · ‖g‖²`, off-diagonal `≥ 0` |

* `weilForm_rung_mass`: on level-`(n+1)` windows, `weilForm n g = 2M₀² + nearEnergy L g + combEnergy n g + rungMass n · ‖g‖²` with
  `rungMass n = k(0) − 2∑_{m≤n} Λ(m)/√m + farMass L`; the new prime's jump sits at the endpoint, is exact mass and cancels its comb mass.
* `widen_core_iff_poincare`: the rung holds iff near + prime jump energy `≥ −rungMass n · ‖g‖²` on photon-free windows;
  `riemannHypothesis_of_poincare`: one per rung gives RH; `poincare_of_rungMagic`: a `RungMagic n` supplies it;
  `weilForm_ge_of_rungMass_nonneg`: `rungMass n ≥ 0` would close the rung with the pole included.
* `rungMass_two_neg`: `rungMass 2 < −24/5 − 97/100 + 2602/1000 < 0` (`k(0) < −24/5`, `√2 log 2 > 97/100`, `farMass(log 3) < 2602/1000`).
  By hand from the closed form `farMass(log 3) = 2(artanh(1/√3) + arctan(1/√3)) = log(2+√3) + π/3` (not in Lean):
  `rungMass 2 = log((2+√3)/π) − γ − π/6 − (3+√2) log 2 ≈ −3.99`.
* Reading: the signs are reversed against Cohn–Elkies. There the termwise sign finishes the proof; here the termwise sign gives
  only `off-diagonal ≥ 0`, and a negative diagonal is left. Rung 2 is a Poincaré inequality on photon-free level-3 windows with
  constant `−rungMass 2 > 3.168`. This fits the `rung_two_magic` receipt (59d1b587): no finite-cosine `RungMagic 2` was found.
* Open: the Poincaré inequality at `n = 2`. Nothing here gives a positive lower bound for the near and prime jump energy on
  photon-free windows; the 8D proof has no counterpart for that step.

### MagicMap, the surface (2026-11-07, Tom: "Yes, chase it", "surface area as well entropy", "the angles and the rotations complex time")
Now 29 theorems in `MagicMap.lean`, no `sorry`, every one `[propext, Classical.choice, Quot.sound]`.
* `autocorr_reflect`: `A_g(u) + A_g(log x − u) ≤ ‖g‖²` on a level-`x` window (a jump and its reflection about the midpoint move the
  whole window); `autocorr_le_half`: `A_g(u) ≤ ‖g‖²/2` for `u ≥ (log x)/2`.
* `nearEnergy_ge_surface`: near jump energy `≥ (farMass((log x)/2) − farMass(log x)) · ‖g‖²`.
* `weilForm_two_ge_surface`: `weilForm 2 g ≥ 2M₀² + surfaceMass2 · ‖g‖²` on level-3 windows, `surfaceMass2 = k(0) − (log 2)/√2 + farMass((log 3)/2)`;
  `surfaceMass2_neg`: `< 0` (Lean bound `< −0.67`). By hand from `farMass((log 3)/2) = 2(artanh 3^{−1/4} + arctan 3^{−1/4}) ≈ 3.291`:
  `surfaceMass2 ≈ −5.372 − 0.490 + 3.291 = −2.572`. The surface takes the rung-2 deficit from `3.988` to `2.572`.
* Doors compared (Tom: "check ... any structural door (Sonin, prolate, Q-map)"): `sonin_trace_identity` is sealed only for
  `1 < x ≤ 2` (archimedean; the prime 2 enters at `log 2`, where rung 2 starts); `rung_two_Q` is a reformulation; `CC.Prolate` is
  operator tooling. None carries a level-3 constant.
* The flip, in complex time (sealed `weilForm_wick`: Weil = cusp kernel − flip; `sech_fourier`: `∫ e^{ωr}/cosh(πr) dr = 1/cos(ω/2)`):
  at the complex angle `ω = iu` the photon reads `cos(ω/2) = cosh(u/2)` and the flip `1/cos(ω/2) = sech(u/2)`. On photon-free
  level-3 windows the flip pairing equals the pairing with `sech(u/2) − (√3/2) cosh(u/2)`, which is within `0.134` of `0` on
  `[0, log 3]`. By hand, not in Lean.
* Open: the bulk. The jumps that stay inside the window must give `≥ 2.572 ‖g‖²` on photon-free level-3 windows. Bounding the
  Lévy weight below by its value at `log 3` gives about `0.71` (by hand). The rest sits in the `1/u` singularity of the weight
  at short jumps, and it needs a quantitative spectral bound; nothing here supplies one.

### MagicMap, the flip then the bulk (2026-11-07, Tom: "Flip, then bulk")
Now 45 theorems in `MagicMap.lean`, no `sorry`, every one `[propext, Classical.choice, Quot.sound]`.
* `integral_sech_half_cos`: `∫ cos(τu)/cosh(u/2) du = 2π/cosh(πτ)` (sealed `sech_fourier` at `ω = 2πiτ`, `u = 2πr`);
  `flipKernel_eq_density`: the flip is the cosine density `(1/4)/cosh(u/2)`.
* `photon_pairing`: `∫_{−L}^{L} cosh(t/2) A_g(t) dt = M₀²`; `flip_pairing`: `(1/π)∫ĝ² flipKernel = ∫_{−L}^{L} (1/4)/cosh(t/2) · A_g(t) dt`
  (`L = log x`). In complex time the photon is `cos(ω/2)` and the flip `1/cos(ω/2)` at `ω = it`.
* `flip_decouple`: on photon-free windows the flip pairing is at most `2L · sup|(1/4)/cosh(t/2) − c cosh(t/2)| · ‖g‖²`;
  `flip_decouple_three`: at level 3, `≤ (2 log 3/25)‖g‖² ≈ 0.088‖g‖²` (`c = 7/32`).
* `photonFree_jump_identity`: photon-free ⇒ `∫₀^{L} cosh(u/2)(‖g‖² − A_g(u)) du = 2 sinh(L/2) ‖g‖²`: the pole condition pins the
  cosh-average of the jump costs. `nearEnergy_ge_photon`: near energy `≥ 2 tanh(L/2) · jumpDensity L · ‖g‖²`, with
  `jumpDensity L = 2e^{−L/2}/(1 − e^{−2L})` (`hasSum_jumpDensity`); at `L = log 3` this is `9/(4√3) ≈ 1.299` (surface gave `0.926`).
* `weilForm_two_ge_photonFree`: photon-free level-3 windows have `weilForm 2 g ≥ photonFreeMass2 · ‖g‖²`;
  `photonFreeMass2_neg`: `< 0` (Lean bound `< −1.38`). By hand: `−5.372 − 0.490 + 2.364 + 1.299 = −2.199`. Rung-2 deficit:
  `3.988` (diagonal) → `2.572` (surface) → `2.199` (photon bulk).
* Reading: every bound so far uses `A_g` only through pointwise facts (`|A_g| ≤ ‖g‖²`, reflection, half-window) and one linear
  identity (the photon). The rung needs more than these: the positive-definiteness of `A_g` on `[−L, L]` as a whole, which is
  the original problem. Nothing here closes the remaining `2.199`.

### Test: what the Maass–Selberg inequality gives at rung 2 (2026-11-07, Tom: "Yes, test it"). Analysis by hand; no new Lean.
Input: `fold_rungs/EisensteinRung.lean`, `ms_line_nonneg` (hypothesis `MaassSelbergRealisation T`, a named classical input).
* **Phase form.** With `Λ(1 + 2ir) = |Λ| e^{iθ(r)}`, `φ(½ + ir) = e^{−2iθ}` and `ms_line_nonneg` reads `Θ′(r) + sin Θ(r)/r ≥ 0`,
  `Θ = 2θ + 2r log T` (the classical `‖Λ^T E(·, ½ + ir)‖² ≥ 0`). With `Λ = π^{−s/2}Γ(s/2)ζ(s)`:
  `4 Re Λ′/Λ(1 + 2ir) = 2 contKernel(r) + 2 log 2 + 4 Re ζ′/ζ(1 + 2ir)` (`contKernel` the cusp kernel of `HornWick.Wick`).
  So, pointwise for `r > 0`: `2 contKernel(r) + 2 log 2 + 2 log T + 4 Re ζ′/ζ(1 + 2ir) + sin Θ(r)/r ≥ 0`.
* **Far primes.** `ζ′/ζ(1 + 2ir) = −∑ Λ(n) n^{−1} n^{−2ir}`: every frequency `2 log n ≥ log 4 > log 3`. On a level-3 window the
  sum reads nothing except the pole of `ζ` at `1`: `∫₀^∞ ĝ² Re ζ′/ζ(1 + 2ir) dr = (π/4) ĝ(0)²` (limit `δ → 0⁺` of `1 + δ + 2ir`;
  the pole leaves a point mass at `r = 0`). The coefficients `−4Λ(n)/n` have infinite `ℓ¹` mass, which is consistent with the
  `rung_two_magic` receipt (finite far-cosine certificates were stopped by the `ℓ¹` tail bound at every size).
* **What it gives.** Integrating against `ĝ²` on a level-3 window:
  `(1/π)∫ ĝ² contKernel ≥ −(log 2 + log T)‖g‖² − ĝ(0)²/2 − (1/2π)∫₀^∞ ĝ² sin Θ/r`. With `weilForm_wick` (Weil = cusp − flip),
  `flip_decouple_three` and `autocorr_le_half` (prime 2 at half strength), on photon-free level-3 windows:
  `weilForm 2 g ≥ −(log 2 + log T + 2 log 3/25 + (log 2)/√2)‖g‖² − ĝ(0)²/2 − (1/2π)∫₀^∞ ĝ² sin Θ/r`.
* **T.** The classical relation needs `T ≥ 1`. The `Prop` admits every `T > 0`, but for small `T` it is false (`2 log T → −∞`
  breaks `ms_line_nonneg` at every `r`), so only `T ≥ 1` is usable; best `T = 1`, `log T = 0`.
* **Verdict: does not close rung 2.** The constant part of the deficit is `log 2 + 0.088 + 0.490 ≈ 1.27` (against `2.199` from
  `photonFreeMass2`). The `sin Θ/r` term has no sign, and `|sin Θ/r| ≤ 1/r` only gives about `0.1‖g‖²` when `ĝ` sits near `r ≈ 5`
  (a rough estimate, not a bound). So the Maass–Selberg route lowers the deficit to roughly `1.2–1.4`, not to `0`. The `log 2` is the
  duplication `log 2π − log π` between the cusp kernel `Re ψ(½ + ir) − log 2π` and `Λ` on `Re s = 1`.
* **Not in Lean, and why.** The far-prime reading needs dominated convergence for `ζ′/ζ(1 + δ + 2ir)` as `δ → 0⁺`, i.e. a growth bound
  for `ζ′/ζ` on `Re s = 1` (classically `≪ log |r|`). The pin has `ζ ≠ 0` on `Re s ≥ 1` and the bound near `s = 1`
  (`log_deriv_riemannZeta_add_inv_sub_bounded`), not the growth bound. The `sin Θ/r` term has no Lean control either.

### Correction (2026-11-07, Tom: "see if you made an error")
* **The scale I missed.** `compute/receipts/2026-11-07_rung_two_magic/RESULTS.md` records the duality bound: the best possible
  rung-2 margin is at most `λ(3) = 9.451·10⁻⁴ ‖g‖²` on photon-free level-3 windows. I never compared my bounds with it. Each
  split-and-bound step above gives away far more than the whole margin: the flip (`≤ 0.088`, about 93 × `λ(3)`), the prime 2 at
  half strength (up to `0.49`), and the pointwise relaxations of `A_g` (surface, photon bulk: deficits `2.57`, `2.20`). None of these
  routes can close rung 2, whatever the bulk gives, because each fixed loss already exceeds `λ(3)`. A proof has to treat the rung
  form as one quadratic form, to about `10⁻³` relative accuracy; no piece may be bounded on its own.
* "The flip is nearly invisible" (my words, and the `flip_decouple_three` docstring, now corrected) was wrong at the scale that
  matters: `0.088 ‖g‖²` is small next to the mass `3.99`, but large next to the margin.
* **Maass–Selberg sin term.** `|sin Θ/r| ≤ 1/r` is not even a finite bound against `ĝ²` unless `ĝ(0) = 0` (`∫ ĝ²/r` diverges at
  `r → 0`). The term is bounded near `0` only because `Θ(0⁺) = −π` (the pole of `Λ` at `1`), so `sin Θ(r)/r → −Θ′(0⁺)`. The
  "about `0.1 ‖g‖²`" was an estimate for `ĝ` sitting near `r ≈ 5`, not a bound; it stays an estimate.
* Unchanged after re-checking: `Lam = completedRiemannZeta` (so the Γ-factor split `4 Re Λ′/Λ(1 + 2ir) = 2 contKernel + 2 log 2 +
  4 Re ζ′/ζ(1 + 2ir)` holds); the `σ → ½⁺` limit of the Maass–Selberg diagonal; the phase form `Θ′ + sin Θ/r ≥ 0`; the far-prime
  reading `(π/4) ĝ(0)²`; every Lean statement and the numbers `3.988`, `2.572`, `2.199`, `1.27`.

## GoldenStep.lean: the golden step, read exactly (2026-11-07, Tom: "you get one gap then it grows", "why its phi^ scaling", "Yes, look for it")
Intake only. 3 theorems, no `sorry`, standard axioms.
* `golden_step_gap`, `hcomp_iff`: the comparison `hcomp` of the sealed `golden_step_of_comb` is exactly
  `weilForm (x^φ) (h(·/φ)) ≥ φ · weilForm x h` (from the sealed `weilForm_dilate`): the form of the window dilated by `φ` is at least `φ`
  times the form before.
* `golden_quotient_mono`: if `hcomp` holds for every level-`x` window, a bound `weilForm x h ≥ μ‖h‖²` on level `x` passes to level
  `x^φ` with the same `μ` (`‖h(·/φ)‖² = φ‖h‖²`). So "the gap grows by `φ`" (absolute) is "the gap per unit mass does not shrink".
* Against the receipts: it shrinks. `2026-10-30_ground_state`: whole-form `λ_min = 2.487·10⁻⁸` at `x₀ = 2.99`, the ground state's
  `ĝ` vanishing at `γ₁` to `2.2·10⁻⁵` (`3.9` at `1.5`, `0.17` at `1.99`); `2026-11-01_parity_gap`: the margin `1.2·10⁻³` at `x = 2`,
  `5.3·10⁻²³` at `x = 6`; LIVE_PROOF: "stable but gapless". So `hcomp` cannot hold for every window at the first golden steps; the
  golden induction (sealed, RH-strength) is not fed by `golden_step_of_comb` in its universal form. Inference from receipts, not Lean.
* Why, by the explicit formula (`W(g) = ∑_ρ ĝ(γ_ρ)²`): the dilation sends `ĝ(γ)` to `φ ĝ(φγ)`, so `hcomp` compares
  `φ ∑ ĝ(φγ)²` with `∑ ĝ(γ)²`. For every window that needs the zeros to be self-similar under `γ ↦ φγ`; ζ's zeros are not (their
  density grows like `log γ`). The `φ` scaling is real on the Brandt/Hecke side: `2026-10-29_golden_cone` (POS) has `T₂|_V`
  eigenvalues `1/φ` and `−φ` at the golden levels, with the golden Weil element totally positive in `ℚ(√5)`.

## GoldenRH.lean: the golden field below level 4 (2026-11-07, Tom: "Yes, GoldenRH", "23 is the leech")
Intake only. 6 theorems, no `sorry`, standard axioms (`decide` for the three `χ₅` values).
* The sealed door `zeta_ne_zero_of_goldenRH` takes `GoldenRH` (`ζ · L(χ₅) ≠ 0` on `Re s > ½`, the Dedekind zeta of `ℚ(√5)`). It is
  stronger than RH: it also asks RH for `L(χ₅)`.
* `goldenWeight_two`, `goldenWeight_three`: `2` and `3` are inert, weight `0`; `goldenWeight_four`: the first weight is `2 log 2` at
  the norm `4`. `goldenComb_eq_zero`: on level-`x` windows with `x ≤ 4` the golden comb reads nothing. `goldenWeilForm_le_four`: there
  the golden Weil form is `2M₀² + (1/π)∫ ĝ²(2k + log 5)`, purely archimedean.
* So, on photon-free windows at levels `≤ 4`, positivity of the golden form is (by hand) `arch(g) ≥ −(log 5/2)‖g‖² ≈ −0.805‖g‖²`,
  with `arch(g) = (1/π)∫ ĝ² k`: one archimedean spectral question, with the conductor's slack `0.805` in place of `ζ`'s rung-2
  margin `9.45·10⁻⁴`. My lossy bounds give only `arch ≥ −2.07‖g‖²` at level 4 (`k(0) + farMass(log 4) + 2 tanh(log 2) jumpDensity(log 4)`
  `= −5.372 + 2.026 + 1.28`); the true archimedean ground energy at level 4 is not measured. Not in Lean: the Weil criterion for
  `ζ · L(χ₅)` (only `ζ`'s is in the repo).
* "23 is the leech": `S₂(Γ₀(23))` is the golden newform's space (the repo's `T₂` spectrum at Brandt level 23 is `{3, φ⁻¹, −φ}`); 23 is
  also the Golay prime (the extended quadratic-residue code mod 23 is the binary Golay code, which builds the Leech lattice;
  standard, not in the repo). The repo's ladder (`LIVE_PROOF.md`: `d = 8, 16, 24, 32` with spins `3, 7, 11, 15`, `15 = H(167)`) would put
  `H(23) = 3` at the `E8` rung, not Leech: the two readings of 23 do not yet agree.
* **Measured** (`compute/receipts/2026-11-07_golden_arch_ground`, registered a4598515 before the run): the archimedean-only even
  photon-free minimum is `λ_arch(2) = 0.5470`, `λ_arch(3) = 0.0825`, `λ_arch(4) = −0.1543` (converged, J = 40 vs 60). Above
  `−(log 5)/2 = −0.8047` by `0.650`: the golden form is positive on even photon-free windows through level 4, minimum `≈ 1.30‖g‖²`
  there, against `ζ`'s `9.45·10⁻⁴` at level 3. Verdict by the registered rule: inconclusive, because I wrote the validation
  against widen_budget's `J = 80` value while running `J = 60` (the `J = 60` row matches widen_budget's own `J = 60` row in all 20
  digits). Numerical only; levels above 4, where the golden comb enters, are not covered.
* **Measured through the first golden primes** (`compute/receipts/2026-11-07_golden_comb`, registered 8f60145f, verdict positive): the
  golden form's even photon-free minimum is `1.30, 0.756, 0.308, 0.111, 0.0360, 0.0119, 0.00322, 0.000875` at levels 4–11, positive and
  `10⁷`–`10³⁶` times ζ's at the same levels. It still decays, about `3.7×` per level at 10–11 against ζ's `10⁴`–`10⁵`: the golden field
  slows the decay, it does not give a fixed gap.
* **Split primes do not stand out** (`compute/receipts/2026-11-07_golden_split`, registered a63b4880, verdict negative): through level 21
  the golden minimum falls `3.2–3.4×` per level (`m(21) = 1.1·10⁻⁸`, still positive); where the split prime 11 enters the drop is
  smaller (`2.91`) than its neighbours', where 19 enters it is the same. LIVE_PROOF §8 entry the same day.

## Session close (2026-11-07, Tom: "lets move everything we have into the intake ... close it up")
Files from this session, all intake: `MagicMap.lean` (45), `GoldenStep.lean` (3), `GoldenRH.lean` (6), this `NOTES.md`; receipts
`compute/receipts/2026-11-07_golden_arch_ground` (inconclusive by its rule; λ_arch(4) = −0.1543), `…_golden_comb` (positive),
`…_golden_split` (negative, LIVE_PROOF §8); generator `compute/sage/golden_comb/golden_comb.py`. Open where this stopped: rung 2
(`widen_core` at `n = 2`) is open; the golden form is positive numerically through level 21 but decays (about `3.3×` per level), so
`GoldenRH` gives no fixed gap; the Weil criterion for `ζ · L(χ₅)` and its explicit formula are not in Lean.
