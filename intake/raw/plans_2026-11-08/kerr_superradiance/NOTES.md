# kerr_superradiance — notes (2026-11-08)

Tom: "there is a prefered direction and prefered spin you are aligned or antialigned", "you go it", "Yes, build it", "should be
a ward idnetiify in there sa well", "test though if it works", "lets put it in the intake please". Builds on
`raw/plans_2026-11-07/kerr_complex_time/` (every fold rung `D` is the Kerr black hole `M = D/4`, `a = √(D − 1)/2`, `r₋ = ½`,
`r₊ = (D − 1)/2`). Intake, not built; nothing frozen, `FinalCheck` and `dag/ROUTES.md` unchanged.

| file | theorems | what it proves |
|---|---:|---|
| `Superradiance.lean` | 4 | rung-`D` horizon angular velocity `Ω_H = 2/(D√(D − 1))`, `1` at `D = 2`; flux sign `ω(ω − mΩ)` negative exactly on `0 < ω < mΩ`; `m ≤ 0` never superradiant |
| `ModeMap.lean` | 5 | `ω(ρ) = −i(ρ − ½)`; Hecke eigenvalue `ℓ^ρ + ℓ^{1−ρ} = 2√ℓ cos(ω log ℓ)`; `Re ω = Im ρ`, `Im ω = ½ − Re ρ`; `ω` real iff `Re ρ = ½`; photon `ω = −i/2` |
| `WardSpectral.lean` | 5 | Ward identity `−(s − 1)∫₀^L −e^{(1−s)u} du = 1 − e^{(1−s)L}`, zero at `s = 1`; `SpectralPositivity ↔ RH.Thesis.RiemannHypothesis` through the sealed `photonFree_iff_rh` |

Each `.lean` ends with `#print axioms`; its `lake env lean` output is the `.out` beside it. All 14 declarations:
`[propext, Classical.choice, Quot.sound]`. No `sorry`.

## 1. Superradiance on the rungs

`omegaH_rung`: `Ω_H = a/(r₊² + a²) = 2/(D√(D − 1))` for `D > 2`; the formula is `1 = 1/(2M)` at `D = 2` (`omegaH_two`), the
extremal end, where the band `0 < ω < mΩ_H` is widest. `flux_neg_iff`: for `ω > 0`, `ω(ω − mΩ) < 0` iff superradiant.
`not_superradiant_anti`: `m ≤ 0` and `Ω ≥ 0` exclude it. The flux-sign rule is Kerr's; only its algebra is in Lean.

## 2. The mode map

`ω(ρ) = −i(ρ − ½)` sends a strip point to a mode `e^{−iωt}`. `hecke_eq_cos` identifies the Toeplitz angle of the Hecke
picture (`a = 2√ℓ cos θ`, PSD iff `θ` real) with `ω log ℓ`, against the sealed window Hecke symbol `p^s + p^{1−s}`
(`RH.EisensteinRung.cosTransform_heckeW_eisenstein`, intake). `omega_real_iff`: every mode real is RH on the mode side.
`omega_photon`: `ω(1) = −i/2`, decay rate `½`, equal to `κ₋ = (D − 2)/D` at the photon rung `D = 4` only.

**Finding (by hand, not in Lean).** With `m` the window parity (even `m = 0`, odd `m = 1`), every zero is outside the
superradiant band: `Re ω = Im ρ ≥ 14.13…` while `Ω_H ≤ 1` on every rung, so `mΩ_H < Re ω` for `|m| ≤ 14`. With that `m` the
bands do not line up, and an off-line zero would be a non-superradiant unstable mode; for Kerr, excluding those is mode
stability (Whiting), a positivity argument, not superradiance. No `m` on the Weil side is identified.

## 3. The Ward step and the spectral step

`ward_identity` is identity (I) of `compute/receipts/2026-10-26_ward_identity/` (`1 − P^{1−s} = −(s − 1)∂ₛK_{log P}(s)`,
`K_L(s) = ∫₀^L (e^{(1−s)u} − e^{−u})/u du`), with `∂ₛK_L(s)` written as `∫₀^L −e^{(1−s)u} du`; the differentiation under the
integral sign is not formalised (the intake `openai_bridge/lean/OAI/Bridge/WardGrassmann.lean` has `hasDerivAt_wardIntegrand`,
not sealed). `ward_photon`: the factor vanishes at `s = 1`: the photon subtraction is exact.

`SpectralPositivity` (the Källén–Lehmann form: on photon-free windows, at every level, `weilForm x g = ∫ ‖F g‖² dμ`) gives RH
(`rh_of_spectral`) and follows from it with `μ = δ₀`, `F g = √(weilForm x g)` (`spectral_of_rh`). So `spectral_iff_rh`: as a
hypothesis it is RH, and it carries information only when `F` and `μ` are constructed independently of the sign (in QED,
unitarity of a Hilbert space of states; here, a Hilbert–Pólya space, which does not exist).

## 4. The same open input, by its other names (read from the sealed statements, 2026-11-08)

`RH.DimensionCollapse.rh_iff_e8Lines`, `rh_iff_d4Lines`, `RH.LineCount.riemannHypothesis_iff_count`,
`RH.Thesis.PhotonFree.photonFree_iff_rh` are equivalences; `RH.JHCollapse.e8Lines_of_jensen` needs every `jensenPoly d 0`
hyperbolic (Pólya's equivalent of RH; Griffin–Ono–Rolen–Zagier give fixed `d`, large shift only); `hardy_e8`, `hardy_d2` give
infinitely many zeros on the lines, not all. `E₈`'s theta series is `E₄` (weight 4, level 1, no cusp part): its Mellin
transform is `ζ(s)ζ(s − 3)` up to a gamma factor, so it carries the photon only. The natural Hodge no-go
(`raw/plans_2026-11-07/natural_hodge/RealisationNoGo.lean`) kills the `fricke_fixed` clause, not linearity or Hecke
equivariance; a grading that anticommutes (chirality) is not ruled out by it. The open input is one statement in each
language: photon-free positivity, `κ = 1` for the pole-free form, spectral positivity, Jensen at shift 0, `N₀ = N`.

## What none of this does

It does not touch `RH.Stitch.TransferStep.widen_core`. It names the open input (`SpectralPositivity`, proved equivalent to RH)
and maps the Kerr picture onto the Hecke one (`hecke_eq_cos`); it supplies no `F`, no `μ`, no azimuthal number, no sign.
