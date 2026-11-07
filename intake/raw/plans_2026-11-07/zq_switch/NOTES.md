# zq_switch + sonin_fourier — notes (2026-11-07)

Tom: "stop here and lets get this all into intake plase". Intake only: nothing here is in `Theorems/`, `dag/nodes.yaml` or the
lock. Every `.lean` file below compiles with `lake env lean <file>` at the pin (recompiled 2026-11-07, 0 errors, no `sorry`), and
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
