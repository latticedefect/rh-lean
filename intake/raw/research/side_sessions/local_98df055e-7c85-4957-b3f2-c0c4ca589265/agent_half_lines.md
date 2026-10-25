# The ½ chain's free-row lines (agent_half_lines, 2026-10-24)

Task: remove the ½-chain leaves tied to OpenAI's x-line `51/100` from
`HalfChainMotive.riemannHypothesis_half_motive`. (Draft; the final state is at the end.)

## Trace (Lean)
- `scripts/HalfLinesDirty.lean`: in the closure of `riemannHypothesis_half_motive` (descent copies not entered),
  the declarations whose statement carries `51/100` (LINE) or OpenAI's tail cap `1/50 = 2·51/100 − 1` (CAP, every
  `FirstTail` statement), and for each free-row leaf the `51/100`-declarations of OpenAI's original proof (LEAF).
- `scripts/HalfLinesUsers.lean`: the ½-chain users cone of each leaf (what a statement change must thread through).
- `scripts/HalfLinesLeaves.lean`: the sorry leaves of the motive theorem.
- `scripts/HalfLinesEnergyListing.lean`: the copy set of the energy chain (68 declarations, 59 modules) for gen_half.

## What carried the band, and what replaced it
1. Free rows (`calibrated_physical_tuple_sum_half`, `continuedRowOnLines_x_transport_half`; at σ = β + 8e, υ = ½):
   OpenAI's first-region Euler bounds are proved on Re x ≥ 51/100 but hold on Re x ≥ ½ with OpenAI's own proofs
   (`HalfLinesEuler`: only `‖R‖ ≤ Q^{−26/25}`, `E = Q^{−103/100}` move; the binding `E·L ≤ Q^{−1−min(eps,1/50)}` is an
   equality at x = ½, z = 17/50). What the line really needs is the tail margin: OpenAI pays it with
   `FirstTail (1/4)` (cap 1/50) and `σ + υ ≥ 5/4`. At ½ the margin is a parameter `ε₀` with `FirstTail ε₀ S` and the
   line `½ + 2ε₀ ≤ σ`. For the small rows `ε₀ = 4e` and the tail is OpenAI's own `SourceData.first : FirstTail (4e) S`
   (already in `canonical_probe_minus_cube_half`), with `½ + 8e ≤ β + 8e` from `½ ≤ β`. Lines σ ∈ {2, 3} take
   `ε₀ = 1/4` (or 1/50 via `of_ge_one_fiftieth` on σ ≥ θ).
   - `HalfLinesRows`: OpenAI's x-contour move on any line l > ½ (`first_x_integral_eq_line`), analyticity from
     OpenAI's `unramifiedProduct_first_analytic_x` on `max(½, 1+eps−Re w) < Re x` instead of the 101/200 neighborhood.
   - `HalfLinesSelected`: OpenAI's selected local factors on Re x ≥ ½: the ramified row terms are ≤ 2Q^{−x+½}
     (OpenAI's `max(1−Re w,0)` needs x ≥ 3/5; the slot sum already weakens to N^{½}); the unramified factor takes
     the margin `1 + μ ≤ Re x + Re w` (OpenAI used 5/4).
2. z- and w-contour moves (`continuedRowOnLines_z_transport_half`, `nonprincipal_w_integral_eq_half`): used only on
   the line Re x = 3, so their statements keep OpenAI's `θ ≤ Re x` (the ½ substitution had weakened them to ½).
3. The terminal energy certificate (`terminal_band_half`): OpenAI's proof uses β only as an upper bound for the zeros
   (`zeroMaximum ≤ β` needs `51/100 ≤ β`, the detector rectangle's floor). The copy `Bridge/HalfLinesEnergy/` (59
   modules, generated) is OpenAI's energy chain with `β → betaLine = max β (51/100)` (`HalfLinesBeta`), and the ½
   chain calls `terminal_certificate_line` (κ = 3/4 + 2Δ ≥ 2·betaLine − 1 since betaLine ≤ β + 1/100).

## Files
- `lean/scripts/half_lines_patches.py` (½-chain patches; with `BOUNDARY_CFG=half_lines_patches` it is the energy
  copy's config: `python3 scripts/gen_half.py <SP>/half_lines_energy_listing.txt`).
- `lean/OAI/Bridge/HalfLinesEuler.lean`, `HalfLinesRows.lean`, `HalfLinesSelected.lean`, `HalfLinesBeta.lean`,
  `HalfLinesEnergy/` (generated).
- `lean/scripts/HalfLinesDirty.lean`, `HalfLinesUsers.lean`, `HalfLinesLeaves.lean`, `HalfLinesEnergyListing.lean`.
- Listings: `<SP>/half_lines_energy_listing.txt` (new); `<SP>/half_listing_half.txt` unchanged.

## Final state (2026-10-24 ~01:55, built, `wiring_report.sh` re-run)
`HalfChainMotive.riemannHypothesis_half_motive`: 23 sorry leaves (was 31) + `[OPEN] NoCommonZeroAt (1/2)`.
- Gone from the ½ chain: `continuedRowOnLines_x_transport_half`, `continuedRowOnLines_z_transport_half`,
  `nonprincipal_w_integral_eq_half`, `calibrated_physical_tuple_sum_half`, `terminal_band_half` (deleted, no consumer);
  also un-sorried below them: `continued_selected_tuple_with_correction_half`, `calibrated_physicalRow_w_growth_half`;
  the selected Euler leaves they exposed (`unramifiedSelected_bound_half`, `ramifiedSelected_bound_half`) are bypassed
  by `HalfLinesSelected`. No new named input.
- Remaining ½ leaves (10): Euler region ×6 (`unramifiedClosed_open_region_bound_half`, `..._second_region_bound_half`,
  `open_region_denominators_half`, `marked_bound_half`, `principal_marked_error_bounds_half`,
  `region_marked_error_bounds_half`), source margins ×3 (`floor/balanced/high_source_margin_half`; the floor bin
  sits at `a = 51/100` but fails on the high wall `θ + c = −3/16`, not on the line), low side ×1
  (`source_compensated_gram_sqrt_half`). Descent: 13.
- Step B pointer: `continuedRowOnLines_x/z_transport_descB`, `calibrated_physical_tuple_sum_descB`,
  `sourceRowTerm_selected_base_descB` are the same line issue at θ_B = 30001/48000 (σ + υ ≥ 1.125 < 5/4; OpenAI's
  ramified exponent `max(1−Re w,0)` needs Re x ≥ 3/4 when Re w ≥ 1). The `_line` lemmas (Re x ≥ ½) apply there as is;
  with FirstTail(1/4) the margin eps = 1/25 suffices at θ_B (`of_ge_one_fiftieth`).
- Final trace (`half_lines_trace_final.txt` here): 290 declarations of the closure carry `51/100` in their statement
  (175 copies: 103 HalfChain — the central/cube grid `a = 51/100 + e·k`, the floor bin —, 65 HalfLinesEnergy with
  `51/100 ≤ betaLine` now trivial, 6 HalfLines files; 115 OpenAI originals: Hecke detector rectangle, PrimeRows
  cube/central, Detector); none is a sorry leaf. 197 carry the tail cap `1/50` (all `FirstTail` statements).
