> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# 2026-11-07 — scope: the band method at level 3 (the `n = 2` rung)

Tom: "Yes, scope it" (after `intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean`). Scope only: nothing below is run or built.

## Target
`widen_core` at `n = 2`: `0 ≤ weilForm 2 g` for every level-3 window `g` with `poleMoment g = 0`. Sealed equivalent forms:
`RH.Hammer.WidenTwo.widenCore_two_iff` (`∫₀^∞ ĝ² K₂ ≥ 0`, `K₂ = k − √2 log 2 cos(τ log 2)`, through `weilForm_two_fourier`) and
`rung_two_Q` (pole removed: `∫₀^∞ ĥ² (τ² + 1/4)² K₂`). From `OneWindow.lean`: `widen_core_of_bddBelow` (any lower bound for
`weilForm 2` on level-3 windows with `M₀ = 1` suffices), `rung_two_of_energy` (photon energy off 0 along the dilation path `[2, 3]`).

## What exists
* **Sealed, level 2 (the method that worked):** `photonFree_le_two` via `Vendor/Nov01/Stitch.lean`: `exists_Qpre`, `cosTransform_Q`,
  `plancherel_window`, `cumulative_bathtub`, band nodes `T = j/4`, `j ≤ 64` (rational `LDLᵀ` of the degree-`2M` Taylor kernel,
  `decide +kernel`), `k` tables from `termK`, final sum `numeric_cert64` (+10.22). Support `a = 0.347 ≥ log 2 / 2`. Its header: the
  eigenvalue (not Hilbert–Schmidt) bound is what extended the reach "from 17/10 to 2".
* **Sealed, `n = 2`:** `weilForm_two_fourier`, `widenCore_two_iff`, `rung_two_Q`, `K2_tail` (`K₂ ≥ 0.02` for `τ ≥ 24`), `k_24`,
  `partial_24`, `sqrt2_log2_lt`, `primeComb_two`.
* **The thesis band base** (`intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/BandKernel.lean`, `stability_band_299`): whole-form
  Weil positivity (pole term included) for every window at every level `1 < y ≤ 2.99`, from `hM` (a 45×45 pencil), `hδ`, `hS`.
  `hδ`, `hS` are proved (plan `2026-10-30_band_base.md`). `hM` is open; unit 28 (`2026-11-02_unit28_band_enclosure.md`, `BandHM`,
  `ArchEnclosure`, vendored) reduces it to a minorant plus a pencil inequality and encloses `k` to `2.5·10⁻¹³`.
* **Receipts:** `2026-10-30_band_sweep` (MIXED: the cheap certificate does not exist; the `hM` pencil is indefinite for every
  cutoff `T ≤ 30`); `2026-11-02_band_hM` (`λ_min = 2.49·10⁻⁸` at `a = log 2.99/2`, slack 2 % of it, about 9–12 digits per entry,
  `δa/a = 10⁻³` costs 88 % of the slack); `2026-10-30_rung_x2` (the margin shrinks toward the prime: `7·10⁻²` at 1.5, `7·10⁻³` at
  1.8, `10⁻³` at 1.99).

## Routes
**A. The level-2 bathtub, moved to support `log 3/2` and kernel `K₂`.** Not viable as it stands: the level-2 method's reach ends at
`x = 2`, and `band_sweep` shows no cheap certificate near level 3. Dropped.

**B. The thesis band base, then the step from 2.99 to 3.**
1. `hM` at `(x₀, T₀, J₀) = (2.99, 45, 45)`, in the order of `2026-11-02_unit28_band_enclosure.md` §6:
   (i) a piecewise-polynomial minorant of `m − μ` on `(0, 45]` to `3·10⁻¹¹` (about 14 pieces of degree 29, estimated, not run);
   (ii) about 1035 exact pencil entries `∫_{piece} τʳ ĉⱼĉₖ` (entire integrands, rational Taylor series with factorial tails, an
   enclosure of `a = log 2.99/2`);
   (iii) Legendre transport from the monomial basis (Gram pivots span `10^98.8`) and a 45×45 rational `LDLᵀ` with 12-digit entries,
   kernel `decide`; then `ldl_psd`, the remainder, `hM_of_minorant`.
   This is a kernel-checked certificate (`Certificates/`, `decide` only), the same kind as the sealed level-2 base.
2. `stability_band_299` gives whole-form positivity on `(1, 2.99]`: through `OneWindow.lean` this is the energy margin at
   every level `≤ 2.99` (`base_level_two_iff_energy`, `posSpan_iff_energy`), so it also closes the margin chain's base case.
3. **The step 2.99 → 3**, pure analysis, no numerics: `weilForm 2 = weilForm y` on level-`y` windows for `2 ≤ y < 3`, and the
   `n = 2` rung is photon-free positivity of the same form on level-3 windows. Needed: a level-3 photon-free window is a limit of
   level-`y` photon-free windows (`y → 3⁻`, by dilation plus a pole correction) along which `weilForm 2` is continuous. Lean-sized;
   no certificate.

## Risks
* `hM`'s margin is thin (2 % of `λ_min`), computed in double precision; the rational witness was shown for the rounded matrix,
  not the true one, and `a` must be enclosed to better than `10⁻⁵` relative.
* The margin shrinks toward each prime (`rung_x2`): Route B gives the band up to 2.99, and step 3 needs only `≥ 0` in the limit,
  but the next rung (`n = 3`) would start again from a margin that has gone to zero at the prime 3.
* One rung is not RH: every `n ≥ 2` is needed (`rh_iff_bddBelow`).

## Correction to the 2026-11-07 base-case report
I said the level-2 margin has no slack, so no slack-based certificate could reach it. That was not established. The 10⁻¹⁵
eigenvalues of `cand_connes` are in the polynomial-basis Gram normalisation, and the `R = −1/2` of K4 is a property of the receipted
spans, not a proved limit. The thesis band base asserts whole-form positivity on `(1, 2.99]` with a positive (thin) pencil margin.
The correct statement: the margin is a separate, open quantitative fact; photon-free data alone cannot give it
(`photonFree_data_blind`); Route B would.

## Order, if Tom says go
Step 3 first (Lean logic, no numerics, in intake), then `hM` (i)–(iii) only with Tom's yes to a kernel-checked certificate.

## What the repo already has that this scope missed (Tom: "no you're not looking at what we have")
* **Magic certificates** (`RH.Hammer.WeilCohnElkies`, sealed): `pfLevel_of_magic` — a pointwise inequality
  `(τ² + 1/4)² K_x(τ) + Σ cᵢ cos(τ tᵢ) ≥ 0` (`τ > 0`) with every `tᵢ > log x` gives `PFLevel x`: far cosines are invisible to level-`x`
  windows (`autocorr_eq_zero_of_far`). Variants `pfLevel_of_magic2/D/E/P`, `riemannHypothesis_of_magic2/E/P`. **Route C:**
  `WeilMagic 3` gives `PFLevel 3`, hence the rung (`widen_core_iff`), with no band base and no limit. Pointwise, so it is checked
  cell by cell like the band's `cell64`/`tail64`, with no eigenvalue pencil.
* **The domination step** (sealed): `fullLevel_succ_of_domination`, `fullLevel_of_domination` — full positivity at one level plus a
  pointwise domination of the stretched kernel up to far cosines gives full positivity at the next. With `weilForm_dilate`,
  `cosTransform_dilate`, `arch_drop`. `WidenEps` records that the cosine-free comparison is dead at `τ = 0`; the far cosines are what
  can lift `τ = 0`. **Route D:** full positivity at 2.99 (route B) plus one domination step to 3.
* **The photon double** (`zeta_ne_zero_of_photon_double`: `W = ‖Ag‖² − ⟪u, Ag⟫²`, `‖u‖ ≤ 1`) is the energy margin of
  `OneWindow.lean` (`R ≤ −1/2`) in Hilbert-space form; **`parity_gap`** (receipt 2026-11-01) measured it as `1 + 2R₊ ≤ 0`,
  saturating `1.2·10⁻³` at `x = 2` and `5.3·10⁻²³` at `x = 6` (about `e^{−11x}`, log-concave).

## Correction to step 3 (same day, before any Lean was written)
Step 3 does not connect to step 1. The band base gives levels `≤ 2.99` only; a limit `y → 3⁻` needs photon-free positivity at every
level `y < 3`, and perturbing from 2.99 to 3 is ruled out by the margin (`band_hM`: `δa/a = 10⁻³` costs 88 % of it; 2.99 → 3 is
`δa/a ≈ 3·10⁻³`). What survives:
* the left-limit lemma (positivity of `weilForm 2` on level-3 photon-free windows iff on level-`y` ones for every `y < 3`) is true
  and Lean-sized, but needs dilation continuity of the Weil form, which is not sealed (`RH.Flips` takes `DilationContinuous` as a
  hypothesis), and it is fed only by a family of band certificates approaching 3;
* the direct fix is `hM` at `x₀ = 3` itself: on level-3 windows `weilForm 3 = weilForm 2` (`weilForm_succ_eq`), so a band base at
  `x₀ = 3` gives the rung with no limit. Its margin at 3 is not measured.
