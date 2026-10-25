# The archimedean / Weil-positivity / payment strand, read (2026-10-24 late)

Reader: an Opus agent, read-only. Covered: Bridge `ArchimedeanJoin`, `Throat`, `Archimedean`, `JacobiTower`, `WeilParity`,
`PaymentPhoton`; OAI ports `RHProof/{WeilReduction, ThroatMeasure}`, `ClassicalRH/Confluence/{StabilityTheorem, CloseTarget,
PoleParity}`; thesis Lean `lean_rh_final/RiemannHypothesis/{Payment, ArchKernel, BalanceLimit, Collapse, MirrorSplit,
Oscillator, PerPlace, Close, PaymentRegimes, Retirement, EnvelopeDecomposition, Target, WeilForm, ArchWeld, DigammaQuarter,
BandKernel}`, `SORRY_CENSUS_2026-08-31.md`; prose: `proof_digest.md` (stale: covers proof.md to l.12,211 of 31,139),
`digamma_enclosure_design.md`, receipts 158–162 JSON, the proof.md payment entries. Tags: [T] theorem, [C] computation,
[I] identification, [S] sorry, [A] axiom, [H] named Prop.

## 1. The Weil form and what is proved
Notation (proof.md l.9–24): window at level x = even `g ∈ C_c^∞`, `g = 0` for `|w| > L/2`, `L = log x`; `M₀(g) = ∫ g e^{−w/2}`,
`ĝ(τ) = ∫ g cos(τw)`, `A_g(t) = ∫ g(w)g(w+t)`, `k(τ) = Re ψ(¼ + iτ/2) − log π`,
`W_x(g) = 2M₀² + (1/π)∫₀^∞ ĝ² k − 2Σ_{n≤x} Λ(n)n^{−1/2}A_g(log n)`. Lean: `WeilForm.weilForm`, `archKernel`, `IsWindow`;
`Collapse.dirichletKernel D_x`, `collapsedMultiplier m_x = k − 2D_x`. Band split at `τ₀ = 6.2898…`.
Proved [T]: `Payment.farBand_nonneg` (hyps `archKernel τ₀ = 0`, `StrictMonoOn archKernel (Ici 0)`; concludes
`0 ≤ ∫_{Ioi τ₀} ĝ²k`); `weilForm_nonneg_of_band_payment` (hyp `hpay : 2·primeComb ≤ 2M₀² + (1/π)∫_{Ioc 0 τ₀} ĝ²k`);
`oneLinePayment_of_confined_mirror`; `poleMoment_mirrorMode`, `sq_integral_le_poleMoment_mirrorMode`, `poleMoment_mirror_lower`
(mirror mode `cosh(w/2)·taper`, δ = min(L/4, 3/20) in code, ¼ in the pencil); `Collapse.autocorr_eq_spectral`,
`weilForm_eq_diagonal_plus_pole`, `weilForm_eq_pole_add_surplus_sub_deficit`, `stability_of_deficit_paid` (all pure trio).
**ArchKernel.lean sorry-free since 2026-07-05**: all eight lemmas [T], incl. `archKernel_strictMonoOn`, `archKernel_root_unique`,
`archKernel_neg_at_zero` (Bohr–Mollerup), `archKernel_tendsto_atTop`; keystone `digamma_eq_neg_gamma_add_tail_series` via
Mathlib `GammaSeq` + `logDeriv_tprod_eq_tsum`. Absent: quantitative digamma (Stirling/Binet with explicit error;
`BandKernel`: "Stirling's asymptotic for ψ with an explicit error term"). Point values: `archKernel_zero_closed`
(`k(0) = −γ − π/2 − 3 log 2 − log π`), `archKernel_45_gt`. `BalanceLimit.balance_constant` (algebra), `balance_residue_pos`
(`0 < 2 + γ − log 4π`), `eventually_nonneg_of_tendsto_balance_residue` (needs a `Tendsto` nothing supplies). `PerPlace.comb_weight_ge`,
`_eq_iff`. `MirrorSplit`, `Oscillator` (`A†A = −∂² + ¼`, `casimir_nonneg`), `LevyEnergy.weilForm_eq_ground_state`,
`ArchWeld.archKernel_eq_two_re_logDeriv_Gammaℝ`. Certified band: ∀-window `W ≥ 0` on (1, 4.99] ([C] inputs, arb).

## 2. The open payment
Statements [S]: `Collapse.mirror_margin_eventually_nonneg` (= `TheProof.payment_mirror_full`: `∃ L₀, ∀ L ≥ L₀,
0 ≤ weilForm (e^L) (mirrorMode …)`); its "proved twin" `Retirement.payment_mirror_full_assembled` carries three sorry leaves
(`smooth_growth_domination`, `envelope_anchor`, `envelope_tooth_step`); `TheProof.payment_mirror` (near-band form) **marked
SUPERSEDED / refuted as stated** (receipt 169: margin negative at every L outside (0.8, 1.0)); `PaymentRegimes.mirrorMargin_*`
[S] (near-band-only; "runs the WRONG way"; `_small` possibly false). **`hpay` as a ∀-window statement is FALSE** (ledger
07-04: "a window concentrating at high freq τ₁ ≫ τ₀"; receipt 165 at L = 12: nearBlock −4.81 while W = +4.33). Sorry census:
"ONE SHARED CLASSICAL WALL (8) — the explicit-PNT-error program: … the needed unconditional ψ(x)−x bound is REFUTED by
Littlewood 1914 Ω±; the fix is the Fiori–Kadiri–Swidinsky explicit PNT-error program … UNFORMALIZED".
**`stability` today** (`Close.lean`, 2026-07-08): `theorem stability (hE : EichlerSelbergHypothesis)`, docstring "exactly as
strong as hE and no stronger"; root `riemann_hypothesis (hE)`; ledger: `hconf` "read literally, IS StabilityHypothesis in
both directions"; clause 1 holds only vacuously (digest L874–919).
Pencil (receipts 161, 162, 165, 169, 170, 180b, 187): W_x(d) > 0 at all ten L (min +5.4e−3 at L = 2); "the leading orders
TIE IDENTICALLY … 2·comb ≈ e^L/2 ≈ pole"; at L = 12 pole 67,738.3 vs 2·comb 67,127.7, near −610.0, far +2.67, W = +3.26;
W/e^{L/2} = 0.0047, 0.0024, 0.0081 (≈ 6× below 2λ₁ = 0.0462, "UNRESOLVED"); 162's 3-span undercuts the mirror mode by
3–7 orders (min eigenvalue 9.3e−10 at L = 12); 165 near-band margin −0.078/−0.497/+0.596; 169 near split negative almost
everywhere ("the far band is load-bearing"); 187 margin a smooth oscillation, not monotone (period ≈ 0.46 in L). The constant
`2 + γ − log 4π = Σ_ρ 1/(ρ(1−ρ))` (classical, Hadamard) is for the bare leg; 161/187 contradict "monotone to it" for the
evenized mode. Needs (thesis's words): certified digamma enclosures (priced 6–9 days), or "the FG move … not yet found";
"exhibit Ward cancellation as identity, DEFINE payment constant as boundary limit, prove remainder positive via
monotone-ratio method" (Tom's three pointers, 162 handoff); FKS explicit PNT error.

## 3. The archimedean identifications (Bridge, all [T] over the thesis defs)
`ArchimedeanJoin`: `gammaArg_polar`, `riemannSiegelTheta_hasDerivAt` (off the arg branch cut), `archWeight_eq`,
`archTerm_eq_phase`, `weil_eq_phase` [given `CosineInversion g` [H]]. `Throat`: `throat`, `throat_pair`, `dilate_pairing`,
`throat_posDef`; not done: the spectral side (`1/√cosh` = Fourier transform of `(2π)^{−3/2}|Γ(¼+it/2)|²`). `JacobiTower`:
`b_n = √(n(n−½))` [C exact to n ≤ 59], `jacobi_selfAdjoint` [T], **`jacobi_throat` [S]** (error ≤ 1e−11 at N = 3200).
`Archimedean`: `mellin_dilate`, `norm_dilate_factor_half`/`_ne_one` (unimodular iff Re s = ½), `mellin_heat`, `heat_eq_dilate`,
`level_F_eq_mellin`. `WeilParity`: `weil = poleTerm − primeTerm + archTerm`; [T] `weil_comp_neg`, `weil_odd`,
`weil_parity_split`, `weil_lee_yang_partition` (h ≡ 0); `riemannHypothesis_of_sectors` with inputs all [H]: `WeilCriterion`,
`ArchIntegrable`, `EvenSectorPositive`, `OddSectorPositive`. `StabilityTheorem.weil_criterion_windows` [A] still present as a
"tombstone"; `CriterionClosed.weil_criterion_windows_proved` claimed pure trio (not verified); `TheSwing.stability_iff_rh`
claimed both directions (not verified); OAI `RHProof.WeilReduction.{theorem_R, theorem_P, LemmaL, WeilPositivity}` all [A].

## 4. Pole-free targets and finite levels
"nonprincipal" occurs 0 times in proof.md; **no standalone L(η) Weil form is stated anywhere.** Closest: script 112's pair
forms for ζ_K = ζ·L(χ₋₃) and ζ·L(χ₋₄) (pole kept: "the mirror charge stays exactly 2"; one-ghost pole-paid architecture
"a property of the FORM"). **Brandt traces as the prime side** (H-266 / W3, proof.md 25870, 26776): level-aspect witnesses'
limits "contain no pole and no archimedean term, so it cannot be W" [I, labelled theorem-grade]; W1: "a witness whose limit is W
needs the ARCHIMEDEAN place in the family — the weight aspect". 220/221 [C]: the mass-normalised cuspidal Hecke trace at a
fixed window → the identity channel `T(g) = Σ_{m²≤e^L} Λ(m)A_g(2 log m)/m`; pole + arch appear only in the joint limit
x ≍ p. 203 + `ClassNumberComb`: the comb in Hurwitz class numbers; the single negative weight `H(0) = −1/12 = ζ(−1)`
(`H_zero_eq_zeta_neg_one` [T]) read as "the paid mode" [I]. **When the pole is absent:** 142: `W(g₋) = 0.164 > 0` with
`M₀(g₋) = 0` [C]; odd sector (210) "15× margin" [C]; **"No theorem covers M₀ = 0 windows"**; the pole-outside
`WindowCertificate` found UNFILLABLE (proof.md 12892); corpus pattern "the constant/photon mode carries the bound everywhere".

## 5. Supplies / needs, in the thesis's words
Supplies: `ArchKernel`: "The near band (0, τ₀], where k < 0, is what the pole pays; the far band (τ₀, ∞) is where the kernel is
nonnegative"; `ArchWeld`: "the window form's arch block IS the explicit formula's Gamma-term ON THE LINE"; `Oscillator`:
"Positivity of the critical-line quadratic becomes the manifest square ‖Af‖²"; `LevyEnergy`: arch = k(0)‖g‖² + a positive
Lévy energy; proof.md 8267: "OneLinePayment is the CORRECT replacement for LP's two free sign conditions".
Needs: **proof.md 9010 "our archKernel's near band is negative — the ζ-case's whole difficulty — so NO band split with
separately-nonneg pieces can close ∀g"**; 167 "The metric design must couple near ↔ pole ↔ far"; digamma enclosures;
Stirling with explicit error; FKS explicit PNT error; W1 the weight aspect; Bridge: `CosineInversion`, `ArchIntegrable`, the
Throat spectral side, `jacobi_throat`. Stale: `Payment`/`Close` docstrings' "R_D ≈ +0.199" (a σ-knife Rayleigh quotient, not
the mirror margin); taper 3/20 vs ¼; "monotone to 2+γ−ln4π" contradicted by 161, 187.
