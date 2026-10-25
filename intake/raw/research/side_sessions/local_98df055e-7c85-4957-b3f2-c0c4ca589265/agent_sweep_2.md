# Sweep 2 of lean/OAI/Bridge (slice_02, 30 files) — read-only

Scope: the 30 files in `scratchpad/slice_02`, every one read in full (module docstring, every def/structure/theorem
statement, proofs skimmed). Cross-checked against `lean/scripts/wiring_report.txt` (all 596 lines).
Nothing was edited or built. Only two `sorry`s exist in my 30 files: `LowPhotonTime.photon_time_split` and
`LowPhotonFinal.high_band` (grep + wiring report agree).

Evidence tags used below: **[Lean]** = stated/proved in a file, **[derived]** = follows from Lean statements in a few
lines but is NOT a Lean theorem today, **[numeric]** = my exact-rational (python `Fraction`) evaluation of Lean definitions,
not Lean-checked.

Tool note: `lean_declaration_file` returned an unrelated stdlib file for every project symbol (index was "warming"); `lean_hover_info`
returns only the signature + docstring of a def, not its body. Statements below are quoted from the source text via Read, and
`lean_references` was used for who-uses-what.

---------------------------------------------------------------------------------------------------------------------------

## Part 1 — one line per file

| file | main proved results | own open inputs |
|---|---|---|
| LowGramTwoTime | OpenAI's Gram identity with the starred column at `v'`: `gaussEnergy_twoTime` (+`_self`, `_poisson`), `lowGramZeroMode_twoTime`, `original_nonzero_common_sum_twoTime`, **`original_energy_common_blocks_twoTime`** | none |
| LowGramTwoTimeLattice | `shellProfile_twoTime` (=OpenAI's at `v'=v`), Möbius step `original_window_mobius_lattice_twoTime`, **`originalCommonBlock_twoTime_eq_lattice`**, `_eq_rectangle` | none |
| LowGramTwoTimeProfile | two-time joint Schwartz profile `jointProfile_twoTime`, phase split `norm_power_pair_twoTime`, `amplitudeControl_twist`, **`jointProfile_twoTime_uniform_degree`** (`(1+|v|+|v'|)^{2n}`), `…_physicalPoint` | none |
| LowGramTwoTimeBound | exceptional/non-exceptional bounds at two times (`canonical_*_twoTime`), **`original_source_truncation_bound_twoTime`** | none |
| LowGramTwoTimeInfinite | `originalCommonBlock_twoTime_summable`, `sourceTruncation_twoTime_tendsto`, **`original_energy_nonzero_bound_twoTime`** — closes (A1): OpenAI's Gram estimate for the two-time pairing (non-exceptional without `P^{1/6}`, exceptional `K₂(Q/Y)M^ε P^{1/6}` unchanged) | none |
| LowPhotonCauchy | `ampVec`/`rowVec`, `inner_ampVec_rowVec`, **`lowSeparatedIntegrand_photon_cauchy`** (OpenAI's low Cauchy–Schwarz with the exact photon split) | none |
| LowPhotonBound | **`lowSeparatedIntegrand_le_of_photon_split`** (bound `‖Ŵ₀‖ Σ_σ √(D R)(√(Xρ)+1)` from four per-class hypotheses hcusp/hph/hrow/hrowph). Docstring records the 2026-10-23 correction: at fixed time the exceptional block is indefinite, photon split belongs after the time integral | none (four inputs are hypotheses of the theorem) |
| LowPhotonTwoTime | `timeVec_norm_sq_twoTime` (`‖Ã_σ‖² = ∬ Σ_m f_m(v) conj f_m(v')`), `timeIntegrand_pair` (time difference enters only via `λ^{-i(v-v')}`), `rowSet_norm_pos` | none |
| LowPhotonTimeKernel | `window_mellin_inversion` (`∫ λ^{-(σ+iv)} M dv = 2πW₀(λ)`), **`timeIntegrated_kernel`**, **`timeIntegrated_shellProfile`** (`∬ M conj M shellProfile_twoTime = 4π²(W₁(x)conj W₁(y)/xy)·F[U W₀(·/x)conj W₀(·/y)](T/xy)`) | none; spectral bound on this kernel not here |
| LowPhotonExceptionalRank | `LowRank` calculus, `localCorrelation_rankTwo`, `localExtension_rankTwo`, `sexticReciprocityPhase_lowRank` (≤16), **`canonicalJoint_lowRank`** (rank ≤ 16·2^{ω(C)}) | none (archimedean side of (A2) not here) |
| LowPhotonRowSpan | `isLowRow_span`, `share_on_lowRowSpan`, `photonSpan_inf_eq_bot`, `photon_card_add_finrank_le`, **`photon_split_forces`** (`r + dim L_σ ≤ |rowSet|`), **`photon_split_trivial`** (if one low-row span is everything then `r=0` and the photon removes nothing) | none |
| LowPhotonTime | `timeAmp`/`timeVec`, `integral_eq_sum_timeInner`, `timeVec_energy`, `IsLowRow`, `split_arith`, `lowSeparatedIntegral_photon` (OpenAI's low integral without `P^{1/6}`) | **`photon_time_split` (sorry)** |
| LowPhotonChain | `photonGramFactor`, `photon_gram_scale_bound`, `photon_source_gram_scale`, `photonGramFactor_source_bound`, `compensation_tuple_photon`, whole low chain regenerated with the photon factor, **`probe_low_photon`**: `F.probe η = O(Z^{8500/48000+loss})` | inherits `photon_time_split` |
| LowPhotonFinal | `uniformCommonProbeMotive_photon : UniformCommonProbeMotive (41500/48000) (-11/16)`, `beta_le_photon`, `riemannZeta_ne_zero_photon` | **`high_band` (sorry)**, `photon_time_split` (via chain) |
| MotiveLocal | `gauss_cube` (`g³ = #F·J(χ,χ)`), `jacobi_norm_sq`, `omega_frobenius`, `gauss_cube_mulShift` (motive forgets the frequency), `ihara_discriminant_nonpos`, `motive_roots_on_circle`, `openai_gaussScalar_cube` | none (fit test; no `#print axioms`) |
| MotiveEuler | `unramifiedClosed_motive` (local factor `=(1−Q⁻²)/(1−R)·(1−Q⁻¹(R−D)/(1−D))`), `actualAPhase_unit`, `residual_bound`/`residual_summable` (defect `4Q^{-γ₁(θ)}`, summable for θ>½), `walls`, defs `PrimitiveContractMotive`/`UniformCommonProbeMotive`, `contractAt_imp_motive`, `uniformAt_imp_motive`, **`beta_le_of_probe_motive`**, `zeta_ne_zero_of_probe_motive`, `rh_of_probe_motive_half` | hypothesis `UniformCommonProbeMotive θ c` |
| MotiveSpine | `motiveProduct_analytic` (M_S analytic on Re s>2/3), `MotiveClauseAt` (+`.mono`), `motiveClauseAt_of_two_thirds_le`, `PhotonSplitMotiveAt`, `uniformCommonProbeMotive_of_splitAt`, `beta_le_of_photonSplitMotiveAt`, `PhotonSplitThreeAt`, `photonSplitMotiveAt_of_three`, `beta_le_of_threeAt` (2/3≤θ≤41999/48000), `motiveProduct_eq_series` | **`PhotonSplitMotiveAt`, `PhotonSplitThreeAt`** |
| MotiveHecke | `eisEquiv : O ≃+* Eisenstein`, `series_psiO_eq`, `aph_eq_psiO`, `motiveProduct_eq_series_mul`, `primL`, `motiveL`, **`motiveContinuation`** (Hecke continuation, proved from OpenAI's angular Hecke theorem), `motiveL_ne_zero_iff`, **`motiveClauseAt_iff` (`MotiveClauseAt θ S ↔ NoCommonZeroAt θ`, ½≤θ)**, `photonSplitMotiveAt_of_zero`, `beta_le_of_photonSplitZeroAt`, `rh_of_photonSplitZero_half`, `noCommonZeroAt_of_two_thirds_le` | **`PhotonSplitZeroAt θ c := NoCommonZeroAt θ ∧ PhotonSplitThreeAt θ c`** (and so `NoCommonZeroAt (1/2)`) |
| MotiveGrowth | `primL_eq_published`, **`primL_strip_growth`** (`‖primL η (σ+iu)‖ ≤ C(1+|u|)^n` on `½−m≤σ≤2`) | none |
| PaymentPhoton (reference-only) | `photon_single`, `norm_photon_single`, `paid_nonneg`, `rh_of_photon_payment` (through thesis axiom `weil_criterion_windows`) | hypothesis `hW` (Weil form on windows = `Q_x(Φ_x g)+c_x‖P_{d_x}(Φ_x g)‖²`) |
| PhotonLevel | `PhotonTarget`, `PhotonLevel`, Aux fold lemmas, `M_eq`, **`R_sub_L_eq`** (exact `R−L_b` identity) | none |
| PhotonLevelBound | `norm_farTail_le`, `norm_Δ_le`, `norm_R_sub_L_le`, `photon_zero_pinned` | none |
| PhotonFrontAny | any-scale versions `norm_farTail_le_any`, `norm_R_sub_L_le_any`, `photon_zero_pinned_any`, **`photon_zero_pinned_eta0`** | none |
| PhotonLevelCM | `photonLevel j` (q=3j, N=j, C=576), `photonLevels`, `levelCoeff_window`, `levelCoeff_diff_bound`, `levelCoeff_fricke`, `photonLevels_N`, `photonLevels_q`, `photonLevels_coeff_bound` (A=600, α=3/2) | none |
| PhotonContinuation | `Δ_differentiable`, `farTail_differentiable`, `R_eq_L_add_D`, `D_differentiableOn`, `norm_D_le`, `errD_tendsto`, `D_tendsto` (0<Re s<4), **`levelContinuation_photonLevels`**, `riemannHypothesis_of_photonLevels_strip_only` | hypothesis `hstrip` (ω≤17999/48000 boxes) |
| PhotonLevelsRH | `alpha_lt`; `riemannHypothesis_of_photonLevels_strip` (hcont + hstrip), `riemannHypothesis_of_photonLevels_tail` (`TailEventually photonLevels`) | hypotheses `hstrip` / `TailEventually photonLevels` |
| PhotonLevelSignal | Mellin/Dirichlet dictionary (`mellin_theta_eq_LSeries`, `F_eq_LSeries`, `LFunction_eta0_eq_LSeries`), `norm_R_sub_L_le`, `err_tendsto`, `eventually_line_bound`, `line_tendsto`, **`signalTowerOfPhotonLevels`**, `riemannHypothesis_of_photonLevels` | hypotheses: `α<2`, `‖S_k n‖≤A n^α`, `N_k→∞`, `q_k→∞`, `hwin` (window bound) |
| PhotonCollective | `psiR_mellin`, `conn`, `double_mellin`, **`collective_moment`** (`∫C_j(1+2ix)j^{y−1}dj = |Λ_b(½+y+ix)|²`), `completed_eq_zero_iff_moment`, `level_M_eq`, **`riemannHypothesis_of_collective`** | hypothesis `∀ x y, 0<y<½ → mellin (fun j => conn j (1+2xI)) y ≠ 0` |
| PhotonGainTest | `gain_is_pole`, `nthPower_count_le`, `untwisted_sieve`, `GainDesign` LP floors `sextic_floor` (13/15), `sextic_sieve_floor` (374/457), `quadratic_floor` (3/5), `photon_free` (σ₀=0) | none |
| PhotonGeometry | `sourceExponentAt` (+`_openai`), `openai_geometry_fails` (balanced bin at θ=83/96 exceeds θ+c by 804379/77880000), `photon_low_side`, `photon_design`, `photon_balanced`, `photon_high_bin`, `photon_floor_bin`, `photon_intermediate_bin`, `photon_low_tuple`, `photon_low_lengths` | none. Consumed by `PhotonHigh/Detector/CentralExponent.lean:42` |

---------------------------------------------------------------------------------------------------------------------------

## Part 2 — the 16 provider-less inputs

Statements are quoted from source (hover gives only `(…) : Prop` + docstring for these defs).

### 1. `ContractSpine.PhotonSplitAt`
```
def PhotonSplitAt (θ c : ℝ) : Prop :=
  θ < beta → ∃ ω σ : ℝ, 0 < ω ∧ ω < beta - θ ∧ 0 < σ ∧
    ∃ Δ : ℝ, ∃ D : HighData Δ, ∃ F : SourceData D, ∃ H : Character → ℂ → ℂ,
      (∀ η, AnalyticOnNhd ℂ (H η) {s | θ < s.re}) ∧ (∀ η, ∀ s, θ < s.re → ‖H η s - 1‖ ≤ 1/2) ∧
      (∀ η, F.probe η =O[atTop] x^(θ+c+ω)) ∧
      (∀ η, (Z ↦ sourcePhotonPrincipal F η Z / sourceNorm F Z - signal (η.excludePrimes F.S _) (H η) c Z) =O x^(beta+c-σ)) ∧
      (∀ η, (Z ↦ sourceFree F η Z / sourceNorm F Z) =O x^(beta+c-σ))
```
* Nothing in my files proves it.
* **Close cousin [Lean]:** `MotiveSpine.PhotonSplitThreeAt θ c` = the same statement with the three Euler conjuncts (`∃ H`, analytic, `‖H−1‖≤½`) deleted and `H η` replaced by `sourceCorrection η F.S` in the principal conjunct. It is not implied by `PhotonSplitAt` as stated (an `H` that differs from `sourceCorrection` on `Re s = 2` gives a different `signal`), so: "same data minus Euler", not "weaker/stronger".
* `MotiveSpine.PhotonSplitMotiveAt θ c` swaps the Euler conjunct for `MotiveClauseAt θ F.S` (M_S continues to Re s>θ, nonzero at zeros of L(η,·) in θ<Re s≤2/3). No direct `PhotonSplitAt → PhotonSplitMotiveAt`; the two-step contract route exists: `ContractSpine.uniformCommonProbeAt_of_photonSplit` then `MotiveEuler.uniformAt_imp_motive` (θ≤41999/48000) gives `PhotonSplitAt θ c → UniformCommonProbeMotive θ c`.
* For θ<2/3 the Euler conjunct with `H = sourceCorrection` is false (`EulerHalf.strict_clause_fails`); `MotiveHecke.motiveClauseAt_iff` shows the replacement is exactly `NoCommonZeroAt θ`.

### 2. `EulerHalf.PhotonSplitMotiveHalf`
```
def PhotonSplitMotiveHalf (c : ℝ) : Prop :=
  1/2 < beta → ∃ ω σ, 0<ω ∧ ω<beta-1/2 ∧ 0<σ ∧ ∃ Δ D F, MotiveClauseHalf F.S ∧
    (∀ η, F.probe η =O x^(1/2+c+ω)) ∧
    (∀ η, (sourcePhotonPrincipal F η Z / sourceNorm F Z - signal (η.excludePrimes F.S _) (sourceCorrection η F.S) c Z) =O x^(beta+c-σ)) ∧
    (∀ η, sourceFree F η Z / sourceNorm F Z =O x^(beta+c-σ))
```
* **Special case [Lean]:** `MotiveSpine.photonSplitMotiveAt_half_iff : PhotonSplitMotiveAt (1/2) c ↔ PhotonSplitMotiveHalf c := Iff.rfl`. So it is the θ=½ instance of `PhotonSplitMotiveAt`.
* **Reduction [Lean]:** `MotiveHecke.photonSplitMotiveAt_of_zero : PhotonSplitZeroAt θ c → PhotonSplitMotiveAt θ c` (½≤θ). Hence `PhotonSplitZeroAt (1/2) c → PhotonSplitMotiveHalf c`, i.e. `NoCommonZeroAt (1/2) ∧ PhotonSplitThreeAt (1/2) c ⟹ PhotonSplitMotiveHalf c`.
* [derived] converse when `½<β`: `motiveClauseAt_iff` turns `MotiveClauseHalf F.S` into `NoCommonZeroAt (1/2)` and the other three conjuncts are `PhotonSplitThreeAt (1/2) c`. (When `β ≤ ½` `PhotonSplitMotiveHalf` is vacuous, `PhotonSplitZeroAt` is not.)
* The chain `HalfChainMotive` bypasses this structure: it fills the end contract `UniformCommonProbeMotive (1/2) (-11/16)` directly (`EulerHalf.uniformCommonProbeMotive_of_split` is the other route to that contract).

### 3. `HalfRange.PhotonSplitZeroRange`
`∀ θ, 1/2 < θ → θ ≤ 41999/48000 → ∃ c, PhotonSplitZeroAt θ c`.
* Nothing proves it. By definition it is `(∀θ∈(½,41999/48000], NoCommonZeroAt θ) ∧ (∀θ∈(½,41999/48000] ∃c, PhotonSplitThreeAt θ c)`.
* **[Lean]** first conjunct is proved for θ ≥ 2/3 (`MotiveHecke.noCommonZeroAt_of_two_thirds_le`, vacuous). So on [2/3, 41999/48000] the range reduces to `∃c PhotonSplitThreeAt θ c`, and there `MotiveSpine.beta_le_of_threeAt` already gives `β ≤ θ` with no Euler input.
* [derived] `∀ θ>½, NoCommonZeroAt θ ↔ NoCommonZeroAt (1/2)` (unfold: pick θ between ½ and Re s). So the range implies `NoCommonZeroAt (1/2)`.
* Only point of the range realized in my files: θ=41500/48000 in `LowPhotonFinal` (modulo `high_band`, `photon_time_split`), but not in `PhotonSplitThreeAt` form (see 7).

### 4. `HilbertPolya.LemmaA T η c`
`∃ (u v : ℕ→E) (B:ℝ), (∀k, ‖u k‖≤B ∧ ‖v k‖≤B) ∧ ∀ᶠ x in atTop, Tendsto (k ↦ x^(1/2+c)·⟪u k, e^{i log x A_k} v k⟫) atTop (𝓝 (signal η (fun _=>1) c x))`.
* Nothing. Only same-target route in my files: `PhotonLevelSignal.riemannHypothesis_of_photonLevels` reaches the same η₀ statement `signal η₀ … =O x^{1/2+c+ω}` through `signalTowerOfPhotonLevels` + `hwin` (no Brandt tower).

### 5. `LeeYangPrimes.TailSubordinate levels`
`∀ ω, 0<ω → ω≤1 → ∃ M≥0, ∀ k, ∃ Gt, DifferentiableOn ℂ Gt (box (1/2+ω) 0 √(5 log N_k)) ∧ (∀ y, Gt(3+yI) = (levels k).R(3+yI)⁻¹) ∧ ∀ w∈box…, ‖Gt w‖ ≤ M e^{(Im w)²/2}`.
* Nothing proves it. At `levels := photonLevels` (`PhotonLevelCM`): **[derived]** it implies `hstrip` of `PhotonContinuation.riemannHypothesis_of_photonLevels_strip_only` (same body; for fixed Y, `√(5 log (k+1)) ≥ Y` eventually, restrict `Gt` to the smaller box, `TailEventually.box_mono`).
* What my files do supply: `levelContinuation_photonLevels` (so `R_k = L(η₀) + D_k`, `D_k→0` locally uniformly on 0<Re s<4) and `photon_zero_pinned_eta0`. The docstring claim "TailSubordinate holds exactly when L(η₀) has no zeros on the boxes (with growth)" is therefore backed by Lean for the zero-free half (`PhotonLightUp.strip_zeroFree_iff`, outside slice) but not for the growth half.

### 6. `MotiveHecke.PhotonSplitZeroAt`
`def PhotonSplitZeroAt (θ c : ℝ) : Prop := NoCommonZeroAt θ ∧ PhotonSplitThreeAt θ c`.
* Defined in my files; nothing proves it. For θ≥2/3 the first conjunct is proved (`noCommonZeroAt_of_two_thirds_le`), so `PhotonSplitZeroAt θ c ⟺ PhotonSplitThreeAt θ c` there. At θ=½ it is `NoCommonZeroAt (1/2)` (open, Part 3) ∧ `PhotonSplitThreeAt (1/2) c`.

### 7. `MotiveSpine.PhotonSplitThreeAt`
`θ < beta → ∃ ω σ, 0<ω ∧ ω<beta-θ ∧ 0<σ ∧ ∃ Δ D F, (∀η, F.probe η =O x^(θ+c+ω)) ∧ (principal vs signal(χ, sourceCorrection η F.S) =O x^(beta+c-σ)) ∧ (free rows =O x^(beta+c-σ))`.
* Nothing proves it. Facts: (a) the principal and free conjuncts do not mention θ except through the guard `θ<β` and `ω<β-θ`; (b) `sourcePhotonPrincipal`/`sourceFree` hard-code OpenAI's geometry `X=Z^{17/48}`, `Y=Z^{5747/12000}` (`ContractSpine` lines 43–55), so this def and everything built on it (1,2,3,6) is a statement about OpenAI's geometry; (c) by `PhotonGeometry.openai_geometry_fails` OpenAI's *high* method cannot reach below 41500/48000 at that geometry.
* **Instance at θ=41500/48000, c=−11/16 [Lean, modulo sorries]:** low conjunct = `LowPhotonChain.probe_low_photon` (exponent 8500/48000 = θ+c ✓; needs `photon_time_split`); principal+free ⟹ `LowPhotonFinal.high_band` (their *sum*, via `ContractSpine.probe_eventually_eq`) but not conversely. So `PhotonSplitThreeAt (41500/48000) (-11/16)` ⟹ high_band's conclusion; high_band + `probe_low_photon` ⟹ `UniformCommonProbeMotive` (that is `uniformCommonProbeMotive_photon`) but loses the principal/free split.

### 8. `PhotonRenorm.RenormalizedTower.LocallyZeroFree`
`∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, T.Rreg k z ≠ 0`, `U = {Re s > ½}`, tower converging to `regularizedL η₀ s · E s`.
* Nothing proves it. Ingredients in my files for a tower from `photonLevels`: `R_eq_L_add_D`, `D_differentiableOn` (analytic on Re s>0), `D_tendsto`. Gap: `D_tendsto` is only on `0<Re s<4`, `U` is all of Re s>½ (that is why `PhotonLightUp` states its hypothesis on the strip ½<Re<1 instead). Strip version is already `PhotonLightUp.photonLevels_strip_zeroFree_iff` (outside slice).

### 9. `ProbeOnly.ProbeBoundsAt θ c S hS`
`θ < beta → ∃ ω σ, 0<ω ∧ ω<beta-θ ∧ 0<σ ∧ ∀ η primitive, ∃ J, J =O x^(θ+c+ω) ∧ (x ↦ J x - signal (η.excludePrimes S hS.prime) (sourceCorrection η S) c x) =O x^(beta+c-σ)`.
* Nothing proves it. **[derived]** `PhotonSplitThreeAt θ c ⟹ ∃ S hS, ProbeBoundsAt θ c S hS` (take `S := F.S`, `hS := F.exclusions`, `J := F.probe η`, second bound = principal+free via `probe_eventually_eq`; exactly the manipulation inside `MotiveSpine.uniformCommonProbeMotive_of_splitAt`). Caveat: `ProbeOnly.zeta_ne_zero_of_probe_bounds` also needs `[STRUCT TailTheta θ S]`, which `MotiveSpine` says needs an enlarged `S`; `F.S` need not carry it.
* At θ=41500/48000, c=−11/16: `high_band` is literally the second conjunct with `J := F.probe η`; `probe_low_photon` is the first.

### 10. `TailEventually.TailGolden levels`
`∀ ω, 0<ω → ω≤1 → ∃ M≥0, ∀ n:ℕ, ∀ᶠ k, ∃ Gt, DifferentiableOn Gt (box (1/2+ω) 0 (goldenRatio^n)) ∧ Gt(3+yI) = (levels k).R(3+yI)⁻¹ ∧ ‖Gt w‖ ≤ M e^{(Im w)²/2}`.
* Nothing proves it. At `levels := photonLevels`: **[Lean+trivial]** `TailGolden ⟺ TailEventually ⟺ hstrip`. Pieces: `TailEventually.tailEventually_of_golden` (golden → TailEventually), `TailOpenAI.tailEventually_of_strip` + `PhotonContinuation.levelContinuation_photonLevels` (hstrip → TailEventually), TailEventually → TailGolden is the special case `Y = φⁿ`, TailEventually → hstrip is restriction `ω ≤ 17999/48000 ≤ 1` (same body). So the *single remaining hypothesis* of `PhotonContinuation.riemannHypothesis_of_photonLevels_strip_only` is TailGolden for the constructed levels.
* `PhotonLevelsRH` instantiates the TailEventually and strip routes only, not TailGolden.

### 11. `WeilParity.WeilCriterion` (`WeilPositive → RiemannHypothesis`, `WeilPositive := ∀ g, IsTest g → 0 ≤ weil (conv g g)`)
* Nothing proves it. Nearest: `PaymentPhoton.rh_of_photon_payment`, which goes through the thesis **axiom** `weil_criterion_windows : StabilityHypothesis → ∀ s, IsNontrivialZero s → s.re = 1/2` (Thesis/ClassicalRH/Confluence/StabilityTheorem.lean:121). Different antecedent: windows (even, smooth, supp ⊂ [−log x/2, log x/2]) and the thesis `weilForm x g`, versus all `C_c^∞` and `weil (conv g g)`.

### 12. `WeilParity.ArchIntegrable (conv g g)` for test `g` (`Integrable fun r => cosTransform f r * archWeight r`)
* Nothing proves it. Partial ingredient in my files: `LowPhotonTimeKernel.window_mellin_vertical_integrable` (uses OpenAI's `compact_source_mellin_strip_decay`): for `W₀(x) := f(log x)` (smooth, compact support in (0,∞) when `f ∈ C_c^∞`), `mellin W₀ (iv) = ∫ f(u)e^{ivu}du`, so `cosTransform f` is `O((1+|r|)^{-2})`. The other factor, `|Re ψ(¼+ir/2)| = O(log(2+|r|))`, is not in my files. [derived]

### 13. `WeilParity.EvenSectorPositive` (`∀ g test, g even → 0 ≤ weil (conv g g)`)
* Nothing proves it. **[derived]** it is the thesis `StabilityHypothesis` in WeilParity's coordinates: for even windows `weilForm x g = weil (conv g g)` (pole term `2M₀²`; prime term `2ΣΛ(n)n^{-1/2}A_g(log n)`, truncation at `n≤x` is automatic since `supp(g⋆g̃) ⊂ [−log x, log x]`; arch term by Plancherel `(1/π)∫₀^∞ĝ² = ‖g‖²`; `Complex.digamma = logDeriv Gamma = digammaC`); every even `C_c^∞` function is a window at some `x>1`. The identification is not formalized. `PaymentPhoton.paid_nonneg` would produce exactly this positivity if its `hW` were available.

### 14. `WeilParity.OddSectorPositive`
* Nothing in my files. (Pole term has the opposite sign on odd `g`, `−2M₀²`; no file here touches it.)

### 15. `RHProof.LPBridge.CKMRVd32`, 16. `RHProof.Transport.throat_identification`
* Both are `axiom X : Prop` (opaque proposition constants, no definition). Nothing in Lean can prove or refute them, so "0 providers" is structural. No file in my slice touches `OAI.Thesis.RHProof` (`PaymentPhoton` imports the separate `ClassicalRH.Confluence` thesis module).

---------------------------------------------------------------------------------------------------------------------------

## Part 3 — the 19 leaves and `NoCommonZeroAt (1/2)`

Result: nothing in my files proves any of the 19 leaves. More strongly, 12 of them (the 9 margin leaves, `source_gram_power_descA/descB`, `source_compensated_gram_sqrt_half`) are pointwise **false as stated** (exact arithmetic from the Lean definitions, [numeric]); six are refuted in Lean already by `HalfEulerWalls.*_false`; `noCommonZero_descB` is not false but is a consequence of the chain's own hypothesis. (12 + 6 + 1 = 19.)

Leaf statements (`Bridge/DescentA|DescentB|HalfChain/Detector/*.lean`) are OpenAI's lemmas with `θ+c = 8999/48000` replaced by `1501/24000` (A), `−2999/48000` (B), `−3/16` (½) and the left-hand side's constants unchanged.

### 3a. `balanced_source_margin_{descA,descB,half}`, `high_source_margin_*`, `floor_source_margin_*` (9 leaves)
Shape (balanced): `sourceExponent ((1+δ)/2) d R (δ*x) - (T+Δ) ≤ -1/40000 - (51/64)Δ + (13/16)loss + 2ζ` with hypotheses `0≤δ≤5/6, 0≤x≤1/2, R ≤ balancedRowCount δ (1/2-x) + Δ/4 + loss, 0≤ζ, d ≤ 13/16+ζ, 0 ≤ R+δ/2-17/50 ≤ 2`; `T = 1501/24000, -2999/48000, -3/16`.
* **Relation in my files [Lean]:** `PhotonGeometry.sourceExponentAt_openai` identifies `sourceExponentAt (17/48) (5747/12000) (1/6) a d R q` with `ProbeCentralExponent.sourceExponent a d R q`, and `PhotonGeometry.openai_geometry_fails` computes `sourceExponent` at (δ,y)=(2/5,0), `d=13/16`, `R=balancedRowCount (2/5) 0`: it is `17/96 + 804379/77880000 = 14595629/77880000`. Nothing proves a leaf; this is the evaluation that refutes the balanced leaves.
* **[numeric] counterexample (Δ=loss=ζ=0, d=13/16).** Balanced at δ=2/5, x=1/2, `R = balancedRowCount (2/5) 0 = 2129/3245` (side conditions: `R+δ/2−17/50 = 0.5161 ∈ [0,2]`): `sourceExponent − T` = **810407/6490000 = 0.12487 (A)**, 0.24989 (B), 0.37491 (½); required `≤ −1/40000`. High at δ=0, R=1, q=0 (`sourceExponent = 4003/24000`): `sourceExponent − T` = 0.10425 (A), 0.22927 (B), 0.35429 (½); required `≤ −331/16000 = −0.0206875`. Floor at a=51/100, R=1, q=1/100 (`sourceExponent = 218153/1200000`): 0.11925 (A), 0.24427 (B), 0.36929 (½); required `≤ −1137/200000`. Sanity check: with `T = 8999/48000` (OpenAI) high and floor hold with equality, and balanced gives `sourceExponent − T = −6.7e-5 ≤ −2.5e-5`, matching OpenAI's proved lemmas.
* What to do with it: the same short file shape as `HalfEulerWalls` would refute these nine. The fix is not a proof but a different geometry per θ: that is what `PhotonGeometry` did at θ=83/96 (`photon_balanced`, `photon_high_bin`, `photon_floor_bin`, `photon_intermediate_bin`; consumed by `PhotonHigh/Detector/CentralExponent.lean`).

### 3b. `source_gram_power_{descA,descB}` (2 leaves; `source_gram_power_half` is also a sorry in `HalfChain/Detector/LowGramScale.lean` but is not in the trace, the ½ chain uses `source_compensated_gram_sqrt_half` instead)
`Z^(17/48) * (Z^(499/4000))^(1/6) * (Z^(5747/12000))^δ = Z^(E + (5747/12000)δ)` with `E = 1501/12000 (A), −2999/24000 (B)` (`−3/8` for the unused ½ copy).
* False for every `Z>0, Z≠1` and every δ: the left exponent is `17/48 + 499/24000 + (5747/12000)δ = 8999/24000 + …` [numeric]; OpenAI's original has exactly `8999/24000`.
* My files: `LowPhotonChain.photon_source_gram_scale` / `photonGramFactor_source_bound` are the photon analogue (Gram factor without `P^{1/6}`, exponent `8500/24000 + (5747/12000)δ`). That is the best this geometry gives; it is not any leaf.

### 3c. `source_compensated_gram_sqrt_half`
`sqrt((q X/L)(1+…^(1/6)+…)(Y/L)^δ) ≤ sqrt(3q/L)·Z^(-3/16+(5747/24000)δ)` (X=Z^{17/48}, Y=Z^{5747/12000}).
* False for large Z: at q=1, L=1, δ=0 the left side is `≥ sqrt X = Z^{17/96}`, the right side is `√3 Z^{−3/16}` (e.g. Z=16: 1.63 vs 1.03) [numeric]. Even with the photon the exponent is `8500/48000`, never negative. Photon analogue in my files: `photonGramFactor_source_bound`.

### 3d. Six ½ Euler leaves (`unramifiedClosed_open_region_bound_half`, `unramifiedClosed_second_region_bound_half`, `open_region_denominators_half`, `marked_bound_half`, `principal_marked_error_bounds_half`, `region_marked_error_bounds_half`)
* Nothing in my files proves one. **Explanation [Lean]:** `MotiveEuler.unramifiedClosed_motive` factors OpenAI's local factor as `(1−Q⁻²)/(1−R) · (1 − Q⁻¹(R−D)/(1−D))` with `R = A Q^{3−6x}`; `MotiveEuler.walls` shows `1<6θ−3 ↔ 2/3<θ`; at `x=½`, `R=A` (unit modulus). `HalfEulerWalls.unramifiedClosed_at_minus_one` is the `A=−1, η=0, x=½` evaluation of that identity. `MotiveEuler.residual_bound`/`residual_summable` show the remaining factor converges absolutely down to ½, and `MotiveGrowth.primL_strip_growth` gives the polynomial height bound that replaces `‖H−1‖≤½` for the motive factor (its docstring says this is what step B needs). None of these is wired into the ½ chain's Euler-region leaves.
* Docstring mismatch worth knowing: `HalfChainMotive` says `riemannHypothesis_half_motive` is "without the Euler-region leaves"; the wiring report still lists all six among its 19 leaves.

### 3e. `DescentBMotive.noCommonZero_descB : NoCommonZeroAt (30001/48000)` (sorry)
* Not provable from my files directly (`noCommonZeroAt_of_two_thirds_le` needs θ≥2/3; 30001/48000 < 2/3).
* **Reduction [Lean/derived]:** it follows from the chain's own hypothesis `NoCommonZeroAt (1/2)` by monotonicity in θ: either unfold `NoCommonZeroAt` (`θ<Re s` only gets stronger), or `MotiveSpine.MotiveClauseAt.mono` between `MotiveHecke.motiveClauseAt_iff` at θ=½ and at θ=30001/48000. Reference check (`lean_references`): `beta_le_descB` is used once outside its file, at `HalfChain/Detector/FinalAssemblyHigh.lean:275` (`hΔ1 : β−1/2 ≤ 6001/48000`), inside `fixed_high_bound_half`; so removing the leaf means threading `hM` (or an explicit `β ≤ 30001/48000` hypothesis) through the generated `fixed_high_bound_half` → `HalfChainMotive.uniformCommonProbeMotive_of_chosen_half`.

### 3f. The hypothesis `NoCommonZeroAt (1/2)`
```
def NoCommonZeroAt (θ : ℝ) : Prop :=
  ∀ η, IsPrimitiveOnIdeals η.residue → ∀ s : ℂ, θ < s.re → s.re ≤ 2/3 → LFunction η s = 0 → primL η (6*s-3) ≠ 0
```
Nothing proves it. Everything proved around it [Lean]:
* `motiveClauseAt_iff (½≤θ): MotiveClauseAt θ S ↔ NoCommonZeroAt θ` for every S; `MotiveSpine.motiveClauseAt_half_iff` makes `MotiveClauseAt (1/2) S` definitionally `EulerHalf.MotiveClauseHalf S`. So the continuation is no longer an input; the only content is "no common zero of `L(η,s)` and `primL η (6s−3)` in ½<Re s≤2/3".
* `motiveL_ne_zero_iff`: on Re s>½ the continued motive vanishes exactly where `primL η (6s−3)` does (`excFactor_ne_zero`).
* `noCommonZeroAt_of_two_thirds_le` (vacuous for θ≥2/3).
* [derived] It is necessary for the family RH (`β ≤ ½` makes the antecedent `L(η,s)=0, Re s>½` vacuous), so the chain is "RH ⟸ a consequence of RH + the leaves". `∀θ>½ NoCommonZeroAt θ ↔ NoCommonZeroAt (1/2)`.
* [derived] The η₀ instance is vacuous if `L(η₀)` has no zeros in (½,2/3], which is the `y ≤ 1/6` part of the `PhotonCollective` hypothesis; that hypothesis is itself RH-strength.
* Numerical evidence is in `EulerHalf` docstring (η₀: 328 zeros to t=300, min |ζ_K| = 0.0419), not in Lean.

---------------------------------------------------------------------------------------------------------------------------

## Part 4 — cross-connections not yet wired

1. **`MotiveHecke.motiveClauseAt_iff` + `MotiveSpine.MotiveClauseAt.mono` → `DescentBMotive.noCommonZero_descB`.** Conclusion `NoCommonZeroAt (30001/48000)`, matches the sorry's statement exactly; hypothesis available as `hM : NoCommonZeroAt (1/2)` in `riemannHypothesis_half_motive`. Missing: a `NoCommonZeroAt.mono` lemma (one line) and threading `hM` through `fixed_high_bound_half` (generated by `scripts/gen_half.py`), see 3e. Removes 1 of 19 leaves.

2. **`LowPhotonFinal.high_band` (+ its four dependants) is dominated by the PhotonHigh chain.** `LowPhotonFinal.riemannZeta_ne_zero_photon` has leaves {`high_band`, `photon_time_split`}; `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re_photon` and `ProbeFinalAssemblyUnconditional.zeta_nonzero_photon` (wiring report lines 351–352, 359–360) have only `photon_time_split`. They are at c=−52/75 (`UniformCommonProbe_photon`, `PhotonHigh/Hecke/CommonProbe.lean`) whereas `high_band` is at c=−11/16 (OpenAI's geometry), where `PhotonGeometry.openai_geometry_fails` shows OpenAI's high method fails. `high_band` has no users besides line 51 of its own file (`lean_references`). Wiring: retire `LowPhotonFinal` `high_band`/`uniformCommonProbeMotive_photon`/`beta_le_photon`/`riemannZeta_ne_zero_photon` or mark them as superseded; the docstring's "needs OpenAI's chain at those constants" has since been done (commits 25de6884d, 34d43d86e).

3. **Generic route-B theorems not instantiated at `photonLevels`.** `PhotonLevelsRH` discharges `[STRUCT PhotonLevel], α<2, ‖S_k n‖≤A n^α, N_k→∞, q_k→∞` (via `alpha_lt`, `photonLevels_coeff_bound`, `photonLevels_N`, `photonLevels_q`) only for `riemannHypothesis_of_strip` and `riemannHypothesis_of_tailEventually`. The wiring report still shows those five hypotheses un-discharged for `TailEventually.riemannHypothesis_of_tailGolden`, `LeeYangPrimes.riemannHypothesis_of_tailSubordinate`, `LevelTower.riemannHypothesis_of_level_boxes`, `PhotonLevelSignal.riemannHypothesis_of_photonLevels`. Wiring: one-line wrappers `riemannHypothesis_of_photonLevels_golden (h : TailGolden photonLevels)`, `…_subordinate (h : TailSubordinate photonLevels)` (and boxes/hwin), so the report shows the single named input. With item 4 below the three named inputs TailGolden / TailEventually / hstrip are the same statement at `photonLevels`.

4. **`TailSubordinate photonLevels ⟹ hstrip` and `TailGolden photonLevels ⟺ TailEventually photonLevels ⟺ hstrip`** (Part 2, items 5 and 10). Missing: two restriction lemmas (box nesting, `ω≤17999/48000≤1`).

5. **`PhotonCollective` hypothesis ⟺ `PhotonLightUp` strip statement.** `riemannHypothesis_of_collective` hypothesis `H_coll` ⟺ `∀ s, ½<Re s<1 → LFunction η₀ s ≠ 0` (⟸ via `completed = L·(X^sΓ)`, `completed_eq_zero_iff_moment`; ⟹ is inline in the proof) ⟺ `PhotonLightUp.photonLevels_strip_zeroFree_iff` RHS ⟺ (with `TailOpenAI.beta_le`) the hypothesis of `PhotonLightUp.riemannHypothesis_of_narrow`. Missing: the converse direction `L(η₀)≠0 → mellin(conn…)≠0` as a named lemma. No new RH content, just one statement in three costumes.

6. **`ProbeOnly.ProbeBoundsAt` ⟸ `MotiveSpine.PhotonSplitThreeAt`** (Part 2 item 9): `S := F.S`, `hS := F.exclusions`, `J := F.probe η`. Missing: the lemma, plus a `TailTheta θ F.S` for the `ProbeOnly` route (not needed for the `MotiveSpine` route).

7. **`PaymentPhoton` ⟷ `WeilParity`.** `PaymentPhoton.rh_of_photon_payment` internally produces the thesis `StabilityHypothesis`; `WeilParity.EvenSectorPositive` is the same positivity in WeilParity's coordinates (Part 2 item 13). Missing: `weilForm x g = weil (conv g g)` for even windows (pole/prime/arch bookkeeping above, Plancherel for the arch term). Also `weil_criterion_windows` (even-only) is stronger-as-an-axiom than `WeilParity.WeilCriterion` (needs both sectors; `sectors_of_weilPositive`). `PaymentPhoton` is reference-only per CLAUDE.md.

8. **`WeilParity.ArchIntegrable` ⟸ `LowPhotonTimeKernel.window_mellin_vertical_integrable` + digamma growth** (Part 2 item 12). Missing: `W₀(x)=f(log x)` change of variables, and a `Re ψ(¼+ir/2) = O(log)` bound.

9. **`MotiveEuler.unramifiedClosed_motive` ⟷ `HalfEulerWalls`** (3d): `HalfEulerWalls.unramifiedClosed_at_minus_one` is a special case; `MotiveGrowth.primL_strip_growth` is the growth ingredient for a motive-form replacement of the six Euler leaves, not wired into the ½ chain.

10. **The nine margin leaves ⟷ `PhotonGeometry`** (3a): `openai_geometry_fails` + `sourceExponentAt_openai` already contain the evaluation that refutes the balanced leaves; high/floor are refuted by direct evaluation. A `*_false` file like `HalfEulerWalls` is all that is missing; the repair is a per-θ geometry as in `PhotonGeometry` (which `PhotonHigh` consumes).

11. **The only open input of my files, `photon_time_split` (sorry), versus what is proved.** (A1) closed by `LowGramTwoTimeInfinite.original_energy_nonzero_bound_twoTime`; time integral done exactly by `LowPhotonTimeKernel.timeIntegrated_shellProfile`; arithmetic rank ≤ 16·2^{ω(C)} by `LowPhotonExceptionalRank.canonicalJoint_lowRank`; structural constraint `LowPhotonRowSpan.photon_split_forces` (`r + dim L_σ ≤ |rowSet|`; if some low-row span is everything the photon removes nothing, `photon_split_trivial`). Remaining: archimedean spectral bound of the `J₀`-type kernel and the rows' photon share `P^{-1/6}`. The statement is geometry-independent (it quantifies over `X Y`), so it serves both `LowPhotonChain` (OpenAI geometry, 8500/48000) and the PhotonHigh copy. `PhotonHigh/Bridge/LowPhotonTime.lean` carries an unused duplicate sorry `photon_time_split_photon` (no references).
