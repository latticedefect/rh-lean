# Sweep 0: Bridge files Archimedean .. EulerHalf (slice_00, 30 files)

Snapshot 2026-10-24 ~11:08. Read-only: no Lean file edited, no `lake build`, nothing committed.

State notes that matter for reading this:
* The working tree is being edited while I read. `git status` shows `DescentBMotive.lean`, `HalfChainMotive.lean`,
  `HalfChain/Detector/FinalAssembly{ChosenData,FixedHigh,High}.lean`, `scripts/half_patches.py` modified and
  `lean/scripts/wiring_report.txt` truncated to an empty file. The wiring-report content I used is the HEAD version
  (596 lines), which I read before it was emptied. The 29 other slice files are unmodified (matches HEAD).
* `DescentBMotive.lean` in the working tree is NOT the HEAD file. It now has `noCommonZeroAt_mono`,
  `noCommonZero_descB_of_half`, `uniformCommonProbeMotive_of_chosen_descB (hmom) (hM : NoCommonZeroAt (30001/48000))`,
  `beta_le_descB_of (hM)`, and `beta_le_descB := beta_le_descB_of noCommonZero_descB`. `HalfChainMotive` already calls
  `DescentBMotive.beta_le_descB_of (DescentBMotive.noCommonZero_descB_of_half hM)`. So leaf 19 of the main chain is
  already being removed in the uncommitted diff (see 3d). Everything below about DescentBMotive describes the working tree.
* Statements below are what `lean_hover_info` / `lean_file_outline` return (I used the outline and the source; same text).
* Items marked **[derived]** are my own derivations from the defs, not in Lean.
* Items marked **[arith]** were checked by exact rational arithmetic in Python (not Lean).

---------------------------------------------------------------------------------------------------------------------

## Part 1. One line per file

Only `DescentBMotive.lean` contains a `sorry` (`noCommonZero_descB`). No axioms in any of the 30.

1. **Archimedean.lean**: `mellin_dilate` (M(U_x f)(s)=e^{x(½−s)}Mf(s)), `norm_dilate_factor_half` (unimodular on Re s=½), `norm_dilate_factor_ne_one`, `mellin_heat` (M[e^{−t/X}]=X^sΓ(s)), `heat_eq_dilate`, `mellin_heat_via_dilate`, `level_F_eq_mellin` (PhotonLevel.F = M/(6·M[heat])). Open: none (docstring: signal as dilation coefficient, spectral side of throat, not done).
2. **ArchimedeanJoin.lean**: `gammaArg_polar` (Γ(¼+it/2)=√throat·e^{i(θ+(t/2)logπ)}), `riemannSiegelTheta_hasDerivAt` (θ'=½Reψ−½logπ, needs `gammaArg t ∈ slitPlane`), `archWeight_eq` (archWeight=2θ'+logπ), `archTerm_eq_phase`, `weil_eq_phase`. Own inputs: hypotheses `hC : Integrable (cosTransform g)`, `hCθ : Integrable (cosTransform g · phaseVelocity)`, def `CosineInversion g` (named, classical), slitPlane condition.
3. **Boundary0874.lean**: `exponentAt` (OpenAI high exponent with 4 geometry constants exposed), `exponentAt_openai` (= `balancedExponent`), `certificate_fails_at_0874` (exponent >0 at δ=97/250,y=0 for the geometry that gives boundary 437/500). Open: none.
4. **BowenLanford.lean**: `pencil_det`, `change_of_variable`, `level_det_split`, `cusp_det_ne_zero`, `orbitCount`, `trace_pow_eq_sum_orbits`, `two_pow_periodic`, `zeta_not_periodic`, `regL_not_periodic`, `not_tower_of_periodic` (no P-periodic tower converges to regularizedL η₀ on Re s=3). Open: none (π_d integrality not proved, not stated).
5. **CMLevels.lean**: `towerOfLevels` (levels with N_k→∞, common c ⇒ CMTower.Tower), `towerSignal_eq_levelSignal`, `riemannHypothesis_of_levels` (hyps: LevelOf family, c=6, N→∞, uniform `WindowBound`). Open: the uniform WindowBound hypothesis.
6. **CMShift.lean**: `eulerShift`, `amplitude_eulerShift`, `shiftedSignal_translate`, `levelSignalShift_tendsto` (proved; its docstring still says "Open", stale), `windowBoundShift_zero`, `riemannHypothesis_of_shifted_levels`. Open: shifted window bounds ∀T.
7. **CMStrip.lean**: theta-tail bounds, `hasSum_normFiber_theta`, `mellin_theta_a`, `F_sub_L_eq`, `norm_F_sub_L_le`, `LogWindow`, `strip_tendsto_of_log`, `strip_tendsto` (F_k → L(η,·) loc. unif. on Re>½, η.residue≠1, N/(√q log q)→∞), `LFunction_ne_zero_of_strip_levels`. Open: hypothesis `hzf` (local zero-freeness of the StripLevel.F); no `StripLevel` instance exists.
8. **CMStripLevel.lean**: `theta`, `completed`, `ThetaAux.*`, structure `StripLevel` (LevelOf + dual D, q, `dual_window`, `dual_bound`, `fricke`), `F`, `F_differentiableOn` (Re>0), `F_eq_LSeries` (Re>5/2). Open: none (structure fields are the inputs).
9. **CMTower.lean**: structure `Tower`, `coeff_tendsto`, `LSeries_tendsto`, `complexTime_tendsto`, `inverse_tendsto`, `towerSignal_tendsto`, `signal_eq_line`, `riemannHypothesis_of_zeta_ne_zero` (ζ≠0 on Re>½ ⇒ Mathlib RH), `riemannHypothesis_of_window_bounds`. Open: window bound hypothesis.
10. **CMWindow.lean**: structures `Level`, `LevelOf`, `Level.norm_coeff_le`, `norm_LSeries_sub_six_lt`, `Level.LSeries_ne_zero` (zero-free Re s≥7/2 at every level), defs `levelSignal`, `WindowBound`. Open: none.
11. **Ceiling.lean**: `Design` constraint system, `floor_le_bin`, `ceiling_rowwise` (κ=1 ⇒ σ₀≥5/6), `ceiling_bias` (373/496), `ceiling_any_cancellation` (any κ ⇒ σ₀≥583/832), `ceiling_bias_any_contour` (3/4), `half_needs_three`, `small_rows_cap`, attainment examples. Open: none.
12. **Chirality.lean**: `breveGamma2_star_cube` (+ an `example` restating Mathlib's `star_gaussSum_eq`). Open: none.
13. **ConnectPhoton.lean**: `err`, `photonLevels_eventually_zeroFree`, `eta0_ne_zero_openai` (L(η₀)≠0 for Re>41999/48000, s≠1), `photonLevels_zeroFree_openai`. Inputs: hXq, hC, hy, herr→0 on the levels.
14. **Constant232.lean**: `unramifiedClosed_open_region_bound_232` (‖U−1‖≤232·Q^{−17/10}, Re x≥41999/48000, Re w≥9/10, Re z≥4/25). Open: none.
15. **ContractHigh.lean**: `photonPrincipal`, `compensatedPhysicalProbe_high_photon`, `sourcePools`, `sourceNorm`, `sourceProbe_eq`, `sourceProbe_high_photon(_eventually)`, `sourceProbe_joined(_eventually)`. Open: none (bounds on the pieces untouched).
16. **ContractProbe.lean**: `markedPhysicalProbe_photon_cusp`, `compensatedTuple_photon_cusp`, `compPC`, `compensatedPhysicalProbe_photon_cusp`, `sourceProbe_photon_cusp`. Open: none.
17. **ContractSpine.lean**: `sourcePhotonPrincipal`, `sourceFree`, `probe_eventually_eq`, `primitiveContractAt_of_photon`, **def `PhotonSplitAt θ c` (open input)**, `uniformCommonProbeAt_of_photonSplit`, `beta_le_of_photonSplit`, `rh_of_photonSplit_half`.
18. **Corner.lean**: `prime_factor_ne_zero`, `eulerPartial_ne_zero`, `wardProduct_ne_zero`, **def `WardBounded` (open)**, `wardConvergence_of_bounded` (Vitali), `bounded_of_wardConvergence`, `wardConvergence_iff_bounded`, `riemannHypothesis_of_wardBounded`, `collective_plucker`.
19. **CrossBlockPhoton.lean**: `indicator_nsmul_eq_avg`, `cross_block_photon`, `canonicalSextic_unit_eq_one_iff`, `sixth_indicator_local`, `mem_photonResidues_iff_local`, `blockPhotonClass_eq_sexticRows`, `cross_block_sexticRows`, `sexticRows_signal`. Open (docstring only): cancellation of the j≠0 rows at fixed u≠1.
20. **CubicSieveTransport.lean**: `cubicChar_eq_cubicSymbolAtPrime`, `cubicSymbol_eq_cubicSymbolO`, `cubicLargeSieveO(_dual)`, `finiteSexticRow_two_eq_cubicSymbolO`, `finiteSexticRow_four`, `cross_block_cubic_rows(_four)` (mean-square over primary squarefree free rows, j≡2,4 only). Open: none; not covered: mixed/odd j, non-primary rows, pointwise cancellation.
21. **DeBruijnLadder.lean**: `IsNontrivialZero`, `zeta_one_sub_eq_zero`, `near_line_of_zero_free` (Re>θ zero-free ⇒ |Reρ−½|≤θ−½), `zeros_near_line` (|Reρ−½|≤3/8, from `ProbeFinalAssemblyUnconditional.zeta_nonzero`), `ladder`. Open: none.
22. **DescentAMotive.lean**: `beta_le_descA : β ≤ 18001/24000`. Inherits 4 sorry leaves (floor/balanced/high_source_margin_descA, source_gram_power_descA).
23. **DescentBGlobal.lean**: `residualClosed_global_bound` (‖residual−1‖≤20Q^{−37/25}, Re x≥5/8), `coordR_global_bound`, `unramifiedClosed_eq_residual_div`. Open: none.
24. **DescentBGlobalCont.lean**: `resFactor/resProduct`, `resProduct_bound`, `motiveL_bound`, def `globalClosedCorrection_descB` (= motiveL(x+z−1/6)·resProduct), `cont_hasProd`, `cont_eq_global(_openai)`, `signal_cont_eq`, `cont_analytic_x/w/z`, `cont_norm_le`, `cont_source_bound`, `cont_measurable`, `local_lower/ne_zero/inverse_le`, `unramifiedClosed_defect_half`. Hyp: `NormFour S`, `ResidualSmall S`. Open: none.
25. **DescentBGlobalContour.lean**: OpenAI's contour defs/lemmas with `globalClosedCorrection_descB` (`continuedSourceMultiplier_descB`, `arithmeticMultiplier_descB`, `residueArithmetic_descB`, measurability, `continued_triple_eq_raw_descB`). Open: none.
26. **DescentBMotive.lean** (working tree): `sourceExclusions_of_descB`, **`noCommonZero_descB : NoCommonZeroAt (30001/48000)` (sorry)**, `noCommonZeroAt_mono`, `noCommonZero_descB_of_half`, `uniformCommonProbeMotive_of_chosen_descB (hmom)(hM)`, `beta_le_descB_of (hM)`, `beta_le_descB`. `beta_le_descB` inherits 8 more sorry leaves (descA×4, descB margin×3, source_gram_power_descB; +noCommonZero_descB).
27. **DualCancel.lean**: `mainCoeff_eq`, `dualCoeff_eq`, `dualCoeff_eq_zero_of_antisymm`, `sum_mul_char_eq_zero_of_antisymm`, `main_weight_real_char_eq_zero`, `B_char_eq_zero`, `dualCoeff_char_eq_zero`, `mainCoeff_char`. Open: none.
28. **EndpointTheta.lean**: `highExponent`, `highExponent_openai`, `newExponent_eq`, `low_side_new`, `new_endpoint_margin` (E<−1/40000 at θ=41999/48000, l_y=5747/12000), `low_tuple_exponent_new`, `new_low_lengths`. Open: none. Duplicates `Endpoint.new_balanced_endpoint_margin` in the OAI tree (same `newPoly`, `new_square`).
29. **EulerClauseTheta.lean**: `gam`, `unramifiedClosed_theta_bound` (240Q^{−γ(θ)}, 2/3<θ≤1, principal point), `defectTheta`, **structure `TailTheta θ S`**, `globalCorrection_theta_bound`, `globalCorrection_theta_analytic`, `exists_theta_cutoff`, `euler_clause_theta`.
30. **EulerHalf.lean**: `euler_clause_unit`, `signal_congr`, `sourceCorrection_factor` (= c_S·M_S·G_S on Re>2/3), `motiveProduct_ne_zero` (Re>2/3), `residualProduct_analytic/ne_zero` (Re>½), `probeCorrection*`, `euler_clause_half_iff`, `strict_clause_forces`, `strict_clause_fails`, `MotiveClauseHalf`, **def `PhotonSplitMotiveHalf c` (open)**, `uniformCommonProbeMotive_of_split`, `rh_of_photonSplitMotive_half`, `riemannHypothesis_of_photonSplitMotive_half`.

---------------------------------------------------------------------------------------------------------------------

## Part 2. The 16 provider-less inputs

General remark **[derived]**, from the definitions and proved theorems: `PhotonSplitAt`, `PhotonSplitMotiveAt`,
`PhotonSplitMotiveHalf`, `PhotonSplitThreeAt` all have the form `θ < beta → ∃ …`. So each is implied by `β ≤ θ`
(vacuous antecedent). At θ=½: `PhotonSplitAt (1/2) c ↔ β ≤ 1/2` (⇒ is `ContractSpine.beta_le_of_photonSplit`) and
`PhotonSplitMotiveHalf c ↔ β ≤ 1/2` (⇒ is `MotiveSpine.beta_le_of_photonSplitMotiveAt` through `photonSplitMotiveAt_half_iff : Iff.rfl`).
So those two inputs are restatements of `β ≤ ½`, not independent hypotheses. `PhotonSplitThreeAt (1/2) c` is implied by
`β ≤ ½` but does not imply it without clause 1′.

### 2.1 `OAI.Bridge.ContractSpine.PhotonSplitAt θ c` (ContractSpine.lean:83, defined in my slice)
```
θ < beta → ∃ ω σ, 0<ω ∧ ω<beta-θ ∧ 0<σ ∧ ∃ Δ (D : HighData Δ) (F : SourceData D) (H : Character → ℂ → ℂ),
  (∀η, AnalyticOnNhd ℂ (H η) {s | θ<s.re}) ∧ (∀η s, θ<s.re → ‖H η s − 1‖ ≤ 1/2) ∧
  (∀η, F.probe η =O[atTop] x^(θ+c+ω)) ∧
  (∀η, (fun Z => sourcePhotonPrincipal F η Z / sourceNorm F Z − signal (η.excludePrimes F.S F.exclusions.prime) (H η) c Z) =O[atTop] x^(beta+c−σ)) ∧
  (∀η, (fun Z => sourceFree F η Z / sourceNorm F Z) =O[atTop] x^(beta+c−σ))
```
Nothing proves it. Conjunct-level pieces:
* `EulerHalf.euler_clause_unit θ`: the clause-1 conjuncts (analytic, ‖H−1‖≤½) hold for `H ≡ 1` at every θ. Special case of the conjunct only, because the same H sits in clause 3.
* `EulerClauseTheta.euler_clause_theta (2/3<θ≤1) (hS' : SourceExclusions S')`: ∃ S ⊇ S', `SourceExclusions S`, with `sourceCorrection η S` analytic and ‖·−1‖≤½ on Re>θ. Gives clause 1 with H=sourceCorrection, but for an enlarged S, i.e. a different `F`; `F` is existential here so it does not plug in.
* `EulerHalf.strict_clause_forces / strict_clause_fails`: no H analytic on Re>½, equal to `sourceCorrection η S` on Re>2/3 and with ‖H−1‖≤½ on Re>½ exists as soon as the continued motive `L` has a zero in Re>½ (η₀: 7/12+1.0850i, PARI, not in Lean). PhotonSplitAt only asks clause 3 up to O(x^{β+c−σ}), so this is not a refutation, but it kills the natural witness H=sourceCorrection at θ<7/12.
Consumers (not providers): `uniformCommonProbeAt_of_photonSplit`, `beta_le_of_photonSplit`, `rh_of_photonSplit_half`.

### 2.2 `OAI.Bridge.EulerHalf.PhotonSplitMotiveHalf c` (EulerHalf.lean:515, my slice)
Same shape as 2.1 but clause 1 is `MotiveClauseHalf F.S` and clause 3 uses `sourceCorrection η F.S`:
`1/2 < beta → ∃ ω σ …, ∃ Δ D F, MotiveClauseHalf F.S ∧ (low: F.probe η =O x^(1/2+c+ω)) ∧ (principal vs signal(η.excludePrimes…, sourceCorrection η F.S) c) ∧ (free)`.
Nothing proves it. Reductions available (none is a proof of the input):
* `EulerHalf.euler_clause_half_iff`: clause 1′ ⟺ continuation `L` of M_S (exists: `MotiveHecke.motiveContinuation`, outside slice) + no zero of `L` at zeros of L(η,·) in ½<Re≤2/3. With `MotiveHecke.motiveClauseAt_iff` (outside slice) clause 1′ ⟺ `NoCommonZeroAt (1/2)`.
* So `PhotonSplitMotiveHalf c ⟸ NoCommonZeroAt (1/2) ∧ PhotonSplitThreeAt (1/2) c` (= `MotiveHecke.PhotonSplitZeroAt (1/2) c`, via `photonSplitMotiveAt_of_zero`). Open pieces: `NoCommonZeroAt (1/2)` and the three probe clauses.
* In my slice the ingredients are `EulerHalf.sourceCorrection_factor`, `motiveProduct_ne_zero` (Re>2/3), `residualProduct_analytic`, `residualProduct_ne_zero` (Re>½): everything of clause 1′ except the band ½<Re≤2/3.

### 2.3 `OAI.Bridge.HalfRange.PhotonSplitZeroRange` (HalfRange.lean:25)
`∀ θ, 1/2<θ → θ≤41999/48000 → ∃ c, MotiveHecke.PhotonSplitZeroAt θ c`.
Nothing in my slice. **[derived]** It is equivalent to `∃ c, PhotonSplitZeroAt (1/2) c`.
(⇒) Range gives `β ≤ θ` for every θ>½ (`beta_le_of_photonSplitZeroAt`), so `β ≤ ½`, which makes `PhotonSplitThreeAt (1/2) c` vacuous; and Range gives `NoCommonZeroAt (1/2)` (for a given s use θ=(½+Re s)/2).
(⇐) `PhotonSplitZeroAt (1/2) c` gives `β ≤ ½` (`beta_le_of_photonSplitZeroAt`), so `PhotonSplitThreeAt θ c` is vacuous for every θ>½, and `NoCommonZeroAt θ` follows from `noCommonZeroAt_mono` (new, DescentBMotive).
For θ≥2/3 the first conjunct is `MotiveHecke.noCommonZeroAt_of_two_thirds_le`, so on [2/3, 41999/48000] it reduces to `PhotonSplitThreeAt θ c`.

### 2.4 `OAI.Bridge.HilbertPolya.LemmaA T η c` (HilbertPolya.lean:72)
`∃ u v : ℕ→E, ∃ B, (∀k, ‖u k‖≤B ∧ ‖v k‖≤B) ∧ ∀ᶠ x in atTop, Tendsto (fun k => (x^(1/2+c):ℝ)·⟪u k, (T.evolution k (log x)) (v k)⟫) atTop (𝓝 (signal η 1 c x))`.
Nothing. Closest (Archimedean.lean): `mellin_dilate`, `norm_dilate_factor_half` (the Throat dilation flow is unimodular on Re s=½ Mellin modes). Docstring says explicitly that the signal as a dilation coefficient is not done.

### 2.5 `OAI.Bridge.LeeYangPrimes.TailSubordinate levels` (LeeYangPrimes.lean:150)
`∀ ω, 0<ω → ω≤1 → ∃ M≥0, ∀ k, ∃ Gt, DifferentiableOn ℂ Gt (box (1/2+ω) 0 √(5 log N_k)) ∧ (∀ y, Gt(3+iy) = ((levels k).R(3+iy))⁻¹) ∧ ∀ w ∈ box…, ‖Gt w‖ ≤ M·exp((Im w)²/2)`.
Nothing proves it. `ConnectPhoton.photonLevels_eventually_zeroFree` gives zero-freeness of R_k on compacts K⊂{41999/48000<Re<2, s≠1} eventually in k (hyps hXq,hC,hy,herr→0). That covers neither "∀ k", nor the growing box, nor the analytic extension Gt through s=1. Region ω>17999/48000 is already handled for TailEventually by `TailOpenAI.tail_above_openai`.

### 2.6 `OAI.Bridge.MotiveHecke.PhotonSplitZeroAt θ c` (MotiveHecke.lean:648)
`NoCommonZeroAt θ ∧ PhotonSplitThreeAt θ c`. Nothing proves it. Conjunct: `DescentBMotive.noCommonZero_descB : NoCommonZeroAt (30001/48000)` is its first conjunct at θ_B (sorry; now derivable from `NoCommonZeroAt (1/2)` by `noCommonZero_descB_of_half`). For θ≥2/3 the first conjunct is `MotiveHecke.noCommonZeroAt_of_two_thirds_le`. Second conjunct: see 2.7.

### 2.7 `OAI.Bridge.MotiveSpine.PhotonSplitThreeAt θ c` (MotiveSpine.lean:194)
`θ < beta → ∃ ω σ, 0<ω ∧ ω<beta−θ ∧ 0<σ ∧ ∃ Δ D F, (∀η, F.probe η =O x^(θ+c+ω)) ∧ (∀η, (sourcePhotonPrincipal F η Z / sourceNorm F Z − signal (η.excludePrimes…) (sourceCorrection η F.S) c Z) =O x^(beta+c−σ)) ∧ (∀η, sourceFree F η Z / sourceNorm F Z =O x^(beta+c−σ))`.
Nothing proves any of the three bounds. In my slice only the exact rewriting of the object: `ContractSpine.probe_eventually_eq : F.probe η =ᶠ (sourcePhotonPrincipal F η Z + sourceFree F η Z)/sourceNorm F Z`, `ContractHigh.sourceProbe_high_photon(_eventually)`, `ContractProbe.sourceProbe_photon_cusp` (low side as photon+cusp). Free-row clause: `CrossBlockPhoton.sexticRows_signal`/`cross_block_sexticRows` and `CubicSieveTransport.cross_block_cubic_rows(_four)` are partial tools (j≡2,4 constant rows, mean square over primary squarefree u); no Lean statement links them to `sourceFree`.

### 2.8 `OAI.Bridge.PhotonRenorm.RenormalizedTower.LocallyZeroFree T` (PhotonRenorm.lean:183)
`∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, T.Rreg k z ≠ 0` (U = {Re>½}). A predicate on a given tower, not a statement one proves in general. Nothing in my slice. Siblings: `CMStrip.LFunction_ne_zero_of_strip_levels` takes `hzf` of exactly this shape for `StripLevel.F` (nonprincipal η); `ConnectPhoton.photonLevels_eventually_zeroFree` is the same shape for `PhotonLevel.R` (a different structure) on compacts of Re>41999/48000. `BowenLanford.not_tower_of_periodic`: levels that are functions of 2^{−s} cannot converge to `regularizedL η₀` on Re s=3 (note: target of RenormalizedTower is `regularizedL η₀ · E`, so this is a constraint on constructions, not a refutation).

### 2.9 `OAI.Bridge.ProbeOnly.ProbeBoundsAt θ c S hS` (ProbeOnly.lean:26)
`θ<beta → ∃ ω σ, 0<ω ∧ ω<beta−θ ∧ 0<σ ∧ ∀η prim, ∃ J : ℝ→ℂ, J =O x^(θ+c+ω) ∧ (J − signal(η.excludePrimes S hS.prime)(sourceCorrection η S) c) =O x^(beta+c−σ)`.
Nothing proves it. **[derived]** It follows from `PhotonSplitThreeAt θ c` for the witness `F` (take `S:=F.S`, `hS:=F.exclusions`, `J:=F.probe η`, and `ContractSpine.probe_eventually_eq` to split into the principal and free clauses; this is the last step of `MotiveSpine.uniformCommonProbeMotive_of_splitAt`). Not stated as a theorem.

### 2.10 `OAI.Bridge.TailEventually.TailGolden levels` (TailEventually.lean:261)
TailEventually restricted to Y=φⁿ. Nothing proves it. Part for ω>17999/48000: `ConnectPhoton.eta0_ne_zero_openai` is the input of `TailOpenAI.tail_above_openai` (already wired, given `LevelContinuation`). Remaining open: the strip 0<ω≤17999/48000. **[derived]** TailGolden ⟺ TailEventually (take Y=φⁿ ≥ 0 one way; `tailEventually_of_golden` the other), and TailSubordinate + N_k→∞ ⟹ TailEventually (restrict Gt to box(Y) ⊆ box(√(5 log N_k)) eventually).

### 2.11 `OAI.Bridge.WeilParity.WeilCriterion` = `WeilPositive → RiemannHypothesis`
Nothing. (`RHProof.WeilReduction.theorem_R : WeilPositivity ↔ RiemannHypothesis` is an axiom about an opaque `WeilPositivity : Prop` axiom, not connected to `WeilParity.WeilPositive`.)

### 2.12 `OAI.Bridge.WeilParity.ArchIntegrable f` := `Integrable fun r => cosTransform f r * archWeight r` (target hypothesis: `∀ g, IsTest g → ArchIntegrable (conv g g)`)
Nothing proves it. Reduction in my slice: `ArchimedeanJoin.archWeight_eq : archWeight r = 2·phaseVelocity r + log π`. **[derived]** So `ArchIntegrable g ⟸ Integrable (cosTransform g) ∧ Integrable (cosTransform g · phaseVelocity)`, which are exactly the hypotheses `hC`, `hCθ` of `archTerm_eq_phase`/`weil_eq_phase` (the proof of `archTerm_eq_phase` does this split with `integral_add`). Not stated as a lemma. The decay of the cosine transform of C_c^∞ functions and the log growth of Re ψ are not in Lean. Also needed: `ContDiff ℝ ∞ (conv g g)` (WeilParity has continuity and compact support only).

### 2.13 `OAI.Bridge.WeilParity.EvenSectorPositive` := `∀ g, IsTest g → (∀u, g (−u) = g u) → 0 ≤ weil (conv g g)`
Nothing. `ArchimedeanJoin.weil_eq_phase` rewrites `weil g = poleTerm g − primeTerm g + (1/π)∫ cosTransform g r · phaseVelocity r dr` under `hC`, `hCθ`, `CosineInversion g`; no sign information.

### 2.14 `OAI.Bridge.WeilParity.OddSectorPositive` := same for odd `g`
Nothing in my slice. (`WeilParity.weil_odd`, outside slice, is about `weil g` for odd g, not `weil (conv g g)`.)

### 2.15 `RHProof.LPBridge.CKMRVd32` and 2.16 `RHProof.Transport.throat_identification`
Both are `axiom … : Prop` (opaque). Nothing. `ArchimedeanJoin` uses `RHProof.ThroatMeasure.throatMeasure` / `gammaArg` and proves `gammaArg_polar`, `riemannSiegelTheta_hasDerivAt`; that is about the Γ-factor, not about the q→1 positivity-preservation statement.

---------------------------------------------------------------------------------------------------------------------

## Part 3. The 19 leaves and `NoCommonZeroAt (1/2)`

### 3a. Six ½ Euler leaves (`HalfEulerWalls` refutes them)
`unramifiedClosed_open_region_bound_half`: ∀ Q A eta v x w z, 4≤Q, ‖A‖≤1, ‖eta‖≤1, ‖v‖≤1, ½≤Re x, 9/10≤Re w, 4/25≤Re z → ‖unramifiedClosed Q A eta v x w z − 1‖ ≤ 240·Q^{−17/10}.
`unramifiedClosed_second_region_bound_half`: same with 19/20≤Re w, 33/200≤Re z, bound 240·Q^{−18149/10000}.
`open_region_denominators_half`: … → 1−coordR Q A x z ≠ 0 ∧ 1−coordV Q z ≠ 0 ∧ 1−coordD Q eta v x ≠ 0.
`marked_bound_half`: ‖regionMarked Q A η x w z‖ ≤ 16 (½≤Re x, 19/20≤Re w, 33/200≤Re z).
`principal_marked_error_bounds_half`, `region_marked_error_bounds_half`: ‖principalMarked+coordD‖≤28Q^{−1/2} ∧ ‖star η·Q^s‖·‖…‖≤28Q^{−1/2} (480≤Q, ½≤Re s).
Nothing in my slice proves any of them (they are false). Relations:
* `Constant232.unramifiedClosed_open_region_bound_232`: same shape as `…_open_region_bound_half` but x≥41999/48000 and constant 232<240. Strengthens OpenAI's `unramifiedClosed_open_region_bound` (240) at OpenAI's region only; not the ½ leaf.
* `DescentBGlobal.residualClosed_global_bound` (‖residualClosed−1‖≤20Q^{−37/25}, **5/8≤Re x**, w≥9/10, z≥4/25), `unramifiedClosed_eq_residual_div` (**5/8≤Re x**, z≥4/25): the step-B replacement of the "open region" leaf. Threshold 5/8, so not usable at ½.
* `DescentBGlobalCont.unramifiedClosed_defect_half` (`480≤Q`, `5/8≤Re x`, w≥9/10, z≥4/25, v=1 ⇒ ‖U−1‖≤½): per its docstring this is all the slot chains use of the second-region bound, at step B. Name says "half" = bound ½, region is 5/8. Cannot reach Re x=½: at x=½, z=1/6, A=1 the denominator 1−R vanishes (`open_region_denominators_half_false`).
* `DescentBGlobalCont.globalClosedCorrection_descB`, `cont_*`: the continued global correction used at θ_B=30001/48000; no ½ analogue exists.
* `EulerHalf.sourceCorrection_factor`, `residualProduct_analytic/ne_zero` (down to Re>½), `motiveProduct_ne_zero` (Re>2/3): the ½ factorisation, but only at the principal point (w=1, z=1/6), not on the (x,w,z) regions of these leaves. `HalfChainMotive.uniformCommonProbeMotive_of_chosen_half` already routes the *Euler clause of the contract* through the motive, yet the six leaves still appear in the chain's leaf list; they enter through the copied high-side/chosen-data files (`chosen_data_height_half`, `fixed_high_bound_half`; not traced by me, those files are outside my slice).
* HalfEulerWalls itself says principal/region_marked fail for a reason that is not the Euler factor (slot replacement B=η̄Q^s times P≈R/(1−R); decays only for Re s>3/5), so no repair of the Euler factor alone helps those two.

### 3b. Nine `*_source_margin_{descA,descB,half}` leaves
Shape (descA): `sourceExponent a d R q − (1501/24000+Δ) ≤ margin(Δ,loss,ζ,δ)` with the same right-hand sides as OpenAI's `balanced/high/floor_source_margin`, only the offset `8999/48000` replaced by `θ−11/16`: descA `1501/24000`, descB `−2999/48000`, half `−3/16`. `sourceExponent` and the margins do not depend on θ.
Nothing in my slice proves them. **[arith]** They are false as stated: take Δ=loss=ζ=0, d=13/16:
* floor (q=1/100) and high (R=1−δ, q=δ/2, any δ): original holds with *equality*, so LHS−RHS = 41999/48000−θ >0: descA 1999/16000, descB 5999/24000, half 17999/48000.
* balanced at δ=0,x=0,R=1 (`balancedRowCount 0 y = 1`): LHS=−331/16000+(41999/48000−θ) vs RHS=−1/40000: LHS=0.10425 (A), 0.22927 (B), 0.35429 (half) > −0.000025.
Relevant files (obstructions, not proofs):
* `Ceiling.ceiling_rowwise` (σ₀≥5/6 for κ=1, i.e. rows bounded one by one, OpenAI), `ceiling_bias` (373/496), `ceiling_bias_any_contour` (3/4), `ceiling_any_cancellation` (**σ₀≥583/832≈0.7007 for every κ**, never uses the high side). θ_A=0.75004 sits below the κ=1 ceiling 5/6; θ_B=0.625 and ½ are below every ceiling in the Design system. OpenAI's geometry (l_x=17/48, l_y=5747/12000, ℓ=1/6, h=13/16, b=1497/12000) has low-side value 1−h/6+b/12 = 41999/48000 (`EndpointTheta.low_side_new`), which is why only θ=41999/48000 closes.
* `EndpointTheta.newExponent_eq`, `new_endpoint_margin`: proves the Δ=0 case of balanced at θ=41999/48000 only (duplicate of `Endpoint.new_balanced_endpoint_margin`). `highExponent` is affine in θ, so the same expression at θ_A/θ_B/½ is larger by 41999/48000−θ.
* `Boundary0874.certificate_fails_at_0874`: moving the boundary to 437/500 via *geometry* also fails (exponent >0 at δ=97/250,y=0). Different failure from the leaves (those keep the geometry).

### 3c. `source_gram_power_descA`, `source_gram_power_descB`, `source_compensated_gram_sqrt_half`
* `source_gram_power_descA (Z δ) (hZ : 0<Z) : Z^(17/48)·(Z^(499/4000))^(1/6)·(Z^(5747/12000))^δ = Z^(1501/12000+(5747/12000)δ)`; descB RHS exponent `−2999/24000+…`.
  **[arith]** LHS exponent is 17/48+499/24000+(5747/12000)δ = 8999/24000+…, independent of θ; RHS constants 1501/12000 and −2999/24000 differ, so both are false for every Z≠1 (the original `source_gram_power` has 8999/24000, and the proved `source_gram_sqrt_power_descA/B` only square-root the false RHS).
* `source_compensated_gram_sqrt_half`: √(compensated Gram expression) ≤ √(3q/L)·Z^(−3/16+(5747/24000)δ). **[arith/derived]** q=1,L=1,δ=0, Z large: LHS ≥ Z^{17/96}, RHS = √3·Z^{−3/16}; false (original exponent is +8999/48000≈+3/16).
Nothing in my slice proves or touches them.

### 3d. `DescentBMotive.noCommonZero_descB : NoCommonZeroAt (30001/48000)`
In the HEAD file it was a bare sorry with the docstring "follows from `NoCommonZeroAt (½)`". In the working tree: `noCommonZeroAt_mono {θ θ'} (h : NoCommonZeroAt θ) (hθ : θ ≤ θ') : NoCommonZeroAt θ'` (proved, one line from the def), `noCommonZero_descB_of_half (hM : NoCommonZeroAt (1/2))`, and `beta_le_descB_of (hM : NoCommonZeroAt (30001/48000))`; `HalfChainMotive.uniformCommonProbeMotive_of_chosen_half` passes `noCommonZero_descB_of_half hM`. So on the ½ chain this leaf is already reduced to the chain's own hypothesis `NoCommonZeroAt (1/2)` (uncommitted). The standalone `noCommonZero_descB` sorry survives only inside `beta_le_descB` (used by the strict route). Wiring report needs a rerun to see leaf count 18.

### 3e. `NoCommonZeroAt (1/2)` (hypothesis of `riemannHypothesis_half_motive`)
`∀ η, IsPrimitiveOnIdeals η.residue → ∀ s, θ<Re s → Re s ≤ 2/3 → LFunction η s = 0 → primL η (6s−3) ≠ 0` at θ=½.
Nothing proves it. Related in my slice:
* `EulerHalf.motiveProduct_ne_zero` (M_S≠0 for Re>2/3) and `MotiveHecke.noCommonZeroAt_of_two_thirds_le` (outside slice; vacuous for θ≥2/3): everything above 2/3 is done; the band ½<Re≤2/3 is the content.
* **[derived]** `CMStrip.LFunction_ne_zero_of_strip_levels` would give `LFunction η s ≠ 0` for Re>½ for a nonprincipal η of order ≥3, which makes the η-slice of `NoCommonZeroAt (1/2)` vacuous. Conditional on `hzf` and on a `StripLevel` instance, neither exists.
* Numerical only (docstring, not Lean): for η₀ the non-vanishing was checked at 328 critical zeros of 3.7.b.a, min |ζ_K(7/12+iγ/6)|=0.0419.

---------------------------------------------------------------------------------------------------------------------

## Part 4. Cross-connections not yet wired

Format: [my theorem] ↔ [target/hypothesis], then what connects.

1. **ProbeBoundsAt from PhotonSplitThreeAt.** `ContractSpine.probe_eventually_eq` (+ `MotiveSpine.PhotonSplitThreeAt` witness) ↔ `ProbeOnly.ProbeBoundsAt θ c S hS` (open input of `ProbeOnly.zeta_ne_zero_of_probe_bounds`). Match is exact in shape (J:=F.probe η, S:=F.S, hS:=F.exclusions); the missing lemma is `PhotonSplitThreeAt θ c → ∃ S hS, ProbeBoundsAt θ c S hS`, which is the last paragraph of `uniformCommonProbeMotive_of_splitAt`. Gives ProbeBoundsAt no provider except the larger open input.
2. **TailTheta provider.** `EulerClauseTheta.exists_theta_cutoff : 2/3<θ → ∃ N, 4≤N ∧ ∀ S, (∀P, absNorm P.val ≤ N → P.val ∈ S) → TailTheta θ S` ↔ `[STRUCT TailTheta θ S]` hypothesis of `ProbeOnly.zeta_ne_zero_of_probe_bounds`. Report says `TailTheta` has only `TailTheta.mk`. Missing: `2/3<θ → ∃ S, SourceExclusions S ∧ TailTheta θ S`. The proof of `euler_clause_theta` builds exactly this inline (`hT : TailTheta θ (S' ∪ smallPrimeSet N)`), not exported. Extract it.
3. **ArchIntegrable.** `ArchimedeanJoin.archWeight_eq` (+ `hC`,`hCθ` of `archTerm_eq_phase`) ↔ `WeilParity.ArchIntegrable (conv g g)` (hyp of `riemannHypothesis_of_sectors`). Connect with `archIntegrable_of_integrable (hC : Integrable (cosTransform g)) (hCθ : Integrable (fun r => cosTransform g r * phaseVelocity r)) : ArchIntegrable g` (add/const_mul on `archWeight_eq`). Then the two integrability facts remain open (Schwartz-type decay of the cosine transform, log growth of Re ψ, smoothness of `conv g g`).
4. **Weil seam.** `WeilParity.WeilCriterion` ↔ `RHProof.WeilReduction.theorem_R : WeilPositivity ↔ RiemannHypothesis`: differ in that `WeilPositivity` is an opaque axiom. Not connected; they would only match after proving `WeilPositivity ↔ WeilParity.WeilPositive` (outside slice, not mine).
5. **CMStrip hzf.** `CMWindow.Level.LSeries_ne_zero` (Re s≥7/2) + `StripLevel.F_eq_LSeries` (Re s>5/2) give `(levels k).F z ≠ 0` for all k on K ⊆ {Re ≥ 7/2}: the Re≥7/2 part of `hzf` in `CMStrip.LFunction_ne_zero_of_strip_levels`. Not stated. Remaining compacts (½<Re<7/2) are the open part. Same shape as `PhotonRenorm.RenormalizedTower.LocallyZeroFree`.
6. **ConnectPhoton is superseded.** `ConnectPhoton.photonLevels_zeroFree_openai` (hyps hXq,hC,hy,herr) ↔ hypothesis of `PhotonLightUp.riemannHypothesis_of_levels_zeroFree` for K ⊆ {Re>41999/48000}. `PhotonLightUp.photonLevels_zeroFree_above_openai` already proves this for `photonLevels` without the four extra hypotheses (from `LevelContinuation`), and `riemannHypothesis_of_narrow` reduces to the narrow strip. Nothing left to wire; ConnectPhoton's `photonLevels_*` can be dropped. `ConnectPhoton.eta0_ne_zero_openai` is already used by `TailOpenAI`.
7. **Tail inputs are nested** (not in my slice, derived while reading defs): TailSubordinate (+N_k→∞) ⟹ TailEventually ⟺ TailGolden. Missing lemmas `tailEventually_of_subordinate` (box_mono, hN) and `tailGolden_of_eventually` (specialise Y=φⁿ). Matters because the three are listed as separate open inputs (`LeeYangPrimes.riemannHypothesis_of_tailSubordinate`, `PhotonLevelsRH…_tail`, `TailEventually.riemannHypothesis_of_tailGolden`).
8. **PhotonCollective.** `Corner.collective_plucker`'s inner `key : mellin (conn · (u+v)) ((v−u)/2) = completed u · completed v` ↔ hypothesis of `PhotonCollective.riemannHypothesis_of_collective` (`∀ x y, 0<y<½ → mellin (conn · (1+2xI)) y ≠ 0`). With u=½−y+ix, v=½+y+ix the hypothesis says `Λ_{η₀}` has no zero in 0<Re<1, Re≠½ (RH for ζ·L(χ₋₃) off-line). `key` is a local `have`; exporting it (or `PhotonCollective.double_mellin`, outside slice) gives the restatement. Plücker itself is not needed.
9. **Euler leaves vs step B.** `DescentBGlobalCont.unramifiedClosed_defect_half` (Re x≥5/8, Q≥480, v=1, bound ½) ↔ `ProbeEuler.unramifiedClosed_second_region_bound_half` (Re x≥½, 240Q^{−18149/10000}). Different region and bound; cannot be wired as stated (x∈[½,5/8) uncovered, and at ½ the denominator 1−R vanishes).
10. **Constant232.** `unramifiedClosed_open_region_bound_232` (232) ↔ OpenAI's `unramifiedClosed_open_region_bound` (240) and `EulerClauseTheta.unramifiedClosed_theta_bound` (240Q^{−γ(θ)}, same proof recipe). 232 could replace 240 in the latter (same `continuedCorrection_defect_bound`); no target depends on it.
11. **EndpointTheta duplicates** `Endpoint.new_balanced_endpoint_margin` (same `newPoly`, `new_square`, `nA/nB/nD` = `newA/newB/newD`). `balanced_source_margin` is proved from the latter, so EndpointTheta is not on any chain.
12. **CM levels and the trivial character.** `CMWindow` docstring: the Eisenstein line drops out (`⟨P_η,1⟩=Σ_xη(x)=0`); `CMStripLevel` scope: order ≥3, trivial η not reached; `DualCancel.sum_eq_zero_of_antisymm`: a dual-cancelling CM vector has Σ_x c(x)=0, no ζ_K component. Docstring-level only: the universally quantified `levels η hp` / `tower η hp` hypotheses in `CMLevels`, `CMShift`, `CMTower` cannot be realised by genuine CM levels for η₀ if η₀ satisfies `IsPrimitiveOnIdeals` (I did not check that predicate for η₀).
13. **Already wired, no action:** `Corner.wardConvergence_iff_bounded` ties `WardBounded` and `WardConvergence` (the two providers in the report are each other: circular); `EulerHalf.euler_clause_half_iff` + `MotiveHecke.motiveClauseAt_iff` (clause 1′ ⟺ NoCommonZeroAt); `CMTower.riemannHypothesis_of_zeta_ne_zero` used by every spine.
