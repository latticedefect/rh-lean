# agent_sweep_1: slice_01 (30 files of lean/OAI/Bridge), 2026-10-24

Read-only. All 30 files read in full. Statements taken from the source and `lean_hover_info`; usage from `lean_references`;
sorry/axiom status from `lean_diagnostic_messages` (HalfEulerWalls, HalfEuler, HalfRange, HilbertPolya, LeeYangPrimes, ForceHalf,
HalfConnect, HalfFill, LowContour, HalfChainMotive, JacobiTower: no errors; only JacobiTower has a real `sorry`, `jacobi_throat`).
Nothing edited, no build. Claims marked **[arith]** come from exact-rational Python on the transcribed Lean statements
(scratchpad `mc2.py`, `exact_pts.py`, `gram.py`), not from a Lean proof. Claims marked **[not in Lean]** are short derivations I
believe go through but are not stated anywhere in the tree.

## 0. Headline

1. **18 of the 19 leaves are false as stated** (not merely unproved). Six Euler leaves: refuted in Lean (`HalfEulerWalls`, compiles
   clean, `example : False` blocks tie each refutation to the leaf). The other twelve: refuted by arithmetic [arith], witnesses in
   section 3. The 19th, `noCommonZero_descB`, is a trivial consequence of the chain's own hypothesis `NoCommonZeroAt (1/2)`
   (monotone in θ; no `mono` lemma exists, and `noCommonZero_descB` has one consumer, `DescentBMotive.lean:50`).
2. **None of the 16 provider-less inputs is proved, reduced, or instantiated by anything in my 30 files.** Three of them are
   defined in my files (`HalfRange.PhotonSplitZeroRange`, `HilbertPolya.LemmaA`, `LeeYangPrimes.TailSubordinate`). Exact relations
   (equivalences, implications, strength order) are in section 2.
3. Concrete unwired links (section 4), the most useful: (a) `HilbertPolya.signal_isBigO_of_lemmaA` -> `PhotonSignal.riemannHypothesis_of_eta0_signal`
   would cut `LemmaA` from "every primitive η" to η₀ only (the same trick `RHTie.riemannHypothesis_of_photonWall` already does for the
   photon tower); (b) `TailSubordinate => TailEventually <=> TailGolden`; (c) `NoCommonZeroAt.mono` for `noCommonZero_descB`.

## 1. One line per file (main proved results | own open inputs)

1. FieldWall | `theta_gain_wall`: σ₀ ≥ 1 − 5z₀/6 for 0 ≤ z₀ ≤ 1/6 under OpenAI's low-side constraints (b/12, (lx+ly−1)/2, (1+3ℓ−2(lx+ly))/8); instances 31/36 (z₀=1/6), 143/144 (1/120), 11/12 (1/10), 43/48 (1/8). | none (constraints are hypotheses).
2. FifthFrequency | `gauss_fifth_frequency`: χ_a(p)⁻¹·g_a(p⁵h)=g_a(h); `gauss_fifth_frequency_ne`: the fifth-power shift is not an invariance when χ_a(p)≠1, g≠0. | none.
3. ForceHalf | `PrimitiveContractAt`/`UniformCommonProbeAt` (θ,c parametric), `uniformCommonProbe_iff` (OpenAI's Prop = θ=41999/48000, c=−11/16), `nonzero_of_probe_bounds_at`, `beta_le_of_probe_at`, `hecke_ne_zero_of_probe_at`, `zeta_ne_zero_of_probe_at`, `rh_of_probe_half`, `openai_through_chain`; `marked_plus_D_eq`, `coordR_principal` (R enters the Euler defect linearly). | `UniformCommonProbeAt θ c` (hypothesis; 4 providers in the report).
4. Front | `zero_near_limit_or_above_front`, `front`, `zero_free_below_front` from a rate ‖R−L‖ ≤ A e^{−c√q+π|Im|/2}. | the rate `hrate` is a hypothesis.
5. FrontStrip | `strip_zero_pinned`, `strip_zero_free` for `CMStrip.StripLevel` (rate from `CMStrip.norm_F_sub_L_le`). | none beyond the CMStrip hypotheses.
6. GeneralRowNorm | `general_reflected_exponent` (row norm for M+ℓ ≤ 1), `general_recovers_openai`, `long_dual_breaks_row_norm` (M+ℓ>1: exponent ≥ M+(M+ℓ−1)), `thirtyone_design_penalty` (1/6, 37/36). | none.
7. GoldenEndpoint | row count with (α, c_M, c) as parameters (`rowCount_openai`), monotonicity in α and c_M, φ identities, `surrogate_certificate`, `golden_certificate` (OpenAI's endpoint certificate at σ₀=8741/10000 for α=φ/2, c_M=φ⁻¹), `openai_fails_at_8741`. | the golden inputs (two moment estimates) are unproved and not used downstream.
8. GoldenPhase | `golden_block_trace_det` (B²+B=I, non-scalar 2×2 ⇒ tr=det=−1), `golden_det_is_exp_pi_I`, `golden_roots`, `cos_pi_div_five_eq_half_phi`. | none.
9. GramPhotonSplit | `photon`, `inner_eq_photon_add_cusp`, `norm_sq_cusp` (Bessel), `norm_inner_le_split`, `low_bound_of_split`, `low_exponent_of_split` (|⟨A,B⟩| ≤ 2 Z^{(d+M')/2+max(0,b/12−κ/2)}). | κ: four Gram hypotheses (cusp Gram ≤ Z^d, photon Gram ≤ Z^{d+b/6}, rows ≤ Z^{M'}, rows' photon energy ≤ Z^{M'−κ}); the docstring notes OpenAI's exceptional block is not rank-one per class.
10. GraphRH | `deligne_sq_le`, `level_cusp_heckePoly_ne_zero`, `level_graphRH` (cusp Ihara determinant zero-free on Re s > ½ at every level). | none.
11. HalfChain | `riemannHypothesis_half` (RH from OpenAI's chain at ½). | no own sorry; 19 leaves in its cone (strict Euler clause, no hypothesis).
12. HalfChainMotive | `uniformCommonProbeMotive_of_chosen_half`, `zeta_ne_zero_half_motive`, `riemannHypothesis_half_motive`. | `NoCommonZeroAt (1/2)` + the 19 leaves.
13. HalfConnect | `SignalTower η`, `signalShift_tendsto`, `WindowBound`, `signal_isBigO`, `SignalTower.ofTower`/`ofPhoton`, `windowBound_ofPhoton`, `uniformCommonProbe_half`, `hecke_family_ne_zero_of_towers`, `riemannHypothesis_of_towers`. | a `SignalTower η` and window bound `hwin` for every primitive η (raw hypothesis, not tagged OPEN).
14. HalfEuler | `residualClosed_bound_of_exponents`, `principal_residual_bound`, `principal_coordR_lt_one`, `principal_correction_ne_zero_strict`, `principalSlot_differentiableAt_strict` (used: `HalfChain/PrincipalSignalComparison.lean:72`), band versions `coordR_band_lt_one`, `open_region_denominators_band`, `residualClosed_band_bound`, `marked_bound_band` (no users outside HalfEuler itself). | none.
15. HalfEulerWalls | `*_false` for the six Euler leaves + `example : False` ties; `principalSlot_add_one_eq`; `slot_algebra`. | none.
16. HalfFill | `idealCoeff_mask_self`, `ProbePairAt`, `contract_of_probePair`, `rh_of_probePair_half`, `signal_small_of_probePair`, `probePair_of_signal_small`, `casimir_level_of_contract`, `casimirFloor_of_contract_half`. | `ProbePairAt` at ½ (hypothesis of `rh_of_probePair_half`).
17. HalfLinesBeta | `betaLine = max β (51/100)` and its facts (`le_betaLine` is a CLOSED target in the report). | none.
18. HalfLinesEuler | `_line` copies of OpenAI's first-region Euler bounds on Re x ≥ ½ (Re z ≥ 17/50, Re x+Re w ≥ 1+eps): `unramifiedClosed_first_region_bound_line`, ramified/unramified products, analyticity in x. | none.
19. HalfLinesRows | free-row x-contour on any line l > ½: `first_x_integral_eq_line` and its growth/analyticity inputs. | none.
20. HalfLinesSelected | selected local factors on Re x ≥ ½: `continuedCompensatedLocal_bound_line`, `continued_selected_slot_bound_line`, `continued_selected_tuple_bound_line`. | none.
21. HalfRange | `PhotonSplitZeroRange` (def), `zeta_ne_zero_of_range`, `riemannHypothesis_of_range`. | `PhotonSplitZeroRange`.
22. HalfRepair | model-level floor: `central_low_floor` (1 ≤ θ(1+z₀)), `floor_cubic` (6/7), `floor_half` (2/3), `half_rows_conflict`, `half_needs_gain_one` (z₀ ≥ 1), `photon_split_removes_loss`, `photon_split_floor`, `floor_photon` (½). | none (real arithmetic over model hypotheses).
23. HilbertPolya | `Tower`, unitary `evolution`, `coefficient_bound`, `LemmaA` (def), `signal_isBigO_of_lemmaA`, `probePair_of_lemmaA`, `zeta_ne_zero_of_lemmaA`, `trivial_of_zero_of_re_nonpos`, `riemannHypothesis_of_lemmaA`. | `LemmaA T η c` for every primitive η (and a `Tower`; `JacobiTower.jacobiTower` provides one).
24. Hurwitz | `hurwitz_ne_zero_local`, `hurwitz_ne_zero`, `LFunction_ne_zero_of_zeroFree_limit`, `..._of_locally_zeroFree_limit`, `η₀`, `riemannHypothesis_of_zeroFree_limit`. | the level family F_k (hypotheses).
25. JacobiTower | `jacobi N` (Meixner–Pollaczek Jacobi matrix on ℓ², self-adjoint), `jacobiTower : Tower E`, `jacobi_throat_closed`. | **`jacobi_throat` (sorry)**: ⟨e₀, e^{iuJ_N} e₀⟩ → ∫ ξ·U_u ξ (= 1/√cosh u).
26. JoinUp | `probe_joined`: low integral of (photon pairing + cusp pairing) = principal-photon row + free rows, for slot tuple `Fin 0` (no slot primes). | none.
27. LeeYangPrimes | `site`, `prod_sites` (Lee–Yang induction), `fugacity`, `site_eq_heckePoly`, `euler_sites_nonzero`, `level_sites_nonzero`, `level_euler_sites_nonzero`; `riemannHypothesis_of_tailSubordinate`. | `TailSubordinate levels` (def, open) + level hypotheses.
28. LevelTower | `norm_E_ge_three`, `eventually_line_lower`, `R_tendsto`, `levelTower : PhotonSignalTower`, `levelTower_G`, `riemannHypothesis_of_level_boxes`. | `hbox` (= `TailSubordinate`, same statement) + level hypotheses.
29. LongDualObstruction | `row_test_after_line`, `line_removal_floor` (J − D/K ≤ C): removing one eigenline cannot shorten a long dual sum. | none.
30. LowContour | `residualClosed`, `unramifiedClosed_mul_one_sub_R`, `coordR_bound_sharp`, `residualClosed_low_bound` (z ≥ 7/40), residual/motive products, `unramifiedFactor_split`, `unramifiedProduct_eq_mul`, `unramifiedProduct_continues_low_z` (no users). | `LowContour.MotiveContinuation S η u x` (hypothesis; docstring says "not formalized", but see 4.6).

## 2. The 16 provider-less inputs

Notation: β = `HeckeZeroSupremum.beta`. "nothing" = no theorem in the 30 files proves it, an equivalent/stronger form, a special case, or a conjunct.

**2.1 `ContractSpine.PhotonSplitAt θ c`.** Statement (ContractSpine.lean:83): θ<β → ∃ ω σ, 0<ω ∧ ω<β−θ ∧ 0<σ ∧ ∃ Δ (D : HighData Δ) (F : SourceData D) (H : Character → ℂ → ℂ),
(∀η, AnalyticOnNhd ℂ (H η) {θ<re}) ∧ (∀η s, θ<s.re → ‖H η s − 1‖ ≤ ½) ∧ (∀η, F.probe η =O x^{θ+c+ω}) ∧
(∀η, (sourcePhotonPrincipal F η Z / sourceNorm F Z − signal (η.excludePrimes F.S _) (H η) c Z) =O x^{β+c−σ}) ∧ (∀η, sourceFree F η Z / sourceNorm F Z =O x^{β+c−σ}).
Nothing proves it. It implies `UniformCommonProbeAt θ c` (ContractSpine, not mine), the same Prop that two of my files target by other
routes: `HalfConnect.uniformCommonProbe_half (c) (tower) (hwin) : UniformCommonProbeAt (1/2) c` and `HalfFill.contract_of_probePair (h : ProbePairAt θ c ω σ) : PrimitiveContractAt θ c ω σ`.
Clause-level relations, none a proof: low clause <-> `GramPhotonSplit.low_exponent_of_split` (abstract inner-product space, four open Gram bounds) and `JoinUp.probe_joined` (identity only, slot tuple `Fin 0`); Euler clause <-> `HalfEuler`/`HalfEulerWalls` (true pieces for the residual; the motive part is the open band condition). `HalfRepair.floor_cubic`/`photon_split_floor` say that in the abstract design the low clause with the cubic theta (z₀=1/6) forces θ ≥ 6/7 even with the photon split; that is a model statement, not a Lean statement about `SourceData`.

**2.2 `EulerHalf.PhotonSplitMotiveHalf c`.** Statement (EulerHalf.lean:515): ½<β → ∃ ω σ, 0<ω ∧ ω<β−½ ∧ 0<σ ∧ ∃ Δ D F, `MotiveClauseHalf F.S` ∧ (∀η, F.probe η =O x^{½+c+ω}) ∧ (∀η, sourcePhotonPrincipal/N − signal (η.excludePrimes F.S) (sourceCorrection η F.S) c =O x^{β+c−σ}) ∧ (∀η, sourceFree/N =O x^{β+c−σ}).
It is `MotiveSpine.PhotonSplitMotiveAt (1/2) c` by `Iff.rfl` (`photonSplitMotiveAt_half_iff`) and is implied by `MotiveHecke.PhotonSplitZeroAt (1/2) c`; neither in my files. In my files: nothing proves it. `HalfChainMotive.uniformCommonProbeMotive_of_chosen_half (hmom : ChosenMomentInput_half) (hM : NoCommonZeroAt (1/2)) : UniformCommonProbeMotive (1/2) (-11/16)` proves the *downstream* contract that `EulerHalf.uniformCommonProbeMotive_of_split` also produces, but it does so on the copy types `HighData_half`/`SourceData_half` (not `HighData`/`SourceData`) and with one combined high bound (J − signal), not the principal/free split. So it does not instantiate `PhotonSplitMotiveHalf`. Its hypothesis `hM` is exactly the first conjunct's content (`MotiveHecke.motiveClauseAt_iff`: `MotiveClauseAt θ S ↔ NoCommonZeroAt θ`).

**2.3 `HalfRange.PhotonSplitZeroRange`** (defined in my file, HalfRange.lean:25): ∀ θ, ½<θ → θ ≤ 41999/48000 → ∃ c, `PhotonSplitZeroAt θ c`.
Nothing proves it. Reductions available: `PhotonSplitZeroAt θ c := NoCommonZeroAt θ ∧ PhotonSplitThreeAt θ c`; for θ ≥ 2/3 the first conjunct is proved (`MotiveHecke.noCommonZeroAt_of_two_thirds_le`), so on [2/3, 41999/48000] the range input is `PhotonSplitThreeAt` alone. **[not in Lean]** `∃ c, PhotonSplitZeroAt (1/2) c ⇒ PhotonSplitZeroRange` by monotonicity in θ (reuse σ, Δ, D, F; take ω' = θ+ω−θ' if positive, else any small ω' < β−θ'; `NoCommonZeroAt` is monotone), so the range input is weaker than the θ=½ input. `HalfRange.zeta_ne_zero_of_range` and `riemannHypothesis_of_range` are the only consumers (RH, standard axioms).

**2.4 `HilbertPolya.LemmaA T η c`** (defined in my file, HilbertPolya.lean:72): ∃ u v : ℕ → E, ∃ B, (∀k, ‖u k‖ ≤ B ∧ ‖v k‖ ≤ B) ∧ ∀ᶠ x in atTop, Tendsto (fun k => (x^{1/2+c}:ℝ) * ⟪u k, T.evolution k (log x) (v k)⟫) atTop (𝓝 (signal η (fun _ => 1) c x)). The report input is this for every primitive η.
Nothing proves it. `JacobiTower.jacobi_throat` is *not* a special case: its limit is the throat coefficient ∫ ξ·U_u ξ = 1/√cosh u (`Throat.throat`), not `signal η`; the tower is the same kind (`jacobiTower : Tower E`), so it is at most an ingredient. Consequences proved: `signal_isBigO_of_lemmaA : LemmaA T η c → signal η (fun x => 1) c =O[atTop] fun x => x^(1/2+c)`; `probePair_of_lemmaA`; `zeta_ne_zero_of_lemmaA`; `riemannHypothesis_of_lemmaA`. Same strength class as `HalfConnect` `hwin` (both yield `signal =O x^{1/2+c+ω}`).

**2.5 `LeeYangPrimes.TailSubordinate levels`** (defined in my file, line 150): ∀ ω, 0<ω → ω ≤ 1 → ∃ M ≥ 0, ∀ k, ∃ Gt, DifferentiableOn ℂ Gt (box (½+ω) 0 √(5 log N_k)) ∧ (∀y, Gt(3+iy) = (R_k(3+iy))⁻¹) ∧ ∀ w ∈ box…, ‖Gt w‖ ≤ M·exp((Im w)²/2).
Nothing proves it. It is *identical* to the `hbox` hypothesis of `LevelTower.riemannHypothesis_of_level_boxes` (the two typecheck against each other by defeq; `riemannHypothesis_of_tailSubordinate` is one line). Strength order (all provider-less):
`TailSubordinate ⇒ TailEventually ⇔ TailGolden`, and `TailEventually ⇒ hstrip` (the ω ≤ 17999/48000 clause of `PhotonContinuation.riemannHypothesis_of_photonLevels_strip_only`). Of these only `TailGolden ⇒ TailEventually` is in Lean (`tailEventually_of_golden`). **[not in Lean]**: `TailSubordinate ⇒ TailEventually` given `N_k → ∞` (restrict Gt with `TailEventually.box_mono`; M unchanged), `TailEventually ⇒ TailGolden` (take Y = φⁿ), `TailEventually ⇒ hstrip` (restrict ω). The finite Euler products proved here (`euler_sites_nonzero`, `level_euler_sites_nonzero`) are not this: the docstring says their convergence on Re s > ½ is Deep RH.

**2.6 `MotiveHecke.PhotonSplitZeroAt θ c`** := `NoCommonZeroAt θ ∧ PhotonSplitThreeAt θ c`. Nothing proves it. In my files `HalfChainMotive` takes the first conjunct at θ=½ as a hypothesis (`hM`); the second conjunct is not supplied (see 2.7). `HalfRange` consumes it.

**2.7 `MotiveSpine.PhotonSplitThreeAt θ c`:** θ<β → ∃ ω σ, … ∃ Δ D F, (∀η, F.probe η =O x^{θ+c+ω}) ∧ (principal − signal(sourceCorrection) =O x^{β+c−σ}) ∧ (free =O x^{β+c−σ}). Nothing proves it (same remarks as 2.2: `HalfChainMotive` proves the combined bound on `SourceData_half`, which does not give the split).

**2.8 `PhotonRenorm.RenormalizedTower.LocallyZeroFree T`:** ∀ K ⊆ U, IsCompact K → ∀ᶠ k, ∀ z ∈ K, T.Rreg k z ≠ 0 (U = {Re>½}; `T.Rreg k` → `regularizedL η₀ · E` locally uniformly on U). Nothing proves it. `Hurwitz.hurwitz_ne_zero_local` (hU : IsOpen U) (hUc : IsPreconnected U) (hF) (hFne : ∀ K ⊆ U, IsCompact K → ∀ᶠ k, ∀ z ∈ K, F k z ≠ 0) (hconv) (hz₁ : z₁ ∈ U) (hf₁ : f z₁ ≠ 0) : ∀ z ∈ U, f z ≠ 0 is the direction LocallyZeroFree ⇒ (limit zero-free on U). The converse (limit zero-free ⇒ LocallyZeroFree, by min-modulus on K and uniform convergence) is **[not in Lean]**, so the input is RH-equivalent for η₀ but the equivalence is not stated. `Front.zero_free_below_front` is the quantitative version of the converse.

**2.9 `ProbeOnly.ProbeBoundsAt θ c S hS`:** θ<β → ∃ ω σ, 0<ω ∧ ω<β−θ ∧ 0<σ ∧ ∀ η prim, ∃ J, J =O x^{θ+c+ω} ∧ (J − signal (η.excludePrimes S hS.prime) (sourceCorrection η S) c) =O x^{β+c−σ}.
Nearest in my files: `HalfFill.ProbePairAt θ c ω σ` := ∀ η prim, ∃ J, J =O x^{θ+c+ω} ∧ (J − signal η (fun _ => 1) c) =O x^{β+c−σ}. They differ only in the signal's (mask, correction): (η, 1) versus (η.excludePrimes S, sourceCorrection η S). Not an instance for any S (sourceCorrection ≠ 1). `HalfFill.probePair_of_signal_small` (J := signal) has no analogue for `ProbeBoundsAt` in the tree. `ProbeOnly` is only a contract for 2/3 < θ, so it cannot reach ½ anyway.

**2.10 `TailEventually.TailGolden levels`:** same as `TailEventually` but only for box heights Y = φⁿ. Nothing proves it. Equivalent to `TailEventually` (see 2.5); `TailSubordinate` (mine) is strictly stronger in form.

**2.11–2.14 `WeilParity.WeilCriterion` (`WeilPositive → RiemannHypothesis`), `ArchIntegrable` (∀ test g, Integrable (cosTransform (conv g g) · archWeight)), `EvenSectorPositive`, `OddSectorPositive`.** Nothing in the 30 files. No file here mentions the Weil form, Weil positivity, or the explicit formula. `LeeYangPrimes` is Lee–Yang over the Euler factors, not over the Weil distribution; the only link is the word and the docstring pointer to the thesis' `RHProof/LeeYang.lean`.

**2.15 `RHProof.LPBridge.CKMRVd32`** and **2.16 `RHProof.Transport.throat_identification`**: both are `axiom X : Prop` with no content. Nothing in my files can prove or reduce them without first replacing the axiom by a definition. `JacobiTower.jacobi_throat` mentions "the throat" but is a concrete convergence statement for a Jacobi tower, not the transport identification (positivity preserved in the q→1 limit).

## 3. The 19 leaves and `NoCommonZeroAt (1/2)`

**3.1–3.9 Source margins (9 leaves).** Statements (`sourceExponent a d R q := (17/48)(1/2−17/50) + a + 17/50 − 1 − a·5747/12000 − d·17/50 + d·R + d(a−1/2) + (1/6)(17/50−1/2+q)`); T = 1501/24000 (descA), −2999/48000 (descB), −3/16 (half):
- `balanced_source_margin_*` (δ x R Δ loss ζ d): 0≤δ≤5/6, 0≤x≤1/2, R ≤ `Endpoint.balancedRowCount δ (1/2−x)` + Δ/4 + loss, 0≤ζ, d ≤ 13/16+ζ, 0 ≤ R+δ/2−17/50 ≤ 2 ⇒ `sourceExponent ((1+δ)/2) d R (δ·x) − (T+Δ) ≤ −1/40000 − (51/64)Δ + (13/16)loss + 2ζ`.
- `high_source_margin_*` (δ R q Δ loss ζ d): q ≤ δ/2, R ≤ 1−δ+loss, same ζ,d,slope hyps ⇒ `sourceExponent ((1+δ)/2) d R q − (T+Δ) ≤ −331/16000 − (499/8000)δ − Δ + (13/16)loss + 2ζ`.
- `floor_source_margin_*` (q Δ ζ d): q ≤ 1/100, 0≤ζ, d ≤ 13/16+ζ ⇒ `sourceExponent (51/100) d 1 q − (T+Δ) ≤ −1137/200000 − Δ + 2ζ`.
Nothing in my files proves any of them. **They are false as stated [arith].** Δ, loss and ζ cancel in the worst case, and the gap (LHS − RHS) is 8999/48000 − T minus OpenAI's slack:
  - floor, witness q=1/100, ζ=0, d=13/16 (any Δ): gap = 1999/16000 (descA), 5999/24000 (descB), 17999/48000 (half). OpenAI's own floor lemma is *exactly tight* here (gap 0), so any lowering of T by any amount breaks it.
  - high, witness δ=0, q=0, R=1, loss=0, ζ=0, d=13/16: same three gaps; OpenAI's gap 0 (tight).
  - balanced, witness δ=23/60, x=1/2, R=13306/19815 (= balancedRowCount at y=0), Δ=loss=ζ=0, d=13/16 (hyps checked: R+δ/2−17/50 = 0.5232): gap 3168523/25363200 ≈ 0.12493 (descA), 31697257/126816000 ≈ 0.24995 (descB), 15850633/42272000 ≈ 0.37497 (half); OpenAI's gap there is −1459/126816000 (true, tiny slack).
Nearest in my files: `GoldenEndpoint.golden_certificate` is the same kind of inequality (exponent < −1/10000) proved at σ₀=8741/10000 with *different constants* (−49/3000, 5027/7500, 1277/7500, 8179/10000) and golden α, c_M; `HalfRepair.half_rows_conflict`/`floor_cubic` are the model-level reason (no row length repairs θ < 6/7 at z₀=1/6). Neither proves or refutes the Lean leaves.

**3.10–3.12 `source_gram_power_descA`, `source_gram_power_descB`** (Z δ, 0<Z): `Z^(17/48) * (Z^(499/4000))^(1/6) * (Z^(5747/12000))^δ = Z^(E+(5747/12000)δ)` with E = 1501/12000 (A), −2999/24000 (B). **False for Z ≠ 1 [arith]**: LHS exponent is 17/48+499/24000 = 8999/24000 (OpenAI's), not E. Witness Z=2, δ=0. The `sqrt` companions are proved. `source_gram_power_half` (E=−3/8, `HalfChain/Detector/LowGramScale.lean`) is the same false equality; it is a sorry but is not in the report's leaf list.
**`source_compensated_gram_sqrt_half`** (q Z L δ): 1≤q, 1≤Z, 1≤L, q ≤ Z^(499/4000), L ≤ Z^(11/48), 0≤δ ⇒ sqrt(Gram scale) ≤ sqrt(3q/L)·Z^(−3/16+(5747/24000)δ). **False [arith]**: q=1, L=1, δ=0, Z=2: LHS ≈ 1.9145 > RHS ≈ 1.5210 (Z=10⁶: 17.8 vs 0.13; the same inequality with 8999/48000 holds, checked at Z=2,16,10³,10⁶).
Nothing in my files proves them; `HalfRepair` (Supremum.lean:42 discussion, `central_low_floor`) is the model-level statement of the same wall.

**3.13–3.18 The six ½ Euler leaves.** All six **refuted in Lean** by `HalfEulerWalls` (no diagnostics), each with an `example : False` that feeds the real leaf to the refutation:
| leaf | refutation | point |
|---|---|---|
| `ProbeEuler.unramifiedClosed_second_region_bound_half` (‖U−1‖ ≤ 240Q^{−18149/10000}, x ≥ ½, w ≥ 19/20, z ≥ 33/200) | `unramifiedClosed_second_region_bound_half_false` | Q=10⁴, A=−1, η=0, x=½, w=1, z=1/6; ‖U−1‖ ≥ 1/4 |
| `ProbeEuler.unramifiedClosed_open_region_bound_half` (240Q^{−17/10}, w ≥ 9/10, z ≥ 4/25) | `unramifiedClosed_open_region_bound_half_false` | same point |
| `ProbeEuler.open_region_denominators_half` (1−R, 1−V, 1−D ≠ 0) | `open_region_denominators_half_false` | Q=4, A=1: R=1 |
| `ProbeFiniteProductBounds.marked_bound_half` (‖regionMarked‖ ≤ 16) | `marked_bound_half_false` | Q=4, A=19/20, η=0: 95/4 |
| `PrincipalSlotEstimate.principal_marked_error_bounds_half` | `principal_marked_error_bounds_half_false` | Q=484, A=−1, η=1, s=½ |
| `PrincipalSlotEstimate.region_marked_error_bounds_half` | `region_marked_error_bounds_half_false` | w=1, z=1/6 reduces to the principal one |
True replacements in my files (`HalfEuler`): for `open_region_denominators_half`: `open_region_denominators_band` (hx : 51/100 ≤ x.re); for `marked_bound_half`: `marked_bound_band` (51/100 ≤ x.re, Q ≥ 2^20); residual part of the open-region product: `residualClosed_band_bound` (defect ≤ 20Q^{−51/50}). **No user of any of the three** (`lean_references`). For the two U-bounds there is no true replacement of the same shape even on the band (‖R‖ ≈ Q^{−1/50}, so ∏(1−R)⁻¹ does not converge absolutely; `GlobalRegion.lean` docstring says so). For the two slot errors: `principalSlot_add_one_eq` shows |slot+1| ≈ Q^{3−5Re s}, fine only for Re s > 3/5 (301/500 on the region slot).
`HalfChainMotive.lean` and `HalfChain.lean` docstrings say `riemannHypothesis_half_motive` is "without the Euler-region leaves"; the wiring report lists all six in its cone. Stale docstring (the motive replaced only the contract's Euler clause).

**3.19 `DescentBMotive.noCommonZero_descB : NoCommonZeroAt (30001/48000)`.** Not false. Follows from `NoCommonZeroAt (1/2)`: `NoCommonZeroAt θ := ∀ η prim, ∀ s, θ<s.re → s.re ≤ 2/3 → LFunction η s = 0 → primL η (6s−3) ≠ 0` is monotone in θ. No `NoCommonZeroAt.mono` exists (`lean_local_search` finds only the def and `noCommonZeroAt_of_two_thirds_le`). Its only use is `DescentBMotive.lean:50`. Nothing in my files.

**3.20 Hypothesis `NoCommonZeroAt (1/2)`** (of `HalfChainMotive.riemannHypothesis_half_motive`). Nothing proves it. It is *implied vacuously* by the conclusion of `ForceHalf.hecke_ne_zero_of_probe_at` at θ=½ and of `HalfConnect.hecke_family_ne_zero_of_towers` (GRH for the family on Re s > ½: no zeros with ½ < Re s ≤ 2/3 to test) **[not in Lean]**. So the HalfChainMotive hypothesis is weaker than what the tower and Hilbert–Pólya routes in my files conclude.

## 4. Cross-connections not yet wired

4.1 **`HilbertPolya.signal_isBigO_of_lemmaA` (+ `rpow_isBigO_rpow_of_le`) -> `PhotonSignal.riemannHypothesis_of_eta0_signal`.** Target hypothesis: `∀ ω>0, signal η₀ (fun _ => 1) c =O x^{1/2+c+ω}`. `LemmaA T η₀ c` gives `=O x^{1/2+c}`, which is ≤ the target for every ω>0. So `riemannHypothesis_of_lemmaA`'s input can drop from "every primitive η" to `LemmaA T Hurwitz.η₀ c`, bypassing β and the family contract. Exactly the pattern of `RHTie.riemannHypothesis_of_photonWall` (lines 49–54). Imports: PhotonSignal imports ForceHalf/CMShift/PhotonRenorm, not HilbertPolya: no cycle visible. Related duplication (I did not read `CMTower`): `HilbertPolya.trivial_of_zero_of_re_nonpos` + the hand-rolled closure in `riemannHypothesis_of_lemmaA` appear to repeat `CMTower.riemannHypothesis_of_zeta_ne_zero` (hypothesis `∀ s, ½ < s.re → riemannZeta s ≠ 0` per the wiring report), which `HalfChain`, `HalfConnect`, `Hurwitz` and `HalfRange` all use.

4.2 **`HalfConnect.SignalTower.signal_isBigO` -> `PhotonSignal.LFunction_ne_zero_of_signal_small` / `riemannHypothesis_of_eta0_signal`.** `riemannHypothesis_of_towers`/`hecke_family_ne_zero_of_towers` need `tower η` and `hwin` for *every* primitive η. A per-character version (`T : SignalTower χ`, window bound ⇒ `LFunction χ ρ ≠ 0` on Re ρ > ½) and an η₀-only RH theorem follow from those two lemmas; `RHTie` does it only for `SignalTower.ofPhoton P`. A general `SignalTower η₀` (not photon-built) has no RH theorem.

4.3 **`LeeYangPrimes.TailSubordinate` -> `TailEventually.TailEventually` -> `TailGolden`, `PhotonContinuation` `hstrip`.** Missing lemma `tailEventually_of_subordinate (hN : N_k → ∞) : TailSubordinate levels → TailEventually levels` (restriction by `TailEventually.box_mono`), and the trivial `TailEventually → TailGolden`. Then `riemannHypothesis_of_tailSubordinate` is a corollary of `riemannHypothesis_of_tailEventually`, and `TailGolden`'s three open forms sit in one strength order. For the constructed levels (`PhotonLevelCM.photonLevels`, `N_k = k+1`) the weakest open clause is `hstrip` (ω ≤ 17999/48000), which `PhotonContinuation.riemannHypothesis_of_photonLevels_strip_only` takes raw.

4.4 **`MotiveHecke.NoCommonZeroAt` monotone -> `DescentBMotive.noCommonZero_descB`.** Add `NoCommonZeroAt.mono (θ ≤ θ')`; give `uniformCommonProbeMotive_of_chosen_descB` (and `beta_le_descB`, and their callers in the ½ chain) the hypothesis `NoCommonZeroAt (30001/48000)`, supplied from `hM : NoCommonZeroAt (1/2)` in `HalfChainMotive`. Removes one leaf (19 -> 18); `HalfChain.riemannHypothesis_half` (strict, no `hM`) would then need the hypothesis too.

4.5 **`HalfRange.PhotonSplitZeroRange` <- `∃ c, PhotonSplitZeroAt (1/2) c`** (monotonicity in θ, 2.3). Missing `PhotonSplitThreeAt`/`PhotonSplitZeroAt` mono lemmas; shows the range input is a weakening of the ½ input.

4.6 **`LowContour.unramifiedProduct_continues_low_z` (no users) <- `MotiveHecke.primL`/`PrimData.entire`.** Its hypothesis `LowContour.MotiveContinuation S η u x` (∃ M analytic on Re z > 7/40 with M z = motiveProduct S η u x z for Re z > 27/80) is dischargeable by Hecke's continuation, now proved in `MotiveHecke` (`primL η (6x+6z−4)` times a finite Euler polynomial over primes dividing u, in S, or exceptional; `MotiveHecke.motiveL`/`motiveContinuation` are the u = principal, z = 1/6 case with w = 6s−3). `LowContour`'s docstring ("classical, not formalized") predates it. The step-B file `DescentBGlobalCont` already builds `motiveL · resProduct`; the ½ analogue needs `HalfEuler.residualClosed_band_bound` (Re x ≥ 51/100, Re z ≥ 4/25: Re(x+z) = 0.67 > 2/3).

4.7 **`HalfEuler.open_region_denominators_band`, `marked_bound_band`, `residualClosed_band_bound` -> leaves `open_region_denominators_half`, `marked_bound_half`** (consumers: `GlobalHolomorphic.lean`, `FiniteProductX.lean`, `FiniteProductBounds.local_norm_bound_half`, `GlobalCorrection.idealClosedCorrection_bound_half`, `PrimeRows/Product.unramifiedFactor_defect_half`). They would connect if those consumers take `hx : 51/100 ≤ x.re` and their callers pass lines `l ≥ betaLine + 8e` (`HalfLinesBeta.betaLine`, `HalfLinesRows.first_x_integral_eq_line` already accepts any `β + 8e ≤ l`). Unverified: whether every caller can be given lines ≥ 51/100; `agent_half_euler.md` says the chain's lines currently give only > ½ + e. Does not touch the two U-bounds or the two slot errors.

4.8 **`JoinUp.probe_joined` -> `ContractSpine.sourcePhotonPrincipal` + `sourceFree`.** The right side has the shape of the high split (`photonPrincipal` + `rowIntegral` over u ≠ principal), but `probe_joined` fixes `P : Fin 0 → PrimeIdeal`; ContractSpine's sums run over slot pools `∀ j, sourcePools F Z j` with weights ∏ w. Generalizing `Fin 0` to the slot index and weighting would tie `GramPhotonSplit.inner_eq_photon_add_cusp` (low) to clauses 3–4 of `PhotonSplitAt`/`PhotonSplitThreeAt`; `GramPhotonSplit.low_exponent_of_split` would then give the low clause given the four Gram bounds, and `HalfRepair.photon_split_floor` says that cannot reach θ < 6/7 in the model.

4.9 **`Front.zero_free_below_front` / `FrontStrip.strip_zero_free` <-> `PhotonRenorm.RenormalizedTower.LocallyZeroFree`, `PhotonLightUp.riemannHypothesis_of_levels_zeroFree`.** Same circular direction as 2.8: with `Hurwitz.hurwitz_ne_zero_local` (levels zero-free ⇒ limit zero-free) the pair would state `LocallyZeroFree ⇔ L(η₀)·E zero-free on U` (needs the photon rate, `PhotonFrontAny`, not mine). Clarifies that these inputs are RH-equivalent; no progress toward them.

4.10 **`PhotonSignal`/`HalfConnect` GRH conclusion -> `NoCommonZeroAt (1/2)`** (3.20): trivial vacuity lemma linking the tower/Hilbert–Pólya routes to the HalfChainMotive hypothesis.

## Appendix: reproducibility of the [arith] claims
Scripts (scratchpad): `mc2.py` (floor/high/balanced gaps for T ∈ {descA, descB, half, OpenAI}), `exact_pts.py` (exact witnesses), `gram.py` (gram_sqrt_half at Z=2,16,10³,10⁶).
Transcriptions: `sourceExponent` from `Detector/CentralExponent.lean`, `balancedRowCount` from `Endpoint.lean`. Sanity: with T = 8999/48000 (OpenAI) every gap is ≤ 0 (floor 0, high 0, balanced ≈ −1.15·10⁻⁵ at the sup found on a 100×50 grid), consistent with OpenAI's lemmas being proved. A Lean refutation in the style of `HalfEulerWalls` (`example : False` against each leaf, `norm_num` at the witnesses above) is the way to make these machine-checked.
