# alpo_links: where the outside tree gets its square-root bound (read-only trace, 2026-11-20)

Static reading only: `grep`, `sed -n`, Read over `.lake/alpo/x/lean/src` (the alpo.ge tree). Nothing of theirs was built, imported
or run. The one script run was our own `scratch/cone.py` over their import lines. Paths below are relative to that `src/`.
Every statement quoted is copied from the file named. Their docstrings were not used; only the Lean.

## 0. Correction to the starting assumption

The main path does **not** go through `zero_free_of_Chebyshev_growth` (`Formalism/SharpRestriction/RamificationFrobenius/
TotientGaloisClasses/Landau.lean:538`). Its only call site is `level_of_tiedAll` (`…/TotientGaloisClasses/TopWin.lean:126`), and
nothing in the tree calls `level_of_tiedAll` or `zeroFreeOn_of_tiedAll` (grep: only `TopWin.lean` names them). `Landau.lean` is in
`Main`'s import cone (through `TopDefs.lean:3`), but its theorem is unused there. The main path uses the **windowed** Landau lemma
`Level.FormB` instead: the bound is needed only on windows `[Y, Y^{3/2}]`, not for every large `y`.

## 1. The chain, top down, to the first bound of shape `Gm y ≤ y^θ`

| # | theorem (file:line) | statement / how it is proved |
|---|---|---|
| 1 | `riemannHypothesis` (`Main.lean:4`) | `theorem riemannHypothesis : RiemannHypothesis := rhOfAll` |
| 2 | `rhOfAll` (`Supplements/Kernels/MainTheorems.lean:9`) | `theorem rhOfAll : RiemannHypothesis := Formalism.VW.rh_of_every allChi`; `allChi : UpperTheory.EveryCharacter := UpperTheory.FinalTheorems.everyCharacter` (`:7`) |
| 3 | `Formalism.VW.rh_of_every` (`Formalism/GammaFactorNonvanishing/CritLine.lean:29`) | `(h : UpperTheory.EveryCharacter) : RiemannHypothesis`, by `h 1 (1 : DirichletCharacter ℂ 1)`, `LFunction_modOne_eq`, `rh_of_right` |
| 4 | `UpperTheory.EveryCharacter` (`Development/AutomorphicArithmetic/CharacterBoxes/EveryCharacter.lean:13`) | `∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0` (Mathlib objects) |
| 5 | `everyCharacter`, `everyCharacter_of_row` (`…/CharacterBoxes/MainConclusion.lean:10`, `:7`) | `everyCharacter_of_row UpperTheory.Gal.Int.galoisLocalGlobalStrong_recParameter`; `_of_row h := every_character_of_literature_of_vWin ⟨h, UpperTheory.Zero.LLC.recTExists, h⟩ (UpperTheory.One.vwin_of_row h)` |
| 6 | `every_character_of_literature_of_vWin` (`…/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:810`) | `(O : OpenLiteratureStatements) (hV : UpperTheory.Top.VWin) : UpperTheory.EveryCharacter := every_character_of_theta_integrals_local_matching …` (`O` has three fields, `:214`, all filled by proved terms in 5) |
| 7 | `every_character_of_theta_integrals_local_matching` (`…/ThirdPlaceSeries/SiegelEisensteinSecondTermHypotheses.lean:69`) | `(P …) (F …) (hA …) (hM …) (hX …) (hL …) (hV : VWin) : UpperTheory.EveryCharacter := every_character_of_green_v_win (green_of_regular P.greenRegularCharacters) hV (nonempty_hyps_definite_side_of_closed_bound P F hA hM hX hL …)` |
| 8 | `every_character_of_green_v_win`, `zero_free_all_of_green_v_win` (`…/ThirdPlaceSeries/TopPlug.lean:16`, `:12`) | `(hG : GlobalTheory.GLq.Green) (hV : UpperTheory.Top.VWin) (h : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) : Formalism.HC.ZeroFreeAll := h.elim fun h => zeroFreeAll_of_topG (la := 3 / 2) (by norm_num) (forall_goal_of_shape_of_hyps _ _ _ _ (shape_closed_link_n_of_green hG) trivial trivial h) fun ψ => supplyChi ψ (hV ψ)`; then `imprimitive` gives `EveryCharacter` |
| 9 | `zeroFreeAll_of_topG` (`…/CharacterBoxes/ZeroFreeAllOfTopG.lean:26`) | `theorem zeroFreeAll_of_topG {la : ℝ} (hla : 1 < la) (h : TopG) (hS : ∀ ψ : PChar, HostExW la (GChi ψ).req) : ZeroFreeAll`, by `zeroFreeOn_of_tiedWin_cyc … (fun ψ _ => level_gm_le_on_family_scales _) (fun ψ _ => formB _) …` |
| 10 | `zeroFreeOn_of_tiedWin_cyc` → `level_of_tiedWin` (`…/TotientGaloisClasses/TopWin.lean:90`, `:68`) | `level_of_tiedWin {Λ : Level} {la : ℝ} (h112 : ChebyshevInequalityOnWindows @core @Tied Λ) (hB : Λ.FormBAt la) (h : ChebyshevInequalityAtWindowScale @core @Tied la Λ) : Λ.ZeroFreeLevel` (chooses `θ = 1/2 + min(Re s − 1/2, 1/2)/2` and `ε` with `(eD+eL+7)ε ≤` half the gap, `exists_small_eps`, `:59`) |
| 11 | **`level_gm_le_on_family_scales`** (`Development/AutomorphicArithmetic/PrimitiveCosets/LevelGmLeOnFamilyScales.lean:28`) | `theorem level_gm_le_on_family_scales (Λ : Level) : ChebyshevInequalityOnWindows (Fam := FamP) (fun Fm => Fm.toFamCore) (fun Fm => ChainTied Fm) Λ`, where (`TopWin.lean:26`) `def ChebyshevInequalityOnWindows (Λ : Level) : Prop := ∀ (eD eL eps : ℝ), 0 < eps → ∀ Fm : Fam eps, EFamC Λ (core Fm) → ChebyshevInequalityOnFamilyWindows @core @Tied Fm eD eL → ∃ x1 : ℝ, ∀ x ≥ x1, x ∈ (core Fm).Win → Λ.Gm x ≤ x ^ ((1 : ℝ) / 2 + (eD + eL + 7) * eps)`. This is the first statement of the shape `Gm ≤ x^θ`. Proved by `windowInequality_of_artinInputs (fun Fm => tiedCore_of_chainTied Fm) Λ` |
| 12 | `windowInequality_of_artinInputs` (`…/PrimitiveCosets/WindowInequalityOfArtinInputs.lean:17`) | turns each `Tied` datum into `FamCoreConstantBounds` (`:11`: `∃ i, CoreAtH …`) and applies `core_gm` |
| 13 | **`core_gm`** (`…/PrimitiveCosets/CoreGm.lean:12`) | `∀ (Λ : Level) (eD eL K cHH eK C eps : ℝ), 0 < eps → ∃ x1 : ℝ, ∀ x ≥ x1, ∀ (φ : Frame) (H : HostAx φ) (TT : Finset φ.A), EAtH Λ H.toHostRaw TT x eps C → CoreAtH H.toHostRaw TT eD eL K cHH eK eps x → Λ.Gm x ≤ x ^ ((1 : ℝ) / 2 + (eD + eL + 7) * eps)`. The pointwise form, one `x`, one host. Proof: `ch_core` + `ch_top` + `gmA_eq` + `sigA_le` (below) |
| 14 | `Deduction.ch_core` (`…/DedekindLFunctions/LandauTheorems/ChCore.lean:343`) | `… HostFactsS D S → 0 < b → 0 ≤ aE → 0 < k → (m : ℝ) ≤ x ^ ((1 : ℝ) / 2 + ε / 2) → x * m ≤ k → SizesA … → ThinScales … → CostWindows … → RestSize ε x (Fintype.card H) TT.card T2.card m b k aE → (∀ s ∈ T2, s ∈ A0) → CharsA ell A0 Kp TT c M Ko CE ε x → (∀ u ∈ A0, gapA D N ell TT a w u ≤ x ^ (C * ε) * errorBracketSizeWindows x ε (Fintype.card H) TT.card T2.card m b k aE) → GmA D ell Kp c x ≤ x ^ ((1 : ℝ) / 2 + (C + 3) * ε) + SigA D ell A0 Kp x`. Ends with `proposition_size_bound` (`:441`) |
| 15 | `Deduction.ch_top` (`…/LandauTheorems/ChTop.lean:37`) | `(h1 : IdentU …) (h2 : SizeData₂ Dd C Xpp) (h3 : ErrWindows Dd C Xpp eK K) (h4 : BNBoundsU Dd T2) (h5 : LargeX …) (u : U0) : gapA D N ell TT a w (tr u) ≤ Dd.x ^ (CErr C * Dd.ε) * errorBracketSizeWindows Dd.x Dd.ε (Fintype.card H) TT.card T2.card m Dd.b Dd.k Dd.a`, where `gapA = Σ_{t∈TT} Σ_{j<m} (ASK − Re MAIN)` (`SplitInertia.lean:50`). Proof: `ASK − Main ≤ ErrX5at` from `each_unit_bound_statement` (`Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:175`) and `errX5at_le` |
| 16 | `proposition_size_bound : GrowthSizeBound` (`Formalism/SizeWindowBrackets/ChainSlopeWindows/LipschitzWeightAndMinimum.lean:507`; def `GrowthSizeBound`, `GrowthBoundGivesRiemannHypothesis.lean:119`) | `∀ … SizeWindows C ε x n nT nT2 m b k aE Err → nT · m · b · ((nT2/n)/2) · (Gx − 4 x^{1/2+ε}) ≤ Err + 2 nT m b / x → Gx ≤ x^{1/2+(C+3)ε}` |

`gmA_eq` (`…/PrimitiveCosets/GmAEq.lean:61`) proves `GmA (arith H) ell (keptA Λ H) (3o+1)⁻¹ y = Λ.Gm y`, and `Λ.Gm` is
(`…/TotientGaloisClasses/ExplicitFormulaErrorOfHostConditions.lean:38`) `Formalism.Gz y + ∑ ψ ∈ Λ.Nt, Λ.wt ψ * (An.gChi ψ.χ y).re`,
with `Gz x = Σ_{n≤x} Λ(n)(x/n − 1) − x log x + (1+γ)x` (`Formalism/StatementOC.lean:11,13`) and `gChi` built from Mathlib's
`LFunction` and `deriv … 1` (`Analytic.lean:23`). So the bounded quantity really is the Mathlib-level Riesz sum at the level.

The windowed Landau step: `UpperTheory.Comparison₂.formB : ∀ Λ : Level, Λ.FormB` (`…/PrimitiveCosets/Imports.lean:8`), proved by
`Deduction.zeroFree_of_rpow_window` (`…/LandauTheorems/ZeroFreeOfRpowWindow.lean:11`) and `lemmaL`; `FormBAt la` (`Window.lean:30`) is
`∀ θ, 0 < θ → θ < 1 → HasWindows {x | Λ.Gm x ≤ x ^ θ} la → Λ.ZeroFreeAbove θ`. Proved, not assumed. Not read: `lemmaL`'s proof.

## 2. Hypotheses of `core_gm` and where each comes from

`core_gm` takes two hypotheses at the point `x`: `EAtH Λ H TT x eps C` and `CoreAtH H TT eD eL K cHH eK eps x`. Nothing is carried
up to `Main`: every input is a proved term; the open-looking ones are discharged as follows.

**(a) `EAtH`** (`ExplicitFormulaErrorOfHostConditions.lean:144`): `o_eq`, `kept : H.KeptInXp Λ.KEPT`, `ps`, `shares : φ.Shares TT
(x ^ (-1 + eps))`, `bdG : H.BoundedCharsPointwise Λ.KEPT x eps`, `bdL` (log-derivative at 1 ≤ C log x). The load-bearing one is
`bdG` (`Analytic.lean:154`):

> `def BoundedCharsPointwise (S : Finset PChar) (x eps : ℝ) : Prop := ∀ θ ∈ H.Bounded S, ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), H.IsPrimOf θ χ → ‖An.gChi χ x‖ ≤ x ^ ((1 : ℝ) / 2 + eps)`

a square-root bound for the host's characters that are **not** in the level (`Bounded`, `Analytic.lean:136`). It enters `core_gm`
through `sigA_le` (`SigALe.lean:38`: `SigA … ≤ 4 * Λ.o * x ^ (1/2 + eps)`). Its source on the main path:
`EAtH` is the first half of the requirement `GChi ψ` (`CharacterBoxes/Supply.lean:42`: `EAtH (Level.cyc ψ) H.toHostRaw TT s.x s.eps 4 ∧
VVle H.E t (Real.sqrt s.b)`), supplied for every scale by `supplyChi : ∀ ψ, VWinAt ψ 401 → HostExW (3/2) (GChi ψ).req`
(`SupplyChi.lean:8`) → `supplyOfAdm` (`HostOfField.lean:17`) → `supplyOfAdmOf` (`ShortNorms/supplyOfAdmOf.lean:13`), where
`bdG` is `boundedTw` (`CharacterBoxes/BoundedTw.lean:45`, used at `supplyOfAdmOf.lean:125`). `boundedTw` shows every bounded
character is a twist `ξ · (·|q)^i (·|d)^j`, `(i,j) ≠ (0,0)`, `ξ` mod `ψ.N`, of the auxiliary primes `q, d`, and takes the bound from
`PairGood.bounds` (`CharacterBoxes/PairGood.lean:18`):

> `bounds : ∀ (ξ : DirichletCharacter ℂ M) (i j : Fin 2), (i ≠ 0 ∨ j ≠ 0) → ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), An.Induces χ (tw (fun a => ξ (a : ZMod M)) q d i j) (2 * M * q * d) → ∀ y : ℝ, Y ≤ y → y ≤ X → ‖An.gChi χ y‖ ≤ y ^ ((1 : ℝ) / 2 + eps / 2) ∧ ‖An.logDerivativeAtOne χ‖ ≤ 4 * Real.log y`

`PairEx` (`PairGood.lean:28`: for every `M`, eventually in `Y` there are `q, d` with `PairGood M eps Y (Y ^ A) q d`) is a proved
theorem, `QH.pairEx` (`MeanSquareBounds/pairEx.lean:112`), passed in at `supplyOfAdmOf.lean:29` (`winPairs … hV QH.pairEx`). It rests on
`pair_exists` (`PairExists.lean:9`) ← `pair_share` (`PairShare.lean:26`): for a `(1 − η)` share of the primes `q ≡ 3 (8)` with
`log q ∈ (z/2, z]`, `z = Y^{ε/5}`, and then of the `d ≡ 7 (16)`, every twist satisfies `Box` (`PrimeSetTwoBounds.lean:35`):
`GoodC Q ψ ∧ ‖logDerivLAtOne ψ‖ ≤ C log Y ∧ ∀ y ∈ [Y, X], ‖Gchi ψ y‖ ≤ y^{1/2+τ}`, `GoodC` including `ZeroFreeBox Q ψ`. The tool is
a mean square over `q` (`MeanSq`, `PrimeSetTwoBounds.lean:26`: `∑ q ∈ P, ‖S Z y q κ‖ ^ 2 ≤ C * y * Real.log y * P.card`). Note the
sizes: `log q ≈ Y^{ε/5}` while `y ≤ Y^A`, so `y` is a power of `log q`: a square-root bound for almost all quadratic twists of
enormous conductor in a polylogarithmic range. That is a plausible unconditional statement (large sieve for real characters plus a
zero-density box near `Re s = 1`), not RH-strength for any fixed character. Not read: `stage1`, `stage2`, `kappa4`, `MeanSq`'s proof.
Cone: `pairEx` reaches 293 of their modules.

**(b) `CoreAtH`**, from `ChainTied` (`Formalism/SharpRestriction/GlobalSchurBounds/TieGlobal.lean:97`) by `tiedCore_of_chainTied`
(`LevelGmLeOnFamilyScales.lean:13`). `ChainTied Fm eD eL K cHH eK CL x` is an existential over a `Data` record `Dd`
(`Formalism/RankGapBounds/MeanBoundSecondForm.lean:37`: about forty real fields `x ε a b b' k L La B0 Nc … ASK IO HH …`) with:
`TieGlobal`, `TieLocal` (each field equal to a quantity of the family's objects `Fm.D x (pt u0)`: ranks, slopes `mu`, `muMax`,
heights `h`, `div.RR.muDual`, …), `TieArith`, `Ident` (`Dd.ASK u0 = ∑ t ∈ TT, ∑ j : Fin m, ASK D N (a t) t (w u0 j)`, with
`ASK` the inert-prime count of `FirstPrimeNeSecondPrime.lean:84`), `SizeData₂ Dd C Xpp` (`SChain.lean:17`: `HidaSetting ∧ DIV ∧
EComp5 ∧ HComp ∧ Count5 ∧ Slopes ∧ QuotientSlopeBoundsWith ∧ LossBounds ∧ SlopeIneq ∧ HHBound ∧ FParams`), `ErrWindows`,
`BNBounds`, `GrowthInequalityRemainingHyps`, `CostWindows`, `RestSize`. The arithmetic content is `DIV` (`MeanBoundSecondForm.lean`,
after `:100`): a slope/height inequality `muCC + h − Fo ≤ Σ_t (m (ph(aT) − aT logOm) − aT log T) + …`, i.e. the auxiliary
section's height against its vanishing at the inert places, summed over `m` orders.

Where `ChainTied` comes from: `FamilyClassConnected` (`CharacterBoxes/DivinNOfHypV.lean:13`): `∃ eD eL ε₁, 0 < ε₁ ∧ ∀ eps, 0 < eps →
eps < ε₁ → ∃ Fm : FamP eps, ℰ Fm ∧ ∃ K cHH eK CL x0, ∀ x ≥ x0, x ∈ Fm.Win → ChainTied Fm eD eL K cHH eK CL x`, asked of every class
by `TopG` (`ZeroFreeAllOfTopG.lean:12`):

> `def TopG : Prop := ∀ (la : ℝ) (G : FReq), 1 < la → HostExW la G.req → (∀ {eps : ℝ} (Fm : FamP eps), G.cls la Fm → HypV Fm.toFamCore) → FamilyClassConnected (G.cls la)`

`TopG` is a hypothesis of `zeroFreeAll_of_topG`, discharged on the main path by `forall_goal_of_shape_of_hyps _ _ _ _
(shape_closed_link_n_of_green hG) trivial trivial h` (`TopPlug.lean:15`): `UpperTheory.Top.shape_closed_link_n_of_green : Green →
TopShapeAlt True True (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) UpperTheory.Top.TopG` (`ThirdPlaceSeries/TopShape.lean:33`) applied
to `h : HypsAlt …` (`ThirdPlaceSeries/Hyps.lean:22`, a `Type 1` structure of about 60 fields), whose nonemptiness is
`nonempty_hyps_definite_side_of_closed_bound` (`SiegelEisensteinSecondTermHypotheses.lean`, before `:69`) from the theta-lift inputs.
`HypV` (`DivinNOfHypV.lean:10`) is the Ш-length bound `VVle E t (√b)`; it comes from the class (`hypV_of_cls`,
`ZeroFreeAllOfTopG.lean:16`), i.e. from `VWin` through `supplyChi`. `VWin` itself is proved: `vwin_of_row`
(`…/DenseThresholdCases/VwinOfRow.lean:4`) from `Row0b` (`…/TypeConditions/WeightsConjBis.lean:69`: Galois representations for
regular algebraic polarized cuspidal `π` over CM fields), proved by `galoisRepresentations_of_thetaLift UpperTheory.TP.K.tLiftK`
(`…/IntegralStructures/RowSrc.lean:6`).

**The trail stops here.** I did not follow `TopShape.lean:33`'s proof (its cone is 16,991 modules, 155 MB) or the
`HypsAlt` construction, i.e. where the families' `Data` are built and `DIV`, `Slopes`, `Count`, … are proved for them. That proof
is where the RH-strength inequality `ASK − MAIN ≤ Err` actually lives; everything below it (items 11–16 and (a)) is a
conditional engine plus a plausible averaged lemma.

## 3. Where the 1/2 enters

Not from the Ш lengths and not from the theta lifts directly: it is the **balance of a Stepanov-type parameter count**, in
`proposition_size_bound` (`LipschitzWeightAndMinimum.lean:507`), with the multiplicity fixed at `≈ √x` by the rank choice.

- The multiplicity is `m = R.m`, the number of indices `j : Fin m` in `ASK`/`MAIN` and in `Dd.w`, the number of lifts or vanishing
  orders. `RankVal` (`Development/AbelianVarietyTheory/Definitions/GlobalTwisting/PairRowIffQdRows.lean:28`) fixes it:
  `Real.sqrt (s.x * s.delta1) ≤ (R.m : ℝ) ∧ (R.m : ℝ) ≤ 2 * Real.sqrt (s.x * s.delta1)`, with `delta1 = x^{−ε/8}`
  (`Formalism/LocalRingCardinality/DataParams₂.lean:45`); also `n ≈ x^{2+8ε}` (frame order), `k ≈ x^{9/2+10ε}`. The size window
  repeats it: `SizeWindows` (`GrowthBoundGivesRiemannHypothesis.lean:109`) has `x ^ (1/2 − ε) ≤ m ∧ m ≤ x ^ (1/2 + ε/2)`,
  `x m ≤ k ≤ n² x^{1/2−ε}`, `aE ≤ 2 x b`.
- The error (`errorBracketSizeWindows`, `Formalism/SizeWindowBrackets/ErrorFormsWeakWindowsFalse.lean:133`):
  `nT · aE · (1 + m²/k) + m · ((2n) · m · b · x^ε + nT2 · k · b · x^ε / (n · (n · x^{−ε})))`.
- Proof summary: the hypothesis `nT·m·b·(nT2/n)/2·(Gx − 4x^{1/2+ε}) ≤ Err + 2nT m b/x` is divided by `nT·m·b`. The four error
  pieces (`SZ.T1`–`SZ.T4`, same file lines 17–115) are each `≤ x^{1/2+13ε/8}·nT m b`: `nT aE/(nT m b) ≤ 2x/m ≤ 2x^{1/2+ε}` (the
  cost of the size `a ≈ x b`, falling with more multiplicity); `m · 2n m b/(nT m b) = 2nm/nT ≤ 4 x^{ε/8} m ≤ 4x^{1/2+…}` (the cost of
  the multiplicity itself); the `m²/k` and `k` pieces are kept under `√x` by `x m ≤ k ≤ n² x^{1/2−ε}`. Hence
  `Gx ≤ x^{1/2+(C+3)ε}`. The exponent is `min_m (x/m + m) = √x`, exactly Stepanov's balance; the `4x^{1/2+ε}` on the left is the
  twisted characters' term from 2(a). So given `ASK − MAIN ≤ Err` with this `Err`, the square root is elementary algebra (this is
  the piece already lifted into our `stepanov_windows/StepanovWindows.lean`).
- The `√` in `VWin` (`VVle E ⌊x^Ct⌋ √(exp(x^ε))`, `CharacterBoxes/ExistsPageN.lean:44`) is not this square root. In the one use read,
  `divinN_of_hypV` (`DivinNOfHypV.lean:117`, used by `DesWin.lean` on the main path), it is weakened to `b` at once
  (`hle.trans (Real.sqrt_le_self_iff.2 (Or.inr hb))`, `:128`) and feeds `DIVinN` (the `DIV` budget), not the exponent. Other
  uses of `Real.sqrt L.sc.b` exist (e.g. `DivisorProofs/LogKappaLengthBounds.lean:64`, `FlagMeasures/TcritLowOfDsig.lean:31`); not read.

## 4. Vacuity and weakness checks

Checked, nothing found:
- The top statement is Mathlib's `RiemannHypothesis`; `EveryCharacter` uses Mathlib's `DirichletCharacter.LFunction`; `rh_of_every`
  is a short real proof (item 3).
- `Level.ZeroFreeAbove θ := ∀ ψ ∈ Λ.KEPT, ψ.ZeroFreeAbove θ` (`ExplicitFormulaErrorOfHostConditions.lean:24`) could be vacuous for
  an empty `KEPT`, but the main path uses `Level.cyc ψ` (`:121`, the image of `zpowers ψ.χ`) and proves `ψ ∈ (Level.cyc ψ).KEPT`
  (`mem_cyc`, `:123`). `KSet` has `one_mem`. `ZeroFreeAll := ZeroFreeOn fun _ => True` ranges over every `PChar` (primitive
  characters, `PrimePairSizeCondition.lean:7`).
- `θ` range: `FormBAt` needs `0 < θ < 1`; `level_of_tiedWin` uses `θ = 1/2 + min(Re s − 1/2, 1/2)/2 ∈ (1/2, 3/4]`, then
  `Re s > θ`. Covers every `s` with `Re s > 1/2`.
- Windows: `HasWindows S la` (`Window.lean:7`) is `∀ y, ∃ Y ≥ y, [Y, Y^la] ⊆ S`; the class requires `(core Fm).Windows la`, and
  `winPairs` (`CharacterBoxes/WinPairs.lean:5`) supplies windows `[Z, Z^{3/2}]`, matching `la = 3/2`.
- `gmA_eq` ties the abstract `GmA` to `Λ.Gm`; `arithOf H = cftData H.q H.d (recOf H)` (`TieGlobal.lean`) takes the Frobenius data
  from the host's Artin map on `(ZMod condN)ˣ`, so here (unlike `GrowthInequalityDataExists` in `stepanov_windows`) the Frobenius
  is tied to actual primes.
- `Gm`'s `wt` (`:36`) is `1` at the exceptional character, else `(3o + 1)⁻¹`; no hidden sign.

Not checked (reasons): whether the families' objects `Fm.D x i` (structures `D7` with `div`, `fm`, `mem` fields) are genuine
geometric objects or free data whose stated properties are themselves hypotheses filled downstream (the 17k-module `TopShape`
proof); whether `HypsAlt`'s fields are satisfiable in substance or only by degenerate choices; `lemmaL`'s proof (windowed Landau with
any `la > 1` is a nonstandard form of Landau's theorem and deserves its own reading). Since every link is a proof term and the
final type is Mathlib's, vacuity of an intermediate definition cannot make the chain unsound if it compiles; it can only move the
real content elsewhere.

One weakness of the task's premise, not of their chain: their engine as wired (`TopG` + `HostExW` ⇒ `ZeroFreeAll`) is conditional
on `TopG`, which is the whole RH-strength claim (existence of Stepanov data with `ASK − MAIN ≤ Err` at `m ≈ √x`). The square-root
bound for the auxiliary twists (2a) is not where RH is decided.

## 5. How self-contained the crux is (import cones, `scratch/cone.py`)

| module | holds | their modules reached |
|---|---|---|
| `Formalism.SizeWindowBrackets.ChainSlopeWindows.LipschitzWeightAndMinimum` | `proposition_size_bound` (the 1/2) | 41 |
| `…TotientGaloisClasses.Landau` | `zero_free_of_Chebyshev_growth` (unused on the path) | 27 |
| `…LandauTheorems.ZeroFreeOfRpowWindow` | windowed Landau `zeroFree_of_rpow_window` | 30 |
| `…PrimitiveCosets.Imports` | `formB` | 132 |
| `…LandauTheorems.ChTop` / `ChCore` | `ch_top` / `ch_core` | 54 / 55 |
| `…PrimitiveCosets.CoreGm` | `core_gm` | 115 |
| `…PrimitiveCosets.LevelGmLeOnFamilyScales` | `level_gm_le_on_family_scales` | 407 |
| `…MeanSquareBounds.PairExists` / `pairEx` | twists' square-root bound | 268 / 293 |
| `…CharacterBoxes.ZeroFreeAllOfTopG` | `TopG` + hosts ⇒ `ZeroFreeAll` | 754 |
| `…CharacterBoxes.SupplyChi` | `VWinAt` ⇒ hosts with `GChi` | 1,330 |
| `…ThirdPlaceSeries.TopShape` | `Green` ⇒ (`HypsAlt` ⇒ `TopG`) | 16,991 (155 MB) |
| `…CharacterBoxes.MainConclusion` / `Main` | the top | 175,174 / 175,187 (all) |

All roots external to the tree are `Mathlib` (plus `Lean`, `Batteries` at the top). Import list of the crux file
`LipschitzWeightAndMinimum.lean`: `Formalism.SizeWindowBrackets.GrowthBoundGivesRiemannHypothesis`,
`Formalism.SizeWindowBrackets.ChainSlopeWindows.RiemannHypothesisOfPowerBound`,
`Formalism.SizeWindowBrackets.ChainSlopeWindows.StronglyIrreducible`, `Formalism.ThickAverageLoss.ThickAverageProofs.Balance`,
`Formalism.ThickAverageLoss.ThickAverageProofs.ThickAverage`, `Formalism.ZetaNonvanishing.GzLipschitz`,
`Mathlib.NumberTheory.Chebyshev`. Import list of `CoreGm.lean`: `PrimitiveCosets.{CoreAtH, charsA, GmAEq, SigALe, hostFactsS}`,
`DedekindLFunctions.LandauTheorems.{ChTop, ChCore}`.

So the conditional engine down to `Gm ≤ x^{1/2+…}` (items 11–16, `formB`, `pairEx`) is small, a few hundred modules; the
statement that makes it unconditional, `TopG`, is the 17k-module theta-lift side, unread.

## Not read

The proofs of `TopShape.lean:33`, `HypsAlt`'s construction, `lemmaL`, `each_unit_bound_statement`'s inputs (`Ga_bound5`,
`weighted_mean_lower_bound_le`), `CharacterBalanceMoves.core`/`one_char`, `stage1`/`stage2`/`kappa4`, `tLiftK`,
`vwin_of_row`'s `automorphic_window_of_inputs`. Line numbers are as printed by `grep -n`/`sed -n` on the extracted tree.
