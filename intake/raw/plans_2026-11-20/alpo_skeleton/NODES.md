# alpo_skeleton: the outside tree's chain on our objects, with a fill pass from our record (2026-11-20)

`Skeleton.lean` (namespace `RH.AlpoSkeleton`) is the alpo.ge tree's chain from Mathlib's `RiemannHypothesis` down to the
first statement no proof in our repository covers. It uses Mathlib's objects and ours (`RH.GzDoor.Gz`, `RH.AlpoClose.EveryCharacter`,
`RH.StepanovWindows.SizeWindows`, `RH.FamilyDoor.Gm`). The outside tree (`.lake/alpo/x/lean/src`, cited below as file:line)
was read as text only; its file:line references say what each node is. The fills come from our repository.

Build (repository root): `sh intake/raw/plans_2026-11-20/alpo_skeleton/build.sh` (Skeleton only, 5–7 s) or `... build.sh deps`
(first compiles UpperLandau, FamilyDoor, FamilyUpper, StepanovWindows into `.lake/alpo_skeleton_scratch/`, 30 s total).
Output: `Skeleton.out`. Diagnostics: three `declaration uses sorry` warnings and nothing else. `#print axioms`: N0, N1, N0′, N2, N4
show `sorryAx`; every door listed as proved shows `[propext, Classical.choice, Quot.sound]`.

## Objects transliterated (their definition → ours, in `Skeleton.lean`)
- `PChar`, `PChar.one/inv/of/val/IsReal` (`TotientGaloisClasses/PrimePairSizeCondition.lean:7–37`) → same names. Proofs of
  `of_self`, `of_one`, `of_inv` are our own.
- `KSet` + `Level` (`PrimePairSizeCondition.lean:39`, `ExplicitFormulaErrorOfHostConditions.lean:8`) → one structure `Level` with
  the same seven fields (the `KSet` fields flattened).
- `An.logDerivativeAtOne`, `An.G`, `An.sumLamChi`, `An.gChi` (`TotientGaloisClasses/Analytic.lean:12–24`) → `logDerivativeAtOne`,
  `Gl`, `sumLamChi`, `gChiL`, the same formulas (`(y/n − 1)⁺`, and the trivial-character branch).
- `Level.ZeroFreeAbove`, `Nt`, `wt`, `Gm` (`ExplicitFormulaErrorOfHostConditions.lean:24–38`) → same, with `Formalism.Gz` → our
  `RH.GzDoor.Gz` (same formula, `StatementOC.lean:11,13`).
- `Level.ofSub`, `Level.cyc`, `mem_cyc` (`ExplicitFormulaErrorOfHostConditions.lean:104–124`) → same. `wt_cyc`: `psK = none`, so
  `wt = (3o + 1)⁻¹`, `o = |⟨ψ⟩|`.
- `HasWindows`, `HasWindows.mono`, `Level.FormBAt` (`TotientGaloisClasses/Window.lean:7,10,30`) → same.
- `ZeroFreeAll` (`ExplicitFormulaErrorOfHostConditions.lean:19`, `ZeroFreeOn fun _ => True`) → `∀ ψ : PChar, ∀ s, ½ < Re s → L(ψ, s) ≠ 0`.
- `Induces`, `tw`, `ZeroBox`, `height`, `WinPair`, `PairGood`, `PairEx` (`Analytic.lean:26`, `CharacterBoxes/PairGood.lean:9–32`,
  `CharacterBoxes/ExistsPageN.lean:27`) → same.

## Nodes

| node | Lean name | status | theirs (file:line) | their cone | ours (used or closest) | exact / coarser |
|---|---|---|---|---|---|---|
| N0 | `riemannHypothesis` | proved from N1 | `riemannHypothesis` (`Main.lean:4`), `rh_of_every` (`GammaFactorNonvanishing/CritLine.lean:29`) | all | sealed `RH.AlpoClose.riemannHypothesis_of_everyCharacter` | exact |
| N0′ | `widen_core_ge_three` | proved from N1 | — | — | sealed `RH.AlpoClose.widen_core_ge_three_of_everyCharacter` | ours |
| N1 | `everyCharacter` | proved from N2 by N1b | `UpperTheory.EveryCharacter` (`CharacterBoxes/EveryCharacter.lean:13`) | all | `RH.AlpoClose.EveryCharacter` (the same `Prop`) | exact |
| N1b | `imprimitive` | **proved here** (Mathlib: `LFunction_changeLevel`, Euler factors) | `UpperTheory.Top.imprimitive` (`CharacterBoxes/Imprimitive.lean:5`) | 11 | none needed; Mathlib | exact |
| N2 | `zeroFreeAll` | proved from N3, N4 by `zeroFreeAll_of_windows` | `ZeroFreeAll`, `zeroFreeAll_of_topG` (`CharacterBoxes/ZeroFreeAllOfTopG.lean:26`), `level_of_tiedWin` (`TotientGaloisClasses/TopWin.lean:68`) | 754 | also `zeroFreeAll_of_allLarge` (below) | exact |
| N3 | `formB_cyc` | **`sorry`** | `UpperTheory.Comparison₂.formB` (`PrimitiveCosets/Imports.lean:8`), `Deduction.zeroFree_of_rpow_window` (`LandauTheorems/ZeroFreeOfRpowWindow.lean:11`), `lemmaL` | 132 (30 for `ZeroFreeOfRpowWindow`) | none proves a windowed Landau step. Closest: `RH.FamilyUpper.ne_zero_of_coeff_upper`, `RH.UpperLandau.ne_zero_of_upper` (Landau from above, bound at all large `x`) | coarser: their `∀ Λ, ∀ la > 1, Λ.FormBAt la` specialised to `Level.cyc ψ` and `la = 3/2` |
| N4 | `windowBound` | proved from N4s by `windowBound_of_stepanov` | `level_gm_le_on_family_scales` (`PrimitiveCosets/LevelGmLeOnFamilyScales.lean:28`) + the windows from `TopG`, `supplyChi` (`ZeroFreeAllOfTopG.lean:12,26`) | 407 + 1,330 + 16,991 | `RH.StepanovWindows.size_bound` (their `proposition_size_bound`) | coarser: their `∃ eD eL ε₁, ∀ ε < ε₁, ∃ Fm, … windows of {Gm ≤ x^{1/2+(eD+eL+7)ε}}` with the families quantified away; equivalent to the `∀ θ > ½` form stated |
| N4s | `stepanov_on_windows` | **`sorry`** | the inequality `core_gm` (`PrimitiveCosets/CoreGm.lean:12`) feeds `proposition_size_bound` inside `Deduction.ch_core` (`LandauTheorems/ChCore.lean:426–443`: `G = GmA − SigA`), with `gmA_eq` (`PrimitiveCosets/GmAEq.lean:61`: `GmA = Λ.Gm`) and `sigA_le` (`PrimitiveCosets/SigALe.lean:38`: `SigA ≤ 4o x^{1/2+ε}`); supplied on windows by `ChainTied`/`TopG` | 115 (`core_gm`) + 16,991 (`TopShape`, the data) | `RH.StepanovWindows.SizeWindows` (the size windows, lifted verbatim); `RH.StepanovM5.Auxiliary` and `RH.GzAuxiliary.GzAuxM` are the same shape (count against size) for `Gz`/the Weil form, not for the level's `Gm` | coarser: their chain gives, at each window point, the hypotheses of `proposition_size_bound` for `G = Gm − SigA`; the node keeps only that inequality, the size windows and `SigA ≤ 4o x^{1/2+ε}`, with `S` for `SigA` and `C` for `ch_core`'s first argument `max(eD+eL,0)+3` (I did not read how `ch_core` builds its `SizeWindows` hypothesis `hW`, so that this `C` is exactly the one there is unverified) |
| N4b | `pairEx` | **`sorry`**, no door applies it here | `UpperTheory.Top.PairEx` (`CharacterBoxes/PairGood.lean:28`), `QH.pairEx` (`MeanSquareBounds/pairEx.lean:112`) | 293 | nothing of ours (no mean square over quadratic twists). Candidate input in `new-physics`: `PublishedComplexZeroDensity` (`openai-math-theta48000/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PublishedComplexZeroDensity.lean:57`), a stated `Prop` there, not a proof; it would bear on `PairGood.boxes` only | exact |

Proved doors added from our record (no `sorry`):
- `zeroFreeAll_of_allLarge : AllLargeBound → ZeroFreeAll`, by `RH.FamilyUpper.riemannHypothesis_of_Gm_upper` on
  `2(3o+1)·Gm` = `RH.FamilyDoor.Gm` over the level's nontrivial characters with `a₀ = 6o+2`, `aᵢ = 1` (`famGm_eq`, `gChiL_eq`).
  It needs no windowed Landau step and no real-zero hypothesis. `AllLargeBound`: at every cyclic level and every `ε > 0`,
  `Gm x ≤ C x^{1/2+ε}` for all large `x`.
- `riemannHypothesis_of_allLarge : AllLargeBound → RiemannHypothesis`.
- `windowBound_of_allLarge : AllLargeBound → WindowBound` (the all-`x` bound is stronger than N4).
- `le_of_stepanovAt`, `windowBound_of_stepanov`: N4s ⇒ N4, through `RH.StepanovWindows.size_bound`.
- `imprimitive` (N1b), `zeroFreeAll_of_windows` (N3 ∧ N4 ⇒ N2).

Where today's other intake pieces sit, against these nodes (checked against their Lean, not composed here):
- `RH.FamilyUpper.everyCharacter_of_char_upper` / `RH.FamilyDoor.everyCharacter_of_char_bounds`: N1 from a bound at all large `x`
  on `Gz + 2 Re gChi χ`, one character at a time (weight 1, not the level's `(3o+1)⁻¹`). A third route to N1, parallel to
  `zeroFreeAll_of_allLarge`; its open input is per-character, not per-level.
- `RH.GzBar.riemannHypothesis_of_quadrature`, `RH.GzBar.riemannHypothesis_of_Gzbar_bound` (`alpo_formalism/GzbarQuadrature.lean`): N0
  from a bound on `Gz` (trivial character only) at about `√x` samples; it bypasses N1–N4 for RH but gives nothing for the
  characters, so not for N1.
- `RH.TailsLandau.riemannHypothesis_of_tails_lower`, `riemannHypothesis_of_coin_tails_lower`: N0 from lower bounds on the tails
  `Gz − Gchi χ` of real characters; a lower bound, the other side from N4, so it does not discharge N4/N4s.
- `RH.GzAuxiliary.riemannHypothesis_of_gzAuxM`, sealed `RH.StepanovM5.riemannHypothesis_of_auxiliaries`: the multiplicity / count
  door for `Gz` and for the Weil form; they are N4s's shape at the trivial character, not at the level.
- `level_join/FamilyJoin.lean` (tails of `χ₋₄`, `χ₋₃` as Brandt counts), `HeckeTwoTrace`, `FirstRung`, `LatchClose`, the Ramanujan
  doors, `golden_rungs/GoldenRungs.lean`: not read in this pass; their statements are about the tails of two coins or Weil
  positivity at fixed levels, not about the cyclic level's `Gm` on windows, so none of them was applied.

## Counts and what each remaining `sorry` needs
Before the fill pass: 3 (`formB_cyc` N3, the bound on windows N4, `pairEx` N4b). After: 3 (`formB_cyc`, `stepanov_on_windows`,
`pairEx`). N4 was reduced to N4s by our `size_bound`; N1b was proved here from Mathlib (it was never a `sorry`).

1. `formB_cyc` (N3): what our record lacks is a Landau step that uses the bound only on windows `[Y, Y^{3/2}]`. Ours
   (`FamilyUpper`, `UpperLandau`) uses the bound at all large `x`. Discharged either by a windowed version of
   `ne_zero_of_coeff_upper` (their `zeroFree_of_rpow_window`, cone 30, is the reference), or bypassed by proving `AllLargeBound`
   instead of N4s (then `zeroFreeAll_of_allLarge` closes N2 with no N3).
2. `stepanov_on_windows` (N4s): what our record lacks is the existence, at window points `x`, of the Stepanov data for the cyclic
   level's `Gm`: sizes in `SizeWindows` and the count inequality. In their tree this is `CoreAtH` from `ChainTied`/`TopG` (the
   16,991-module side) plus `EAtH` (which needs N4b). To bring it across before it can be split into N4a/N4b/N4c: `Frame`
   (`TotientGaloisClasses/ZsmulGeneratorEqZeroOfProjection.lean:15`), `HostRaw` (`ConjEMemHostFIff.lean:12`, about 45 fields incl. a
   number field, Artin map), `HostAx` (`:174`, `HostDer`), `EAtH` (`ExplicitFormulaErrorOfHostConditions.lean:144`), `CoreAtH`
   (`PrimitiveCosets/CoreAtH.lean:29`), `FamCore` (`SharpRestriction/FamCore.lean:71`), `FamP` (`SharpRestriction/ParConsts.lean:31`),
   `EFamC` (`TotientGaloisClasses/TopDefs.lean:15`), `ChainTied` (`GlobalSchurBounds/TieGlobal.lean:97`), the `Data` record
   (`RankGapBounds/MeanBoundSecondForm.lean:37`, about forty fields), `SizeData₂` (`SizeWindowBrackets/SChain.lean:17`), `GChi`/`FReq`
   (`CharacterBoxes/Supply.lean:42`), `HostExW`, `FamilyClassConnected`, `HypV` (`CharacterBoxes/DivinNOfHypV.lean:10,13`), `TopG`
   (`ZeroFreeAllOfTopG.lean:12`), `VWinAt` (`ExistsPageN.lean:44`). No stand-ins were written for these.
3. `pairEx` (N4b): what our record lacks is a mean-square (large-sieve) bound for quadratic twists of enormous conductor in a
   polylogarithmic range, and a zero-free box for the real twists. It is consumed only through `EAtH.bdG`, i.e. after item 2's
   structures are brought across.

Not done: N4 could not be split into N4a (`core_gm`) / N4b / N4c (`TopG`) without the structures in item 2. `ch_core`'s
construction of `hW` and `lemmaL`'s proof were not read.
