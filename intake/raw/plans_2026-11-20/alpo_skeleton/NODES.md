# alpo_skeleton: the outside tree's chain on our objects, with two fill passes from our record (2026-11-20)

Second pass: `FILL2.md` (what was searched, every candidate, the Brandt-side coin doors).

`Skeleton.lean` (namespace `RH.AlpoSkeleton`) is the alpo.ge tree's chain from Mathlib's `RiemannHypothesis` down to the
first statement no proof in our repository covers. It uses Mathlib's objects and ours (`RH.GzDoor.Gz`, `RH.AlpoClose.EveryCharacter`,
`RH.StepanovWindows.SizeWindows`, `RH.FamilyDoor.Gm`). The outside tree (`.lake/alpo/x/lean/src`, cited below as file:line)
was read as text only; its file:line references say what each node is. The fills come from our repository.

Build (repository root): `sh intake/raw/plans_2026-11-20/alpo_skeleton/build.sh` (Skeleton only, 5–7 s) or `... build.sh deps`
(first compiles UpperLandau, FamilyDoor, FamilyUpper, StepanovWindows, HeckeTwoTrace, FamilyJoin and WindowedLandau
(`plans_2026-11-21/windowed_landau/`) into `.lake/alpo_skeleton_scratch/`, 60 s total).
Output: `Skeleton.out`. Diagnostics: two `declaration uses sorry` warnings (`stepanov_on_windows`, `pairEx`) and nothing else.
`#print axioms`: N0, N1, N0′, N2, N4 show `sorryAx`; every door listed as proved shows `[propext, Classical.choice, Quot.sound]`.

## Objects transliterated (their definition → ours, in `Skeleton.lean`)
Checked in Lean on 2026-11-22 against their compiled modules (`plans_2026-11-21/alpo_topshape/Translit.lean`, `Translit.out`,
all on standard axioms). Equal by `rfl`:
- our `RH.GzDoor.Gz` and their `Formalism.Gz` (`gz_eq`);
- `logDerivativeAtOne`, `Gl` and their `An.G`, `sumLamChi`, `gChiL` and their `An.gChi` (`…_eq`);
- our `PChar` and theirs (`toTheirs`, injective; `toTheirs_of`, `toTheirs_one`).

Proved equivalent or equal:
- our `ZeroFreeAll` and theirs (`zeroFreeAll_iff`);
- our `(Level.cyc ψ).Gm` and their `(Level.cyc ψ).Gm` at the same character (`Gm_cyc_eq`);
- `HasWindows` (`hasWindows_eq`, `rfl`);
- `RH.StepanovWindows.SizeWindows` and theirs (`sizeWindows_eq`, `rfl`);
- our `size_bound` proves their `GrowthSizeBound` (`growthSizeBound_of_ours`).

So N4's quantity, its windows and the Stepanov size bound here are literally theirs. Not checked this way: `FormBAt`,
`WinPair`, `PairGood`, `PairEx`, and Core's `ask`, `main`, `HostAt`.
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
| N3 | `formB_strip_cyc` | **proved** (2026-11-21) by `RH.WindowedLandau.lFunction_ne_zero_of_windows` (`plans_2026-11-21/windowed_landau/NOTES.md`: their `zeroFree_of_rpow_window` cone re-proved, the pole data from `RH.FamilyDoor.rel_rC`) | `UpperTheory.Comparison₂.formB` (`PrimitiveCosets/Imports.lean:8`), `Deduction.zeroFree_of_rpow_window` (`LandauTheorems/ZeroFreeOfRpowWindow.lean:11`), `lemmaL` | 132 (30 for `ZeroFreeOfRpowWindow`) | none proves a windowed Landau step (FILL2 §2). Their statement kept as `FormBCyc`; `FormBAt.strip` gives our `FormBStrip` (`½ < θ < 1`, zeros only on `θ < Re s < 1`); `Re s ≥ 1` by `PChar.ne_zero_of_one_le_re` (Mathlib) | smaller than theirs: their `θ ≤ ½` part (an Ω-statement) and `Re s ≥ 1` dropped |
| N4 | `windowBound` | proved from N4s by `windowBound_of_stepanov` | `level_gm_le_on_family_scales` (`PrimitiveCosets/LevelGmLeOnFamilyScales.lean:28`) + the windows from `TopG`, `supplyChi` (`ZeroFreeAllOfTopG.lean:12,26`) | 407 + 1,330 + 16,991 | `RH.StepanovWindows.size_bound` (their `proposition_size_bound`) | coarser: their `∃ eD eL ε₁, ∀ ε < ε₁, ∃ Fm, … windows of {Gm ≤ x^{1/2+(eD+eL+7)ε}}` with the families quantified away; equivalent to the `∀ θ > ½` form stated |
| N4s | `stepanov_on_windows` | **`sorry`** for general `ψ`; equivalent to N4 (`windowBound_iff_stepanov`); at `χ₋₄`, `χ₋₃` proved from `GzOnWindows`, `BrandtCountLower`, `CoinTailsUpper` (other coin) | the inequality `core_gm` (`PrimitiveCosets/CoreGm.lean:12`) feeds `proposition_size_bound` inside `Deduction.ch_core` (`LandauTheorems/ChCore.lean:426–443`: `G = GmA − SigA`), with `gmA_eq` (`PrimitiveCosets/GmAEq.lean:61`: `GmA = Λ.Gm`) and `sigA_le` (`PrimitiveCosets/SigALe.lean:38`: `SigA ≤ 4o x^{1/2+ε}`); supplied on windows by `ChainTied`/`TopG` | 115 (`core_gm`) + 16,991 (`TopShape`, the data) | `RH.StepanovWindows.SizeWindows` (the size windows, lifted verbatim); `RH.StepanovM5.Auxiliary` and `RH.GzAuxiliary.GzAuxM` are the same shape (count against size) for `Gz`/the Weil form, not for the level's `Gm` | coarser: their chain gives, at each window point, the hypotheses of `proposition_size_bound` for `G = Gm − SigA`; the node keeps only that inequality, the size windows and `SigA ≤ 4o x^{1/2+ε}`, with `S` for `SigA` and `C` for `ch_core`'s first argument `max(eD+eL,0)+3` (I did not read how `ch_core` builds its `SizeWindows` hypothesis `hW`, so that this `C` is exactly the one there is unverified) |
| N4b | `pairEx` | **`sorry`**, no door applies it here | `UpperTheory.Top.PairEx` (`CharacterBoxes/PairGood.lean:28`), `QH.pairEx` (`MeanSquareBounds/pairEx.lean:112`) | 293 | nothing of ours (no mean square over quadratic twists). Candidate input in `new-physics`: `publishedComplexZeroDensity` (`openai-math-theta48000/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ComplexDensityProof.lean:28`), **proved** there (pass 2; the first pass read only the `Prop` at `PublishedComplexZeroDensity.lean:57`), and `publishedSiegelBound`; they bear on `PairGood.boxes` only, not on `bounds` | exact |

Proved doors added from our record (no `sorry`):
- `zeroFreeAll_of_allLarge : AllLargeBound → ZeroFreeAll`, by `RH.FamilyUpper.riemannHypothesis_of_Gm_upper` on
  `2(3o+1)·Gm` = `RH.FamilyDoor.Gm` over the level's nontrivial characters with `a₀ = 6o+2`, `aᵢ = 1` (`famGm_eq`, `gChiL_eq`).
  It needs no windowed Landau step and no real-zero hypothesis. `AllLargeBound`: at every cyclic level and every `ε > 0`,
  `Gm x ≤ C x^{1/2+ε}` for all large `x`.
- `riemannHypothesis_of_allLarge : AllLargeBound → RiemannHypothesis`.
- `windowBound_of_allLarge : AllLargeBound → WindowBound` (the all-`x` bound is stronger than N4).
- `le_of_stepanovAt`, `windowBound_of_stepanov`: N4s ⇒ N4, through `RH.StepanovWindows.size_bound`.
- `imprimitive` (N1b), `zeroFreeAll_of_windows` (N3 ∧ N4 ⇒ N2).

Proved doors added in the second pass (no `sorry`; FILL2 for each):
- `stepanovAt_of_le_mult` (explicit witnesses, any `m` with `MultWindow ε x m`, the hook for a constructed multiplicity),
  `exists_multWindow`, `stepanovAt_of_le`, `stepanovOnWindows_of_le`, `stepanov_on_windows_of_windowBound`, `windowBound_iff_stepanov`.
- `Level.cyc_of_sq`, `Level.Gm_cyc_of_sq` (`Gm = Gz + (1/7) Re gChi` at a real coin), `Level.Gm_cyc_coin`
  (`Gm = (8/7)Gz − (1/7)tails = (6/7)Gz + (1/7)heads`), `stepanovOnWindows_coin`.
- `χ4D_isPrimitive`, `χ3D_isPrimitive`, `coin4`, `coin3`, `levelFluct_eq_tails` (`levelFluct = ¼ tails₄ + ⅓ tails₃`),
  `levelFluct_ge_main` (nonnegativity of `dim − mass`: the lower side, at size `x log x`), `stepanovOnWindows_coin4`,
  `stepanovOnWindows_coin3`, `stepanovOnWindows_coin4_of_nodes`, `stepanovOnWindows_coin3_of_nodes`,
  `zeroFree_coins_of_gz_brandt` (all large `x`: `Gz` from above and the Brandt count from below give RH and `L(χ₋₄)`, `L(χ₋₃)` zero-free).
- `levelCount`, `levelMain`, `LevelAuxM`, `Gm_le_of_levelAuxM`, `windowBound_of_levelAux` (auxiliary integers at the level on windows give N4).
- `FormBCyc`, `Level.FormBStrip`, `FormBAt.strip`, `formBStrip_of_formBCyc`, `PChar.ne_zero_of_one_le_re`.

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
- `level_join/` (`FamilyJoin`, `LevelJoin`, `HeckeTwoTrace`) is used in the second pass for the coin doors at `χ₋₄`, `χ₋₃`; `FirstRung`,
  `LatchClose`, `LevinsonEnergy`, `Phi4Cert`, `IcosianJoin` and `golden_rungs/GoldenRungs.lean` are on the Weil-form side (test-function
  windows, levels `≤ 7/2`), not the cyclic level's `Gm`; none applied (FILL2 §3).

## Counts and what each remaining `sorry` needs
Before the first fill pass: 3 (`formB_cyc` N3, the bound on windows N4, `pairEx` N4b). After it: 3 (`formB_cyc`,
`stepanov_on_windows`, `pairEx`). After the second: 3 (`formB_strip_cyc`, strictly smaller than `formB_cyc`; `stepanov_on_windows`,
equivalent to N4 and filled at `χ₋₄`, `χ₋₃` from three smaller nodes; `pairEx`, off the path). N4 was reduced to N4s by our `size_bound`; N1b was proved here from Mathlib (it was never a `sorry`).

1. `formB_strip_cyc` (N3): proved 2026-11-21 (`RH.WindowedLandau`, the windowed step for `RH.FamilyDoor.Gm`, applied through
   `famGm_eq`). `everyCharacter` now depends on `sorryAx` only through `stepanov_on_windows`; the door
   `everyCharacter_of_stepanov : (∀ ψ, StepanovOnWindows ψ) → EveryCharacter` is in Skeleton with standard axioms. N1's
   statement is the repository's second root `RH.generalized_riemann_hypothesis` (`Theorems/`, by `rfl` through
   `EveryCharacter`), so on this route that root's one open input is N4s, equivalently N4 (`windowBound_iff_stepanov`).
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

## Pass 3 (2026-11-21): `Core.lean`, `FILL3.md`

The next layer of their chain below the bound is in `Core.lean` (namespace `RH.AlpoSkeleton.Core`, built by
`build_core.sh` on the compiled `Skeleton`), written up in `FILL3.md`: their `core_gm` on our objects is proved
(`core_gm`: a host good at `x` and the per-unit inequality give `Gm x ≤ x^{1/2+(C+4)ε}`), from the balance
`ask − main = w·(Gm − Tw)` (`ask_sub_main`) and `Tw_le`. Two nodes with `sorry`: `host_on_windows` (their `EAtH`) and
`unit_bound_on_windows` (their `each_unit_bound_statement` with `ChainTied`); `riemannHypothesis_of_nodes` gives RH from
them and the windowed Landau step. `unitBoundAt_of_le` is the converse of `core_gm` at one host: the new node is the bound
in the form of an upper bound on an inert-prime count, not a smaller statement.

## What N4 needs (2026-11-21, after N3)

Tom: "something in our repo proves it.. explain to me what n4 needs".

**The statement.** `WindowBound`: for every primitive `ψ` and every `θ > ½`, `{x | Gm x ≤ x^θ}` has windows `[Y, Y^{3/2}]`
beyond every point, where at the cyclic level of `ψ`, `Gm = Gz + (3o + 1)⁻¹ Σ_{χ ∈ ⟨ψ⟩, χ ≠ 1} Re gChiL(χ)` and
`Gz(x) = Σ_{n ≤ x} Λ(n)(x/n − 1) − x log x + (1 + γ)x`. One side (from above) and only on windows.

**Quick tests** (`scratch/n4_one_gz.lean`, `scratch/n4_one.lean`, compiled against the skeleton's scratch modules, standard
axioms, no `sorry`): `cyc_one_Gm`: at the trivial character the level's `Gm` is `Gz`. `rh_of_windowBound_one`: N4 at the trivial
character alone, with the proved N3, gives `RiemannHypothesis` (`'rh_of_windowBound_one' depends on axioms: [propext,
Classical.choice, Quot.sound]`). So N4 is not smaller than RH; GRH gives N4 (under GRH the Riesz sums are `O(x^{1/2})`;
classical, not in Lean), so N4 is GRH for the characters of `⟨ψ⟩`, written as a one-sided prime-sum bound on windows.

**Searched for a proof of N4, N4s or the nodes below them:** `dag/intake_graph.jsonl` (the 30 theorems whose conclusion names
`Gz`, `Gm`, `Sz`, `err0`, `errK`); the Lean text of `plans_2026-11-20/`, `plans_2026-11-21/` and `Vendor/Whole/` for a
hypothesis-free `WindowBound`, `ZeroFreeAll`, `EveryCharacter`, `StepanovOnWindows`, `HostOnWindows`, `UnitBoundOnWindows`,
`GzOnWindows`, `BrandtCountLower`, `CoinTailsUpper` (none outside the `sorry` nodes); the candidate tables of `FILL2.md` §3 and
`FILL3.md`; `rank_bound/RankBound.lean` and `level_pencil/LevelPencil.lean` (headers and main statements). Found:
- unconditional upper bounds, all too large: `RH.GzAuxiliary.Gz_le_factorial` (`Gz x ≤ γx + log x + 1`: the factorial is the
  auxiliary integer with multiplicity one, and misses by `γx`), `RH.LevelPencil.gz_le_of_pencils` (size about `x²/2`),
  `RH.OneSided.abs_err0_le` (`x²`), the letters' positivity (`|Re Schi| ≤ Sz`, size `x log x`), `levelFluct_ge_main` (the Brandt
  count's lower side, size `x log x`);
- conditional bounds, each on an open input: `Gz_le_of_aux` (`GzAux`), `RH.RankBound` (`RankAux`), `Gm_le_of_levelAuxM`
  (`LevelAuxM`), the coin doors (`GzOnWindows`, `BrandtCountLower`, `CoinTailsUpper`), Core's `host_on_windows` (a two-sided
  bound `x^{1/2+ε}` on a host character's sum and its twists, GRH-strength for that host) and `unit_bound_on_windows`.
None proves N4.

**What would prove it** (N4s, `StepanovAt`): at window points `x`, auxiliary data whose divisibility dominates the level's
weighted prime count with multiplicity about `√x` and whose size exceeds the main term by at most `x^{1/2+ε}`. The record has
the shape at every level (`StepanovAt`, `SizeWindows`, `LevelAuxM`, `GzAuxM`, `RankAux`, the sealed M5 count
`sum_mult_log_le_log_abs`) and no construction; the quick tests in `gz_auxiliary/scratch/` found that an integer dominating the
count prime by prime carries `γx − O(√x log x)` and that the CM-point integers miss by more.

Not read for this: `FILL2.md` §1 in full; `RankBound.lean` beyond its header and main statement; the intake graph predates
some 11-20 and 11-21 files (those were read as Lean text instead).

## Pass 4 (2026-11-21): `Slope.lean`, `FILL4.md`

Tom: "start going through their work and see if you can fill it elegantly and reduced", "but still keep our kerr framework".

Below Core's `unit_bound_on_windows`, their `each_unit_bound_statement` (`LevelOfCongruence.lean:175`, on the eleven
conjuncts of `SizeData₂`) is reduced in `Slope.lean` to a slope chain with four links:
1. count ≤ gains + loss (their `Losses`);
2. the gains raise the kernel's slope (`SlopesN`);
3. the slope inequality for the auxiliary map (`SlopeIneq`);
4. the height against the main term (`DIV`, with `Count`, `EComp`, `Slopes` folded in).

`SlopeChain.ask_le` is the deduction. At rank one over `ℤ` the slope inequality is the sealed M5 count
(`slopeIneq_rank_one`), so their engine there is our auxiliary integer.

Core's node is narrowed to an object, `InertAuxM` (a nonzero integer dominating `m · ask`, of size `m · main + E`). Doors:
`unitBoundOnWindows_of_inertAux`, `windowBound_of_inertAux`, `everyCharacter_of_inertAux`, `riemannHypothesis_of_inertAux`,
all on standard axioms. New node `inert_aux_on_windows`; the route's two `sorry`s are now `host_on_windows` and
`inert_aux_on_windows`.

Kerr: `inert_pair_kerr` (an inert prime's prograde and retrograde holes multiply to the Kerr hole of `p²` at the doubled
angle), `kap_inert_pow` (the count's weight is twice the class weight at the odd powers of an inert prime and `0` at the
even ones), `kap_split_pow`. Build: `build_slope.sh`; output `Slope.out` (11 of 13 printed declarations on standard axioms;
`windowBound_slope` and `riemannHypothesis_slope` carry `sorryAx` through the two nodes).

## Pass 5 (2026-11-21): `Lift.lean`, `FILL5.md`

Tom: "Yes, next layer". Their record `D7` (auxiliary map `Bk` = Bessel periods of the lifted forms) and its inputs
`LinkS`, `LinkG`, `LinkDIV` are reduced over `ℤ` to `LiftAux`: an integer square matrix with
- nearly orthogonal rows (`nearOrth`, for `LinkS`);
- row depths at the primes (`dvd_row`, for `LinkG`'s `LocLe`), covering `m · ask` (`count`);
- rows' lengths bounded by `m · main + E` (`height`, for `LinkDIV`).

Hadamard (`abs_det_le_rowNorm`, from Mathlib's `abs_volumeForm_apply_le`) stands in for their slope theorem.
`pow_sum_dvd_det` and `det_ne_zero_of_nearOrth` are proved. `LiftAux.inertAux` makes `det A` an `InertAuxM`.

Doors: `inertAuxOnWindows_of_lift`, `everyCharacter_of_lift`, `riemannHypothesis_of_lift`. New node `lift_on_windows`; the
route's two `sorry`s are `host_on_windows` and `lift_on_windows`.

Quick test `scratch/lift_vandermonde.py`: Vandermonde rows fail near-orthogonality astronomically, and Hadamard loses about
`0.44 N² log N`. So a polynomial (Stepanov) auxiliary cannot pass through this layer; near-orthogonality of the lifts is what
lets their size be read from their lengths.

Build: `build_lift.sh`. Output `Lift.out`: 8 of 9 printed declarations on standard axioms.
