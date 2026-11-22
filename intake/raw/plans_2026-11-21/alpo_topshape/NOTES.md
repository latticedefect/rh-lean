# alpo_topshape (2026-11-21): the outside tree's `TopShape` copied in and compiled here

Tom: "can't you just copy a chunk over?", then "copy and past it.. their construction (TopShape)", then "just bring in
topshape I think all we need is G".

## What was copied, and from where

`src/` holds 17,293 Lean files of the outside tree, Alpöge's archive at `.lake/alpo/x/lean/src`, copied unchanged with their
paths, so their module names stand. Each file's SHA-256 is in `MANIFEST.sha256`. `src/` itself is gitignored (`.gitignore`
in this folder), following the repository's precedent for bulk third-party copies (`/intake/raw/axiommath_stacks/` in the
root `.gitignore`). It is re-copyable from the archive and checkable against the manifest.

What the 17,293 files are:
- **16,991:** the import cone of `TopShape`
  (`Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TopShape.lean`);
- **285 more:** the rest of `TopPlug`'s cone (`ThirdPlaceSeries/TopPlug.lean`, 17,276 modules in all), the theorem that
  applies `TopShape`;
- **17 more:** what Green's classification needs: `GreenBridge.green_of_regular`
  (`Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumRangeEqRoots.lean:225`) and
  `GlobalTheory.greenRegularCharacters_holds` (`…/GreenCuspidalCharsByRegularCharsProof.lean:137`).

The cones were computed from import lines only (`plans_2026-11-20/alpo_links/scratch/cone.py`). Their files use plain
`import` throughout (no `module`, no `public import`), so the count is exact as an import cone. It is an upper bound on
the constants the proofs use.

CLAUDE.md asks that a file be read end to end before it is pulled in. These files were not read; Tom asked for the copy
("copy and past it"). In place of reading, every one of the 17,293 files was scanned for:
- `#eval`, `run_cmd`, `run_elab`, `run_meta`, `initialize`, `unsafe`, `@[extern`, `implemented_by`;
- `axiom`, `native_decide`, `skipKernelTC`, `sorry`, `partial def`, `opaque`;
- `elab`, `syntax`, `elab_rules`, `macro_rules`, `import Lean`.

None occurs. The hits on `IO.` are their namespace `IntegralLatticeDensity.IO`, and those on `System.` are
`FormalGroupSystem`. The eight `macro` lines are tactic abbreviations (`macro "ones" : tactic => …`). No licence file is in
the archive.

## How it is built

`build.py` compiles each module with `lean -o` into `.lake/alpo_topshape_scratch/`, in import order, 12 at a time:
- It uses this repository's Mathlib. The archive's `lean/lake-manifest.json` pins the same Mathlib `0df444a`, and its
  `lean-toolchain` is the same `v4.33.1`.
- Options are the archive's `lean/lakefile.toml`: `--tstack=400000`, `autoImplicit=false`, `relaxedAutoImplicit=false`,
  `maxSynthPendingDepth=3`, `pp.unicode.fun=true`, `maxHeartbeats=4000000`, and `synthInstance.maxHeartbeats=400000` for
  `GroundTheory.LocalFields`/`GlobalFields` (none in this cone).
- It is restartable, and writes `build_status.txt`, `build_times.tsv` and `build_failures.log`.

Run: `lake env /usr/bin/python3 -I intake/raw/plans_2026-11-21/alpo_topshape/build.py 12`. One module took 27 s cold and
4 s warm. The first run, over the 16,991 modules enumerated when it started, did about 1.4 modules per second on 12 jobs.

## The door (`TopDoor.lean`, `build_door.sh`)

- `everyCharacter_eq`: their `UpperTheory.EveryCharacter` is our `RH.AlpoClose.EveryCharacter`, by `rfl`. The two
  definitions are word for word the same (`Development/AutomorphicArithmetic/CharacterBoxes/EveryCharacter.lean:13`,
  `Vendor/Whole/Nov20/AlpoClose.lean:25`).
- `green`: `GlobalTheory.GLq.Green`, from their proof of Green's classification.
- `everyCharacter_of_vWin_hyps`, `riemannHypothesis_of_vWin_hyps`: `VWin` and `Nonempty (HypsAlt …)` give
  `EveryCharacter` and RH, through their `every_character_of_green_v_win`.

## What `TopShape` proves, and what it leaves

- `TopShape.lean:33`: `shape_closed_link_n_of_green : Green → TopShapeAlt True True (…) TopG`.
- `TopShapeAlt V NR N G` (`ThirdPlaceSeries/TopShapeAlt.lean:24`) is `∀ 𝒜 cT hEx sel hduty selS …` (about 60 fields), `G`.
  Its `G` is the conclusion slot, filled with `TopG`.
- `TopPlug.lean`: `every_character_of_green_v_win (hG : Green) (hV : VWin) (h : Nonempty (HypsAlt …)) : EveryCharacter`.

So once `TopShape` and Green are in, two inputs remain. Their sources in the outside tree:

| input | supplied in the outside tree by | its import cone |
|---|---|---|
| `VWin` (`CharacterBoxes/ExistsPageN.lean:49`: `∀ ψ, VWinAt ψ 401`) | `vwin_of_row` from `Row0b` (Galois representations from theta lifts, `tLiftK`) | 157,604 modules, 949 MB |
| `Nonempty (HypsAlt …)` (`ThirdPlaceSeries/Hyps.lean:22`) | `nonempty_hyps_definite_side_of_closed_bound` (`ThirdPlaceSeries/SiegelEisensteinSecondTermHypotheses.lean`) | 112,385 modules, 722 MB |

## Where the construction's three inputs come from inside `TopShape`

This is an Opus agent's read of their Lean, statements only, within six hops of each input. Inferences are marked as the
agent marked them.

- **Near-orthogonality (`LinkS`).**
  - The lifted vectors are Poincaré series `Pu u : Cu u → HH`, with `HH` of dimension `Dall`.
  - In the realisation carried by `STies.hI`, `HH` is the discrete-series part of `L²` of an adelic unitary quotient.
  - The Gram form is `KD = (c₀ c₀′)^{−1/2} Pu† Pu′` (`RelevantZeroGramTerms.lean:509`).
  - The degenerate part vanishes (`KppOffC_holds`, proved). The rest is bounded by `TheoremSSelected` (`ThmSOwn.lean:669`),
    the carried field `sO`. That field is discharged from `SiegelWeilUnitaryConvergent`
    (`Formalism/UnipotentAdelicQuotients/SiegelWeilUnitaryConvergent.lean`: the mean of a theta series over the vectors of
    Gram `T` is a product of local densities), and that is a stated input (`P.siegelWeilUnitaryConvergent`).
- **Depth at the inert places (`LinkG`'s `LocLe`).**
  - Proved from `NuServedDef` (`Formalism/LocalRingCardinality/DataLatDefs.lean:42`) by a descent lemma.
  - `NuServedDef` is a record field (`Extra.lat.served`, through `FamP.ex`, `Formalism/SharpRestriction/ParConsts.lean:77`).
    It defines the kernel lattice's localisation as the preimage of a lattice already inside `p^{⌈τ⌉} M`.
  - No automorphic object appears within six hops; the agent infers that the depth is built into the definition.
- **Height (`LinkDIV`).**
  - `htMap(Bk) ≤ h` follows by proved lemmas from `Bk = col.B`, a factorisation `Pt = PtL ∘ (chain of Kj)`, and
    submultiplicativity.
  - The two real inputs, the bounds `nP` on `PtL` and `nKcb` on the `Kj`
    (`Formalism/LocalToGlobal/Divisibility/ConstantGeTwentyEight.lean:26`), are carried hypotheses.
  - `h = hExpl6` is a record field (`FamP.h_eq`).

## Result (2026-11-21)

Build, as measured:
- **First pass:** 16,991 of 16,991 built, 0 failed, in 11,558 s on 12 jobs (`build_status_pass1.txt`). One module was
  already fresh, the smoke test. Compile time summed over modules was 137,154 s, mean 8.1 s; the slowest was
  `Formalism.HermitianCurvature.HermitianCurvatureProofs.EtaleIntegralityFacts`, at 79 s (`build_times.tsv`).
- **Second pass:** the 302 added modules, 0 failed, in 251 s. In all, 17,293 of 17,293 built
  (`build_status.txt`, `build_run2.out`).
- `build_failures.log` is empty.

Each module's declarations were checked by the kernel as `lean -o` compiled it.

`TopDoor.out` (`build_door.sh`, 6 s, no errors):
```
'RH.AlpoTopShape.everyCharacter_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.AlpoTopShape.green' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.AlpoTopShape.everyCharacter_of_vWin_hyps' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.AlpoTopShape.riemannHypothesis_of_vWin_hyps' depends on axioms: [propext, Classical.choice, Quot.sound]
```

So, compiled here on standard axioms only:
- their `TopShape` with `TopPlug`;
- their proof of Green's classification;
- `UpperTheory.EveryCharacter = RH.AlpoClose.EveryCharacter` (`rfl`);
- the door `VWin → Nonempty (HypsAlt …) → EveryCharacter` and `→ RiemannHypothesis`.

The open inputs on this route are `VWin` and an inhabited `HypsAlt`, whose outside cones are 157,604 and 112,385 modules.

## Can our record supply `VWin` or `HypsAlt`? (Tom: "Can you not find a route from our work")

What each states, read from their Lean:

- **`VWin`** (`Development/AutomorphicArithmetic/CharacterBoxes/ExistsPageN.lean:10–49`): `∀ ψ, VWinAt ψ 401`.
  - It concerns every abelian field `E` cut out of a cyclotomic field by `ψ`, `(·|q)`, `(·|d)` and `2^{e+2}` (`IsChiField`),
    for auxiliary primes `q ≡ 3 (8)` and `d ≡ 7 (16)` of the window sizes (`WinPair`, `2^e ≈ x^{2+8ε}`).
  - It asks `VVle E ⌊x^{401}⌋ √(exp(x^ε))`: every `Ш¹(G_{E,S}, ℚ_ℓ/ℤ_ℓ(−e))`, `0 < e < t`, is finite, and
    `Σ_{ℓ∈S} log ℓ · Σ_e length Ш ≤ √(exp(x^ε))`.
  - `LData` and `Sha` (`Formalism/GaloisCohomology/Statement.lean:54–78`) are the actual objects: `S` is the places above
    `ℓ`, the character is the cyclotomic character, and `Sha` is `Ш¹` of the actual Galois group with those coefficients.
  - So `VWin` is a finiteness-and-size statement on Tate–Shafarevich groups of Tate twists (the remark's item 17,
    Lichtenbaum).
- **`HypsAlt`** (`ThirdPlaceSeries/Hyps.lean:22–93`): a family class `𝒜`, with:
  - `hEx : MinkDiv → ExS 𝒜 cT`: the families exist;
  - about 55 properties of them, among them `hU : ∀ D, MassRatioUnderVolume D` and `hG : ∀ D, GenusMassAt D 2` (mass
    formulas), `sO : TheoremSSelected` (the lifts' Gram bound, from their stated unitary Siegel–Weil input), and the
    counting, height and real-place conditions (`h30`, `aPt0`–`aC2`, `tie`).

What our record has against them. Searched by name in `dag/intake_graph.jsonl` and `dag/graph.jsonl` (Ш, Selmer, Galois
cohomology, `H¹`, K-groups, Lichtenbaum, Birch–Tate, Bernoulli and class numbers, Iwasawa, Siegel–Weil, Poincaré, Bessel,
Rallis, seesaw, theta lift, unitary, Hermitian), and by idea in `dag/STATE.md` and `LIVE_PROOF.md`:

- **For `VWin`: nothing.** No Lean statement in either graph is about Galois cohomology, Ш, K-groups or a main
  conjecture. The name hits were other objects: `K2` is a kernel, `H1` a quadratic form, and the `Iwasawa` names are the
  icosian Brandt tower.
- **For `HypsAlt`, only small relatives:**
  - the record's "Siegel–Weil at `q`" for Brandt modules, `RH.ThetaLifts.thetaCoeff_one`
    (`Σ mass_i · (B 1)_i = (q + 1) Σ mass_i`, a definite quaternion level);
  - the mass formula of a finite action from the FLT tree (`sum_inv_card_stabilizer`, LIVE_PROOF);
  - the icosian Eichler mass `1/60` (numeric, `golden_icosian/`);
  - one-step definite quaternion theta lifts (`theta_lifts/NOTES.md` §2: "none of these is a lift to rank `d ≥ d₀` or a
    chain of lifts").

  None is on unitary groups, Hermitian lattices over CM fields, or Poincaré series, and none gives a family.
- So there is no route from our record to either input. The record's own routes end at RH-strength inputs that nothing
  proves (`plans_2026-11-21/dag_pass/PASS.md`). This route ends at `VWin` and `HypsAlt`, which their tree proves from
  157,604 and 112,385 modules (161,635 together, 144,359 not built here).

## What the two inputs rest on in their tree (Tom: "can you think harder")

Read from their Lean, statements and short term-mode proofs only.

- **The whole proof** is `everyCharacter := everyCharacter_of_row galoisLocalGlobalStrong_recParameter`
  (`CharacterBoxes/MainConclusion.lean`). `everyCharacter_of_row (h : Row0b …)` is
  `every_character_of_literature_of_vWin ⟨h, recTExists, h⟩ (vwin_of_row h)`.
- **`Row0b`** (`Foundations/GaloisRepresentations/TypeConditions/WeightsConjBis.lean:69`): for every CM field `E`, prime
  `l` and `a ≥ 1`, every regular algebraic polarized cuspidal `π` on `GL_a(E)` has an `l`-adic Galois representation with
  local–global compatibility (`PropsB`). This is the Harris–Lan–Taylor–Thorne / Scholze theorem. Their proof is
  `galoisRepresentations_of_thetaLift tLiftK` (`…/IntegralStructures/RowSrc.lean`).
- **`VWin`** is `vwin_of_row h` (`…/DenseThresholdCases/VwinOfRow.lean`), which is
  `automorphic_window_of_inputs (OpenImageCondition.mk h) baseChangeN h` (`TopMainZj.lean:71`), which is
  `v_window_of_depth_zero_residual_bc_cm O bc gal (cm_abelian_inputs_from_literature O)`. So the Ш bounds come from `Row0b`
  through CM abelian inputs, base change (`BaseChangeIsobaricN`) and a depth-zero residual step.
- **`HypsAlt`** comes from `nonempty_hyps_definite_side_of_closed_bound` with the inputs that
  `every_character_of_literature_of_vWin` derives from the same literature record (`Row0b`, `recTExists`).
- **`recTExists`** (`Foundations/LocalLanglands/LocalCentralUnits/RecTExists.lean:20`) is a local Langlands statement.

Import cones (`cone.py`):

| piece | its import cone | contains `RowSrc` (the proof of `Row0b`)? |
|---|---|---|
| `RowSrc`, the proof of `Row0b` | 66,168 modules | itself |
| `VwinOfRow` (`Row0b → VWin`) | 157,604 | no (53,071 modules shared with `RowSrc`'s cone) |
| the `HypsAlt` supplier | 112,385 | no (40,783 shared) |
| `RecTExists` | 26,673 | — |

So the step from `Row0b` to `VWin` takes `Row0b` as a hypothesis and still has the largest import cone. How much of each cone
the proofs actually use can be read only from built modules.

Against our record:
- no Lean statement of ours gives `Row0b` or any case of it;
- nothing gives base change, local Langlands or Galois cohomology;
- the FLT tree's Galois representations are definitions, with its theorems taken as hypotheses
  (`plans_2026-11-19/flt_ramanujan`).

What `TopShape` leaves is therefore four published results of the Langlands programme and their derivations: Galois
representations for cuspidal `GL_a` over CM fields, base change, a local Langlands statement, and the Ш bounds and families
built from them. None is in our record.

## What the compiled construction gives the Kerr picture and the ergosphere touch (`TopKerr.lean`)

Tom: "what connections do we get from what we downwleod and how does it help the kerr diffinention", "and what do we
prove about the structur and the ergosphere touching".

`TopKerr.lean` (namespace `RH.AlpoTopKerr`), built by `build_kerr.sh`:
- the script first compiles `TopDoor.lean` and the record's `kerr_of_rh/KerrOfRH.lean` into `.lake/alpo_topshape_scratch/`;
- it imports the sealed `Vendor.Whole.Nov16.TouchStep` and `Vendor.Whole.Nov16.Bootstrap`.

`TopKerr.out`: no errors, and all five printed declarations are on `[propext, Classical.choice, Quot.sound]`.

From `VWin` and an inhabited `HypsAlt` (the two inputs the compiled `TopShape` leaves):
- `kerrPicture_of_vWin_hyps`: the record's whole `KerrPicture`, through `kerrPicture_of_everyCharacter`;
- `touch_step_of_vWin_hyps`: the step across the ergospheres' touch at every rung `n ≥ 2`, `rh_iff_touch_step`. Positivity
  on the pole-free windows of level `n` gives `0 ≤ weilForm n g` for every smooth even pole-free `g` vanishing beyond
  `touch (n + 2)`.
- `stretch_residual_of_vWin_hyps`: the residual at every touch ratio `touch (n + 2)/touch (n + 1)` is nonnegative,
  `rh_iff_stretch_residual`.
- `widen_core_ge_three_of_vWin_hyps`: the live path's open statement at every `n ≥ 3`, through the sealed `AlpoClose`.

With no hypothesis, `green_kerr_degree`: their Green classification (`TopShape`'s explicit hypothesis, proved here) with
the cuspidal degree written on the Kerr hole of the prime `g`. Its factors `g^i − 1` are `(2 r₊)^i − (2 r₋)^i` for the
horizons `r₊ = g/2`, `r₋ = ½` of the record's hole (`M = (g + 1)/4`, `a = √g/2`, `RH.Bootstrap.Kerr.rung_horizons`).

What was already proved about the touch before this, with no hypothesis (sealed `Vendor/Whole/Nov16/TouchStep.lean`):
- `ergospheres_touch`: `(√(D − 1)/2) · cosh(touch D) = D/4`. At the imaginary polar angle `touch D = ½ log(D − 1)` both
  ergosurfaces of the fold rung's hole are at the radius `M`.
- `isWindow_iff_touch`: a window of level `D − 1` is a smooth even function supported inside that angle.
- `frequency_eq_touch`, `prime_enters_at_touch`: the integer `n` enters the prime sum at `log n = 2 · touch (n + 1)`.
- `one_lt_touch_ratio`: the touch angles grow from rung to rung.

The compiled construction changes none of these and does not change the Kerr definition. What it adds is the positivity
across each touch (the step and the residual), conditional on `VWin` and `HypsAlt`.

Added 2026-11-22 (Tom: "what else can we prove though about heck frequencies when they touch"), in `TopKerr.lean`:
- `two_sqrt_pow_sinh`;
- `green_degree_touch`: Green's cuspidal degrees as `Π_{1≤i<d} 2 g^{i/2} sinh(i · touch (g + 1))`.

`TopKerr.out`: all 7 printed theorems on standard axioms. The cusp-side theorems at the touch are in
`plans_2026-11-22/hecke_touch/`.
