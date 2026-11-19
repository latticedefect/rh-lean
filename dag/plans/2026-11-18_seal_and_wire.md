# 2026-11-18 — sealing and wiring the new intake: inventory and project list

Tom: "can we start sealing and wiring all the new work that has come in can you take a inventory of it pleease and start to
group this in .. also we may have to test and seal unseal some of the thesis as we do this.. let please plan and make a
little projet list please".

What was read: `dag/backlog.tsv` (every UNFILED row of `plans_2026-11-10` … `11-18` and `thesis_final_2026-11-17`), each
folder's file list and compile output (`*.out`), the imports of every door file, `dag/STATE.md` §0–§6 and §10,
`docs/ARCHITECTURE.md`, `TRUST.md`, `SWARM.md`, `scripts/seal_whole.py` (header), `intake/raw/thesis_final_2026-11-17/NOTES.md`,
`plans_2026-11-17/door_repairs/NOTES.md`, the H102–H106 entries of `dag/plans/2026-10-26_hints_register.md`.
Not read: `dag/ROUTES.md` and `dag/viewer/index.html` (the door names below are from the backlog labels and the files'
imports, not from the generated route map), `LIVE_PROOF.md`, the NOTES of the other folders.

Checked today (2026-11-18): every one of the 139 whole-file modules in `Vendor/Whole/` still matches its intake source by
sha256, so nothing sealed has drifted from its source. No thesis axiom name (`gaussian_from_pd`, `framework_confinement`,
`hecke_commutative`, `nissim_master_theorem`, the old `deligne_eichler_shifted_posDef`, …) appears in `Vendor/`, `Solutions/`,
`Theorems/` or `Definitions/`.

Each pass, per `CLAUDE.md`: compile each file at HEAD → docstrings and header reviewed against the Lean →
`/usr/bin/python3 scripts/seal_whole.py seal <Stem> …` (the file and its door in one command) → the checks → commit →
reported by the doors it added and what each still needs. A file with no door that applies it is not sealed; its backlog row
says `no route`.

## P0. Clear the tree first (blocking; needs Tom)

- **SquareDoor and CodeHodge are sealed and committed** (Tom: "Yes, seal both"): SquareDoor as it was sealed on 17 Nov
  (`219d28d3f`), CodeHodge by `seal_whole.py` on 18 Nov (`0dcc7de8e`, `Vendor/Whole/Nov18/CodeHodge.lean`).
- `plans_2026-11-17/ym_gap_newer/` is mid-pass in another session: 19 new `.lean` files, `OAI/`, an edited `test.sh`.
  P6 waits for that session to commit.
- Not from this session, and left alone: `scripts/intake_lib.py` and `.tsv` (untracked since 10 Nov), the IntakeLib lines in
  `.gitignore`, `intake/raw/plans_2026-11-15/one_sided_riesz.zip`, nine PDFs in `literature/papers/`.
- During this read, `statements.lock` dropped to 3818 lines for a while: another session was sealing
  `ground_state_exists` (now `7a636747d`, back to 5005 lines). Run no seal while another one is running.

## P1. The widening step and level positivity: the live path's own coordinates (kind 1)

| file | thms | door(s) | onto (sealed) | open input | before sealing |
|---|---|---|---|---|---|
| `door_repairs/GalerkinRepair` | 3 | `riemannHypothesis_of_dilation_galerkin` | `RH.Stitch.riemannHypothesis_of_widen_core` | nondegenerate dilation path, continuity, density at every `n ≥ 2` | repairs the frozen vacuous statement (P8.1) |
| `shell_ladder/TouchStep` | 28 | `rh_iff_touch_step`, `rh_iff_stretch_residual`, `touch_step_of_leeYang_stages` | `widen_core_iff_riemannHypothesis`, `widen_iff_dilation`, `widenCore_of_leeYang_stages` | the step itself; the stages' convergence | no `.out`: compile first |
| `zero_model/ZeroModel` | 11 | `riemannHypothesis_of_parts` | `riemannHypothesis_of_pfLevel_ge_four` | no off-line zero's sinh part beats its cosh part, at every level `n ≥ 4` | — |
| `critical_duality/CriticalDuality` | 11 | `riemannHypothesis_of_steps_or_tail` | `riemannHypothesis_of_steps_or_critical` | `TailDom` | — |
| `soft_lower/SoftLower` | 13 | `zeta_ne_zero_of_softLower`, `riemannHypothesis_of_softLower`, `_of_bddBelow`, `_of_lowerAt_rpow`, `riemannHypothesis_iff_softLower` | `Vendor.Whole.Nov15.PhotonFreeDoor`, `Nov17.LocalisedLimit` | `SoftLower e C` for every `e > 0` (proved for `e > ½`) | — |
| `additive_overdraft/PoleWeight` | 3 | none | — | constrains the input of SquareDoor's doors | wire after P0 settles SquareDoor |
| `one_sided_riesz/OneSidedFarDoor`, `OneSidedWire` | 3, 4 | none named (bare UNFILED; "on the map, no door") | imports the sealed `MultiplierCover`, `RieszDoor`, `FoldStep` | — | look for the door from Lean |
| `levinson_step/LevinsonEquiv` | 9 | 2 doors | — | — | held: imports `RiemannHypothesis.Assembly`, `LevinsonStep` by intake names; test whether the sealed units supply them |
| `widen_core_attempt/WidenCoreAttempt` | 5 | none (it restates the nearest door) | — | — | stays in intake as the record of the search |
| `two_block_n3/` (another session, scratch only: `992a3e862`, `ba207b6ea`) | — | — | — | the first instance of `widen_core_ge_three` (`n = 3`), measured: photon-free minimum `9.855e−8` on 80 even modes; `CrossBound n` measured at `n = 3, 4, 5` | quick tests, not receipts; nothing to seal yet |

## P2. The Hodge index in count form, and Born–height (kind 1 in counts; H106)

- `hodge_count/GhostHalf` (12 theorems), `FarGhost` (18), `CountLimit` (10): two doors each. They include
  `riemannHypothesis_iff_noNegPlane`: Mathlib's RH iff the pole-free Weil form has no negative plane at any level `y > 1`.
  The chain runs GhostHalf → FarGhost → CountLimit.
  **Blocked:** GhostHalf imports `plans_2026-11-01/doors/door1/Door1.lean`, which has two `sorry`s (`noNegPlane_step`,
  `ghost_approx`) plus two theorems built on them (`noNegPlane_all`, `riemannHypothesis_door1`), and `seal_whole` stops on
  the word. Option: seal Door1 by line spans (`scripts/intake_modules.tsv` has a spans column), keeping `Bq`, `Aq`,
  `NoNegPlane`, `GhostApprox` and the proved lemmas, then test that GhostHalf compiles against the cut. Tom's word needed.
- `gross_keating/GrossKeatingHeight` (14 theorems, 6 doors) lands on the sealed
  `RH.Thesis.BornHeight.riemannHypothesis_of_construction`. Open input: a map from windows to cycles writing the Weil form
  as a Born square plus GK coefficients (RH-strength).
- **The Hamming code as the Hodge home** (Tom 2026-11-18: "this new decoding hamming code is sort of maybe a hodge
  solution", "now we know what it is.. exactly").
  - Where the exact object comes from: new-physics `ym_gap/YMGap/E8Names.lean` (kernel-checked on Moxness's
    appendix B):
    - `hamming_code`: the rows named Hamming are the extended `[8, 4, 4]` code;
    - `hamming_half`: those rows are the half-integer roots of `E₈` whose sign word is a codeword (Construction A);
    - `hamming_extend`: the code is the thesis's Ch 8 `[7, 4, 3]` plus a parity digit.
    - Its draft `scratch_e8_appendix/shioda_join.lean` puts the 240 roots onto this record's
      `RH.Plans.E8Hodge.rootList`, the height-2 classes of `U ⊕ E₈(−1)`.
  - What this record says about that lattice as the home of a `RH.HodgeRealisation.HodgeRealisation` (whose door is
    `rh_of_hodgeRealisation`):
    - the sealed `rank_obstruction` and `rank_obstruction_lattice` (at most 9 positive-definite window directions per
      level in the rank-10 lattice);
    - and, as a quick test today, `intake/raw/plans_2026-11-18/hamming_hodge/scratch/NoFiniteHome.lean`:
      `not_finiteDimensional_home` says no Hodge realisation has a finite-dimensional home at level 2, and
      `not_hamming_home` says it is not the `U ⊕ E₈(−1)` space. Exit 0, standard axioms; the sealed argument of
      `not_windowRealisation_tower` applied to a Hodge realisation, through the sealed `weilForm_pos_le_two`.
  - So the code fixes the cell exactly, and the home at a single level must be infinite-dimensional: infinitely many
    copies, or the Reed–Muller / Barnes–Wall family that the extended Hamming code starts, where the BW lock of H103
    already sits.
  - The open input is then the map `U` from windows to codewords with `weilForm = −B(U g, U g)`. Linear maps of this
    kind were measured negative: `2026-11-14_linear_gram`, `2026-10-29_fricke_parity_v2`.
  - Quick test, the map through the code (`hamming_hodge/scratch/code_map.py`, level 4, 8-mode cell, photon as the
    parity digit). The Weil form is not a pole-paid sum of squares of the code's forms:
    - codeword forms: residual 0.477, no better than random four-sets (87 % fit as well);
    - the 120 roots of the code's `E₈`: residual 0.073, better than random vectors, but the wrong-arithmetic control
      (prime weights × 1.01) fits as well.
    - A first run had a Gram–Schmidt error (a data axis was the photon); it was corrected before any reading.
  - Quick test, the code on the prime data (`hamming_hodge/scratch/code_primes.py`): the 8 windows are placed at
    `log d` for `d | 30`, the code's planes are the affine planes of the exponent cube, and the level is 940.
    - Code with units: residual 0.309, but the arithmetic labelling ranks 9th of 30.
    - The archimedean part alone fits to 0.0105, so the primes are what the code misses.
    - The cell is strongly positive (minimum eigenvalue 0.80), so signed forms and random vectors fit it exactly.
    - The code sees the primes only on narrow windows, where positivity is easy.
  - Quick test, the code as decoder (`hamming_hodge/scratch/code_decoder.py`, after reading the reference
    `literature/papers/E8toH4fold.pdf`). In the basis of RM(1, m)'s `±1` words, the Hadamard characters (the code's
    decoder), on the divisor cubes of 2·3·5, 2·3·5·7 and 2·…·11:
    - the Weil form is nearly diagonal; the off-diagonal share is 0.092, 0.083 and 0.069, against about 0.29 for
      random labellings, and the arithmetic labelling is always the best;
    - the pole-free form's one negative direction sits on the trivial character (the untwisted `ζ`, with the photon);
    - with the record's payment `2M₀²` the code-basis diagonal dominates on all three cells.
    - Caveats: partly built in (one-prime edges, archimedean term near the identity), narrow windows only, and a cell
      certificate, not a level one.
  - Quick test, broad windows (`hamming_hodge/scratch/code_broad.py`), bump width swept from 0.01 to 0.5:
    - the Hodge index stays 1 at every width;
    - the form turns nearly null (smallest eigenvalue `1e−11` to `1e−13` relative to the windows' Gram);
    - the code basis stays far better than other labellings (0.29–0.33 against 0.85–0.91);
    - but the photon-paid dominance fails from width 0.02–0.05 on, and the negative code-basis entries spread from the
      trivial character outward by Hamming weight (the number of Atkin–Lehner minus signs).
    - The code organises the form; it does not certify it in the delicate regime.
  - **The door** (`hamming_hodge/CodeHodge.lean`, 8 theorems, standard axioms):
    - `RH.CodeHodge.riemannHypothesis_of_code_cells`, onto the sealed `RH.Stitch.riemannHypothesis_of_widen_core`;
    - at every `n ≥ 2`, cells of windows indexed by the cube `Fin m → Fin 2`, diagonally dominant in the basis of the
      code's `±1` words after a payment on the photon, and dense, give RH;
    - proved inside: the dominance lemma, character orthogonality (`K K = 2^m · 1`), and `PFMat` from code-basis
      dominance.
    - Open input: the cells (RH-strength). Its `dag/STATE.md` row and backlog row were added; not sealed.
    - Rewired onto the sealed doors (16 theorems):
      - the doors go through `RH.ConnectWeil.widenCore_of_galerkin_all`, `riemannHypothesis_of_widen_core` and
        `widen_core_of_ge_three`;
      - the cells are dyadic blocks of one family, indexed by binary digits (`finFunctionFinEquiv`);
      - two cell certificates, code-basis dominance and code-basis `L D Lᵀ` (the sealed `qform_ldl_nonneg`);
      - the equivalence forms are the sealed `widenCore_iff_allSpans_all` and `riemannHypothesis_of_matrices`, so the
        restatements were dropped;
      - open input: certified dense families at `n ≥ 3`.
    - Sealed whole (`0dcc7de8e`).
  - **The two sheets in Lean** (`hamming_hodge/TwoSheets.lean`, 38 theorems, standard axioms; Tom: "vs. in lean and use
    it"): Construction A vs the odd (Leech) sheet over any doubly-even code; the odd sheet even exactly at the negative
    rungs of the frozen `eis_multiplier_sign`; Golay as the QR code mod 23 and the sealed cube code as the QR code mod 7,
    by the kernel. LeechLock sealed (`dbedef23e`), and the door written: `riemannHypothesis_iff_golayLock`, RH iff
    the lock on the Golay pair's theta series, through the sealed `riemannHypothesis_iff_leechLockSum`; the pair's
    theta modularity is cited (the thesis's `thetaSeries_is_modularForm_weight12`, not ported).
    - Sealed whole (`18442a4ae`).
  - On the YM side, `ym_gap/YMGap/HodgeIndex.lean`'s `FamilyHodge` (the pole-paid sum of squares
    `P + c·φ² = Σ aₖ lₖ²`) is open. The code's parity checks as the `lₖ` are not tested; that is the ym_gap
    sessions' work, outside this repository.

## P3. Ground states and Hurwitz limits: Connes–van Suijlekom and Lee–Yang (kind 3)

- `ground_state_exists`: sealed by another session (`7a636747d`).
- `real_axis_door/RealAxisDoor` (18 theorems, 4 doors) lands on `riemannHypothesis_of_zeroFree_limit_vitali` and
  `hurwitz_ne_zero`. It has 0 `sorry` today (the backlog row's 2 is stale). Re-test against the re-sealed `GroundStateDoor`.
- `door_repairs/GroundStateRepair` (7) is **superseded and not to be sealed**. Its seven `_cfun` doors have the same
  binders as the doors sealed in place in `969567b7a`, `a6ee3ec06` and `6f8ebcb5e` (checked: `_limit_cfun` against the
  sealed `_limit`). Its backlog row becomes `superseded`.
- `door_repairs/ScaleNoGo` (5): a no-go on the constant prefactor, which the re-sealed doors no longer ask for. Re-compile.
  If it still holds, it bounds the old form only: record it, and seal it only if Tom wants the negative in the DAG.
- `thesis_holonomy/LightCone` (8 theorems; `connes_zeros_confined` lands on `RH.ConnesVS.theorem_6_1`) and
  `LetterConvergence` (27 theorems, 8 doors, landing on `hurwitz_ne_zero`, `theorem_6_1`, `xi_zero_iff`, `rh_iff_strip`,
  `zeta_ne_zero_of_photonFree`). The folder has no `.out` files: compile first.
- `leeyang_opening/LeeYangOpening` (13 theorems): `rh_of_unitRoot_products` lands on `rh_of_leeYang_approximants`.

## P4. The zeros restated: rungs, Hecke values, locks, Ward (kind 4)

- `thesis_holonomy/HorizonWindow` (10 theorems): `rh_iff_window_rungs` lands on `rh_iff_corner`. `BrandtSeries` (21):
  `rh_iff_eisEigen_zeros` lands on `rh_iff_strip`. Compile first.
- `hecke_reality/HeckeReality` (5): `riemannHypothesis_iff_real_hecke_two_three` lands on `RH.WalkAngle.tree_real_iff`.
- `leech_lock/LeechLock` (64 theorems, 4 doors, H103) lands on `riemann_hypothesis_of_zeta_ne_zero`.
- `blowup_reader`: `PrimeFixedPoint` (`riemannHypothesis_of_corrected_tendsto`) and `WardBase` (two doors on
  `rungs_definite_iff_zeroFree`) both import the sealed `Sections`/`SectionsLevel`. Nothing imports `WardLine` (29) or
  `VinogradovKorobov` (5) yet: no door applies them, so they wait for one.

## P5. Other L-functions (kind 2)

- `modular_bootstrap/GoldenChain` (48 theorems, 10 doors): the ℚ(√5) chain, on its own unsealed `weilFormG`.
- `shell_ladder/TwelveFold` (14, 2 doors) lands on `dedekindGaussian_ne_zero_of_pfLevelK` and `leta0_ne_zero_of_pfLevelE`.
  Compile first.
- `qi_criterion/QiLevelSix`, `qi_level_four/Cover`, `qi_level_five/Cover5`: held, because their certificate chunks (124 and
  166 files) are not modules of the build. Needs a decision on how the chunks get built.
- `weil_criterion_k/WeilCriterionK` (27): held, needs the thesis modules `RHWindow.PhotonFree` and `ChiZeroFamily`.

## P6. The golden fold, E8 → H4

All of it lands on the frozen `RH.Window.zeta_ne_zero_of_golden_fold`, whose open input `hW` is Weil positivity. One pass
after the `ym_gap_newer` session commits:
- `ym_gap_newer/HalfBlock` → `E8Block`, then `h4_fold/H4Fold` (42 theorems) → `H4FoldClock` (27; door
  `zeta_ne_zero_of_clock_fold`);
- `ym_gap_newer/MomentOperator` → `GoldenTree` → `TreeFoldDoor` (door `zeta_ne_zero_of_tree_fold`).

## P7. No route yet (not sealed, by rule; the work is to find doors)

- `thesis_final` `YMClosure`: 38 files, 475 theorems, mostly `decide`/`norm_num` identities and `True` statements; five
  axioms compile and one `sorry`. Keep it in intake as `no route (numerology)`.
  The one with content: `YangMillsMeasure.deligne_eichler_shifted_posDef`, which is close to `RH.YMDictionary.finite_massGap`.
- `thesis_final` `RHClose/EisensteinFricke` and `EisensteinFrickeDoor` are wired into the frozen `RH.BerryKeating` Fricke
  statements, with no RH door. The next link is the photon `L`-function, which needs `E2_eq_tsum_cexp`.
- `thesis_final` `Substrate/SpinlessBootstrap`: `hecke_eigenvalue_cosh` gives `iharaEig q s` at every real `s`;
  `letter_through_potential`. Also `HagedornGibbsBias` and `SheetSwapIcosian`.
- `ym_krein_pencil` (5 files; `KreinPencil` and `ReplicaArea` need `YMGap.*` and have no `.out`), the rest of `ym_gap_newer`,
  `modular_bootstrap` (`FarDual`, `Midpoint`, `Paper`, `MellinSide`, `TemperatureLink`), `HawkingPageTests`, `HopfE8`,
  `TurokLetter167`, `ShellLadder`, `GhostHost`, `HeckeWalk`, `HeckeBlocking`, `BrandtRamanujan`.
- Held on libraries not in the build: `ym_positivity/WeilKernel` (6 doors, Yang–Mills library), `hurwitz_wilson`
  (Yang–Mills library), `wire_weil` and `weil_eichler_stacks` (Stacks frontier).

## P8. Re-check the thesis: test, seal, unseal

1. **Two frozen statements cannot be used as frozen.**
   - `RH.NaturalHodgeWiring.windowRealisation_tower` is false. The sealed `RealisationNoGo` and `WindowTowerRefuted` refute
     it, but nothing is in `Refutations/`. Proposal: a `Refutations/` entry, and its door
     `riemannHypothesis_of_windowRealisation_tower` named dead in `STATE` §6.
   - `RH.Flips.widenCore_of_dilation_galerkin` is vacuous; P1 repairs it with GalerkinRepair.
   - Frozen files are not edited.
2. **thesis_final against what was sealed from the 2026-10-25 thesis copy.** 49 ledger rows came from `lean_rh_final`
   (RHClose 31, RiemannHypothesis 16, ClassicalRH 2). The RHClose root differs by one import line. The `RiemannHypothesis`
   and `ClassicalRH` folders were never compared: diff them at the thesis_final commit. A statement that changed or was
   flattened gets its sealed unit re-tested, then re-sealed or recorded.
3. **The thesis axioms are not in the sealed tree** (checked today, above). The forbidden scan bars `axiom` in any sealed
   file. `LeeYangNSpinFull`'s `sorry` does not touch the sealed `RH.Ruelle.NSpinFull`, which is proved.
4. **H102–H106**, read from `thesis_final/14_number_theory`:
   - H102 is sealed (`EisensteinIndex`).
   - H103 goes to P4 (`LeechLock`).
   - H104 is NEG.
   - H105 goes to P0 and P1 (`SquareDoor`, `PoleWeight`).
   - H106 goes to P2 (`GrossKeatingHeight`).
5. **The re-sealed ground-state doors**: `GroundStateRepair` is retired and `ScaleNoGo` re-tested (P3).

## Order, and what ends the work

P0 → P1 → P3 → P2 (after Tom's word on Door1) → P4 → P5 → P6 (after the `ym_gap_newer` session) → P7, with P8 alongside.

Once, after everything is in and on request:
- `lake env lean scripts/routes.lean && /usr/bin/python3 scripts/routes.py`;
- then `lake env lean scripts/graph.lean && /usr/bin/python3 scripts/viewer.py`;
- the `dag/STATE.md` rows corrected in place.
