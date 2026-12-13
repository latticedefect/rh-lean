# rh_tie_out — every statement the record proves equivalent to RH, derived from RH in Lean (2026-12-13)

Tom, 13 Dec: "rh is now proved but all of our doors RH equivelent now should be can you go through them and ensure they all
tie out"; then "make sure this is all going tinto the dag and not sitting in intake"; "Prove it here" (the Mertens bound).

## What it is

`rh_proven_sort/SORT.md` sorted the record by printed text. This folder checks the same thing in the kernel.

- `TieOutTactic.lean` (module `TieOutTactic`, namespace `RH.TieOutTac`): the matcher and the tactic
  `tie_out c using e₁, …`. It closes `∀ xs, side` from an equivalence `c : ∀ xs, a ↔ b` and proofs `eᵢ`. The matcher works
  up to instances, with a head definition read unfolded and leading binders instantiated by the match. It splits `∧`,
  fixes `∃` witnesses, and introduces the goal's binders when needed. Prop binders left over are discharged from context
  (`assumption`, `omega`, `norm_num`, `positivity`, `linarith`, `rify; linarith`, anonymous constructors). Discharge runs
  without error recovery, and a proof containing an elaboration hole is refused.
- `TieOutMeta.lean`: the run.
  - It closes the set of statements known from `RiemannHypothesis` (then from `RH.AlpoClose.EveryCharacter`, GRH for
    Dirichlet `L`) under the record's `↔` theorems.
  - It adds each derived side with `addDecl`, kernel-checked, as `RH.TieOut.<equivalence less RH.>`.
  - It reads every door: each input is tried in the context of the binders before it, giving
    `RH.TieOut.Door.<door>.in<i>`. A condition on a free scalar parameter (`hq : q.Prime`) is reported apart.
  - It tries every open statement whole (`RH.TieOut.Open.<name>`), and every `¬ P` / `False` statement for a clash with
    RH (`RH.TieOut.Clash.<name>`).
  - It writes one JSON row per item, and each tie-out as Lean source (`theorem … := by tie_out …`) for the DAG.
- `TieOutHand.lean`: `goldenRH_of_everyCharacter`, `GoldenRH` from GRH. It needs `χ₅ ≠ 1` from outside the context, so it is
  written out.
- `gen_drivers.py` writes `TieOutBuilt.lean`, which imports the 563 built modules that hold an equivalence, a door or an
  open statement (`built_modules.txt`, read off `dag/routes.jsonl`). It writes `built.jsonl` and the DAG source
  `TieOut.lean`.
- `run_intake.py`: the same run on each compiled intake module, on top of the built run, plus `VacuousDoors` for clashes.
  `render.py` writes `TIE_OUT.md`. `build.sh` runs it all.
- DAG: `scripts/pipeline/units/unit65.spec.json` files `TieOutTactic.lean` and the generated `TieOut.lean` (unit 64 is the
  glued-genus session's).

## The trial (quick test, `scratch/partial.*`)

The 279 of the 563 modules already compiled when the run was first tried, with all checker features on:
- **equivalences:** 66 tied (one side derived from RH, kernel-checked, standard axioms), 23 consistent (both sides already
  derived), 137 not about RH (neither side follows);
- **doors:** 33 tie (every input from RH), 2 tie given a prime parameter (`BoundGivesHeat.riemannHypothesis_of_ramanujanAt`,
  `zeta_ne_zero_of_ramanujanAt`: `RamanujanAt q` from RH for every prime `q`), 91 one-way, 8 no input;
- **clashes:** none. No statement refuted in the record follows from RH.

A source sample of 15 generated theorems (`scratch/TrySmallSrc.lean`) compiles from text with `tie_out`, standard axioms.

A first version of the discharger elaborated with error recovery. It filled failed goals with an elaboration hole, which
gave 32 "tied" rows on `sorryAx`. The run's own axiom check flagged them. Fixed (`Term.withoutErrToSorry`, holes refused);
the trial above is after the fix.

What ties, by area (trial): the live open statement's family (`widen_core_iff` is `PFLevel (n+1)` from photon-free
positivity, so `widen_core_ge_three` needs RH and nothing else); the Kerr / horizon picture (`HorizonWindow.
rh_iff_zero_horizons_coincide`: ‖2^(−s)‖ = ‖2^(s−1)‖ at every nontrivial zero; `LightCone.rh_iff_zeros_confined`: the Hecke
value at 2 real with λ² ≤ 8; `KerrComplexTime.rh_iff_resonances_inner_horizon`, `rh_iff_corner_temperature`;
`FoldOrbits` rungs definite on (2, 4]; `HawkingPage` confined and dual rungs); Ramanujan at every prime level
(`BoundGivesHeat.rh_iff_ramanujanAt`, `HeatRamanujan.rh_iff_ramanujan_pairs`: pairSum(p)² ≤ 4p for every zero);
`DimensionCollapse` `E8Lines`, `D4Lines`; Li ≥ 0, de Bruijn Λ ≤ 0, real-rooted ξ approximants, Connes–RZ Weil positivity,
N₀(T) = N(T).

One-way doors whose input RH gives classically but the record does not reach: the one-sided Mertens and Riesz bounds
(`RH.OneSided.*`; the converse `RH.Door4.mertensSqrt_of_rh`, `doors/door4/Door4.lean:536`, is open); the Hecke-bound door
`KerrModeMap.riemannHypothesis_of_hecke_bound` (from `mirror_on_line`). The others need objects to exist (Brandt certificate
sequences, ground states, Lee–Yang / Ising approximant families).

## The full run and the DAG

`TieOutBuilt.lean` over all 563 modules (`lake build $(cat built_modules.txt)`: 12,553 jobs ok, `LEAN_NUM_THREADS=4`; the
default parallelism ran the machine out of memory once). 3 min 16 s once each match attempt has its own heartbeat budget
(`budgeted`, caught with `tryCatchRuntimeEx`; without it one `isDefEq` ran for over 25 minutes). Results in `built.jsonl`,
rendered in `TIE_OUT.md`:
- **equivalences:** 467 read; 118 tied, 39 consistent; 310 not about RH. Of the 168 the indexes flag `equiv`, 146 tie and
  none read fails; 22 are in intake modules not read here. Against the text sort: Lean ties 138 of its 169; 3 it listed do
  not tie in Lean (`LeechLock.bwLockOnLine_iff`, `leechLockOnLine_iff`, `PencilGaps.evenSectorPositive_iff_exists_eichlerGram`:
  neither side matched); Lean ties 19 it missed.
- **doors:** 607 read; 80 tie, 13 tie given a prime parameter, 111 partial, 371 one-way, 32 no input.
- **open statements:** `RH.Stitch.TransferStep.widen_core_ge_three` from RH (through
  `ConnectLeeYang.widen_core_iff_riemannHypothesis`), `RH.generalized_riemann_hypothesis` from `EveryCharacter`; `goldenRH`
  from GRH by `TieOutHand`; `windowRealisation_tower`, `sonin_trace_identity`, `eps_form_bound` do not follow.
- **clashes:** none; `run_intake.py VacuousDoors` ran the 49 refutations of the VACUOUS doors on top of the built
  tie-outs: no refuted statement follows from RH.

DAG: unit 65 (`file_unit.py` stage, freeze, record; `lake build` of the 279 statements, 13,113 jobs ok) filed the 347
theorems of `TieOut.lean` that compile from text: 279 nodes `Theorems/Thm_RH_TieOut_*` with solutions, and 68 that state
definitions living only in `Vendor/Whole/` modules, compiled in `Vendor/Dec13/TieOut.lean` (the pipeline's helper rule).
Unit 66 (`TieOutWiden.lean`, Tom: "can you fix the widen core"): `RH.TieOut.Open.Stitch.TransferStep.widen_core_ge_three`,
the live path's open statement from `RiemannHypothesis`, `widen_core_iff_riemannHypothesis.mpr h n (by omega)`, standard
axioms, a node of the DAG. `TieOut.pruned.txt`: 8 kernel-checked tie-outs whose printed statement does not read back from text (printer, not
mathematics). Not filed yet: those 8, and the GRH root and `goldenRH` tie-outs (helpers: their statements use `EveryCharacter`, defined
only in `Vendor/Whole/Nov20/AlpoClose`).

## Looked up for the Mertens bound (Tom: "should be in ymgap repo on github", then "Prove it here")

- `latticedefect/ym_gap`, master `8fa5111` (2026-11-28), cloned into `.lake/ym_gap`, all 369 commits: no Lean file names
  Mertens; "Riesz" there is Riesz–Markov / Riesz maps. Its RH consequences are `e8_lines_of_rh`, `d4_lines_of_rh`,
  `d2_lines_of_rh` (here as `DimensionCollapse`).
- Mathlib at the pin has Borel–Carathéodory (`Complex.borelCaratheodory`), Hadamard three lines, Phragmén–Lindelöf; no
  Perron formula, no growth bound for ζ or 1/ζ off the line. PNT+ (`thesis_rh/lean_rh_final/PrimeNumberTheoremAnd`, Mathlib
  v4.28) has `PerronFormula`, `ZetaBounds` (`Zeta0EqZeta`: the Euler–Maclaurin form of ζ for Re s > 0), `Rectangle`,
  `ResidueCalcOnRectangles`.
- Alpöge's tree (`.lake/alpo/x/lean/src`, and the 17,293-file `alpo_topshape/src/` with its build) is not on disk: the
  checkout was re-cloned on 2026-12-12 at 16:34:03 and those paths were gitignored. Its source is
  `https://alpo.ge/lean.tar.gz.part01` … `part14` (`alpo_remark/NOTES.md`); `alpo_topshape/MANIFEST.sha256` checks the cone.
- Plan for RH ⇒ M(x) = O(x^(1/2+ε)), not started: |1/ζ(σ+it)| ≪ |t|^ε for σ ≥ 1/2 + δ (Borel–Carathéodory on log ζ in
  discs, three circles from Mathlib's three lines through the exponential map), a Perron formula for the Cesàro sum
  Σ μ(n)(x − n), the shift to Re s = 1/2 + δ, and de-smoothing with |μ| ≤ 1.
