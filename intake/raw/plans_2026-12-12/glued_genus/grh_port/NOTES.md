# grh_port — grh-compact's Chebotarev, compiled on our pin

Tom, 2026-12-12: "you can copy and past and run the lean mcp tools to repair", then "grab it". Purpose: the Chebotarev
step of the descent hypothesis `QuadraticDescent` (`../UnitaryTransfer.lean`, `../NODES.md`).

## What was copied, and from where

`src/` holds the 80 files of the import cone of `Lib.ClassField.Chebotarev.FrobeniusFilter` (638 KB) from
lsernau/grh-lean @ `72fead102f663d5c7a407964a13dc0cf9d977207`, folder `grh-compact/src/`. The repository's `NOTICE`:
"a rewriting of Levent Alpöge's Lean proof", Copyright 2026 Anthropic, PBC, Apache-2.0 (licence and notice in
`../upstream/grh-compact/`). Paths are kept, so module names stand (`Lib.…`). `MANIFEST.sha256` lists the files as copied,
before the repairs. The cone was computed from import lines (`grh-compact/src` is 794 files; the rest was fetched into a
session scratchpad and not copied).

CLAUDE.md asks that a file be read end to end before it is pulled in. These 80 files were not read: Tom asked for the
copy. In place of reading (the precedent of `plans_2026-11-21/alpo_topshape`), every file was scanned for `#eval`,
`run_cmd`, `run_elab`, `run_meta`, `initialize`, `unsafe`, `@[extern`, `implemented_by`, `axiom`, `native_decide`,
`skipKernelTC`, `sorry`, `partial def`, `opaque`, `elab`, `syntax`, `elab_rules`, `macro_rules`, `macro` and `import Lean`.
None occurs.

## Build

`lake env /usr/bin/python3 -I intake/raw/plans_2026-12-12/glued_genus/grh_port/build.py 10` (adapted from
`alpo_topshape/build.py`). It compiles each module with `lean -o` into `.lake/grh_port_scratch/`, in import order, with
grh-compact's options (`--tstack=400000`, `autoImplicit=false`, `relaxedAutoImplicit=false`, `maxSynthPendingDepth=3`,
`maxHeartbeats=4000000`). It is restartable, and writes `build_status.txt`, `build_times.tsv` and `build_failures.log`.
Result: **80/80 built**. A cold build takes about 4 minutes on 10 jobs.

`AxiomsCheck.lean` / `.out`: `chebotarev` and `dense_of_mostFrobenii` are on `[propext, Classical.choice, Quot.sound]`.

## The repairs (grh-compact pins Lean v4.35.0, Mathlib `56a00585`; ours v4.33.1, `0df444a`)

Every change is marked `-- PORT:` (20 lines). Proofs only; no statement changed.
- `Lib/General/LinearAlgebra/Base.lean`, the root of the cone:
  - two names dropped from `attribute [instance …]` lists (not at our pin);
  - shims for later names: `dite_eq_left`/`dite_eq_right` (= `dif_pos`/`dif_neg`), `ite_eq_left`/`ite_eq_right`
    (= `if_pos`/`if_neg`), `Matrix.linearIndependent_col_iff_isUnit`, `multiplicity_eq_zero_of_not_dvd`, and
    `AddMonoidHom.`/`AddSubgroup.tendsto_coe_cofinite_of_isDiscrete` (= `…_of_discrete`).
- `ColumnLattices.lean`: one `dite_eq_right` unfolded by hand (`liftIntegralFn` did not unify).
- `CoprimeValuation.lean`: `valuation_liesOver` applied with `ramificationIdx'_eq_ramificationIdx` (our pin states it with
  `ramificationIdx'`).
- `GaussSumSign.lean`: `exists_int_iff_exists_rat` reads `x = q` at our pin (`E` for `E.symm`).
- `AdeleNorm.lean`: `spanSingleton_mul_spanSingleton` for `← map_mul`.
- `AdeleNorm`, `AdelicModulus`, `HeckeContinuation`, `ArtinMapAtPlace`, `AlbertBrauerHasseNoether`: references to
  `WithZero.inv_exp` removed. It is a later simp lemma that these files switch off; at our pin `exp_neg` already points
  the way they restore.

The Lean MCP's language server cannot see these modules (they are not on the project's Lean path), so the repairs were
made from the compiler's output, with goal states printed by `trace_state` where needed.

## What it gives

`chebotarev` (`FrobeniusFilter.lean:22`), existence form: for a number field `K`, a nonempty open `W ⊂ Gal(Ω/K)`
(`Ω = AlgebraicClosure ℚ`) and a finite set `S` of places, there is a place `v ∉ S` of prime norm and a place `A` of `Ω`
over it all of whose Frobenius elements (`IsFrob A q σ`: `σ` in the decomposition group of `A`, and
`v(σx − x^q) < 1` when `v(x) ≤ 1`) lie in `W`. With it, `dense_of_mostFrobenii`: Frobenius elements at almost all
degree-one primes are dense.

## Used by

`../Intertwiner.lean`: `IsTraceNondeg.exists_conj_of_trace_eq` (Brauer–Nesbitt), `IsTraceNondeg.comp`,
`IsTraceNondeg.hasSemiprimeSpan` (`Lib/GaloisRep/Pseudocharacter/SemisimpleReps.lean`, read end to end).
`../FrobBridge.lean`: `isFrobeniusAt_of_isFrob` (their `IsFrob` to our `IsFrobeniusAt`), `chebotarev_frob` (Chebotarev
for our Frobenius elements), `trace_eq_of_frob` (traces determined by Frobenius traces), all on the standard axioms.

## Next

The second half of `QuadraticDescent` is not in grh-compact: semisimple representations with equal traces are conjugate
   (`Pseudocharacter/SemisimpleReps.lean`, `exists_conj_of_trace_eq`, a 4-module cone), then extending from an index-2
   subgroup to `Gal(ℚ̄/ℚ)`.
