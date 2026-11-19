# 2026-11-19 — FLT inputs to the Brandt doors: what is left, and the split between two sessions

Tom: "write up the plan as a file we have two agents working on this". The two sessions:

- **A, `brandt_ramanujan`** (`intake/raw/plans_2026-11-16/brandt_ramanujan/`): the Brandt Ramanujan bound, the FLT
  statement modules `RHIntake.FLTInputs.*`, the 20 vendored statement files.
- **B, `flt_ramanujan`** (`intake/raw/plans_2026-11-19/flt_ramanujan/`): Ramanujan at every level for ym's family, the
  Brandt sites door, the fetched FLT proof closure (`.lake/fltram_crawl_state.json`), the layout and build scripts.

What was read: both folders' NOTES and door files, `dag/STATE.md` rows "Brandt sites and couplings", "Yang–Mills
positivity", "Weil–Eichler" and kind 5, the `RH.BrandtTower` structure. Not read: `dag/ROUTES.md` past its door index.

## 1. Where it stands (all compiled, all on `[propext, Classical.choice, Quot.sound]`)

| piece | Lean | open inputs |
|---|---|---|
| the finish | `RHIntake.BrandtRamanujan.ramanujan_of_toric` (A) | none (no FLT theorem used) |
| the Brandt bound | `RHIntake.BrandtRamanujan.brandt_ramanujan_of_flt` (A): every eigenvalue `μ ≠ ℓ + 1` of `B(ℓ)` has `‖μ‖ ≤ 2√ℓ` | the 18 `RHIntake.FLTInputs.*` |
| `brandt_ramanujan` | `intake/raw/plans_2026-11-16/eichler_shimura/BrandtRamanujan.lean` | `sorry` until the 18 are discharged |
| Ramanujan at every level | `RH.FLTRamanujan.Levels.ramanujan_every_level` (B), into ym's `HalfStepFamily.Ramanujan` | 15 of A's `FLTInputs` + B's `FLTWidthInputs` |
| the Brandt sites door | `RH.FLTRamanujan.Levels.rh_of_flt_sites` (B): the certified levels no longer needed | the same, and **`hconv`** |
| Brandt towers | `RH.CertTower.tower` (58 certified levels): `T 2` certified, odd `T ℓ` a stand-in | — |
| the Yang–Mills door | `RH.YMPositivity.rh_of_brandt_realisations`, `RH.YMDictionary.finite_massGap` on any `BrandtTower` | **realisations converging to the Weil kernel above `7/2`** |

`Vendor/FLT`: 1236 files (the 1217, and 19 of the 20 statement files; the 20th, `Def_AlgebraicCurve_Repartitions`, is
`Vendor/P2M`'s copy by rule P2MDUP). The FLT proofs of the inputs (about 7700 files, about 50 GB built) are not vendored
(Tom: "Statements only (20 files)").

**What none of the tracks below changes.** The open input of each RH door: `hconv` for the Brandt sites (kind 3), the
convergent realisations for Yang–Mills (equivalent to RH). Ramanujan at every prime is an input those doors already had
covered at the certified levels; making it unconditional is cleanup on the Brandt routes, not a step on their open inputs.

## 2. Decisions for Tom

1. **Track 1 (bring in the proofs):** reverses "statements only"; about 7700 files, about 50 GB; needs a memory-guarded build.
2. **Track 3 (a real-data Brandt tower):** optional; independent of decision 1.
3. **The twist:** A read it as `t ↦ 1/t`, on the Brandt side `w_q`, and found the tower's `T p` is `U_q = −w_q`
   (`brandt_ramanujan/NOTES.md`, Task 2). Open until Tom names the twist he means.

## 3. Track 1 — the FLT proofs onto `Vendor/FLT` (owner B; needs decision 1)

1. From the crawl, the proof closure of every input either door uses: A's 18, B's `FLTWidthInputs`, and the degeneracy
   duality. List the files not yet in `Vendor/FLT`.
2. **Clash check before any file goes in** (the Repartitions lesson): every new file against all of `Vendor/` by module
   name and by declared constant. A file `Vendor/P2M` already has goes on P2MDUP (not vendored, importers pointed at the
   `Vendor/P2M` copy), never a second copy.
3. Lay the files out for `scripts/pipeline/vendor_flt.py --extra` under `Vendor/FLT`, not under a separate `FLTRam`
   namespace. One copy of each constant, so `FLTInputs` can be discharged by `exact`.
4. Guarded build: one module per Lean process with `-M 30000`, the number of parallel jobs set from free memory, a stop when
   free memory runs low; disk used recorded. Mathlib-drift fixes as `-- PORT:` in `vendor_flt_ports.json` (`--record`).
5. Checks: every module `Vendor.lean` imports loads together; `sh scripts/forbidden-scan.sh`; axioms of each input theorem
   printed.

Done: every input theorem built in `Vendor/FLT`, its axioms printed, `Vendor.lean` loads.
While Track 1 runs, B alone writes `Vendor/FLT`, `vendor_flt.py` and `vendor_flt_ports.json`.

## 4. Track 2 — discharge (owner A for `FLTInputs`, B for `FLTWidthInputs`; after Track 1)

1. A: `FLTInputs/Discharge.lean`, one `theorem RHIntake.FLTInputs.<Stem>_holds : RHIntake.FLTInputs.<Stem> := @<FLT name>`
   per input (universes fixed as needed). This is the test of the one open risk: each proposition was elaborated without its
   proof's closure. A mismatch is reported per theorem and fixed in `mk_inputs.py` (regenerate), never by editing a
   generated file.
2. A: `brandt_ramanujan`'s `sorry` replaced by `brandt_ramanujan_of_flt` applied to the 18 `_holds`; `AxiomsCheck` rerun.
3. B: the same for `FLTWidthInputs`; `ramanujan_every_level` and `rh_of_flt_sites` then have only `hconv` open.

Done: `brandt_ramanujan`, `ramanujan_every_level`, `rh_of_flt_sites` with no FLT hypothesis left, standard axioms.

## 5. Track 3 — a real-data `RH.BrandtTower q` at every prime `q` (owner A; optional)

A new input for `finite_massGap` and `rh_of_brandt_realisations` in place of `CertTower`'s stand-in. It does not change
the Yang–Mills door's open input. Fields of `RH.BrandtTower` and their suppliers (FLT statements become new
`FLTInputs`, statement closure checked first):

| field | supplier | status |
|---|---|---|
| `T`, `T_one`, `T_mul`, `T_rec` | `CertTower`'s construction (Hecke polynomials in `B(ℓ)` at each `ℓ ∤ q`, powers of `T q` at `q`); needs the `B(ℓ)` to commute: FLT `QuaternionAlgebra.IsOrder.commute_classSetHeckeMatrix_of_subset_primeHeckeSet_of_coprime` | statement not read |
| `T_star` | integer entries | free |
| `weight`, `eichler` | B's `ssHeckeMatrixC_balance` (place widths), carried to the class set by `Φ₁` | glue to write |
| `photon_eigen` | row sums `ℓ + 1` of the class-set matrix | not found by name; the toric theorem gives column sums of `ssHeckeMatrixC` |
| `ramanujan` (the quadratic form on the photon-orthogonal space) | `R(B) = 0` there, from `aeval_eq_zero_on_lattice` and Eichler duality (this rules out `ℓ + 1` on the cusp space without multiplicity one), then the form bound as in B's `lam_sq_le_of_ramanujan` | glue to write |
| `level_prime`, `T_level_*`, `photon_level` | `T q` = the class-set matrix at the ramified prime = the Frobenius flip (vendored `ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_…`, FLT `frobOnPlacesGeomLevel_frobOnPlacesGeomLevel_eq_self_of_mem_ssPlaces_of_isAlgClosed`, `frobOnPlacesGeomLevel_restrictAlong_degeneracyPair`); the ssFrob theorem's own Deuring input `he` still to match with the level-one equivalence | glue to write |

Done: `RH.BrandtTower q` for every prime `q` from a maximal order, `finite_massGap` applied to it, on named FLT statements.

## 6. Working rules for the two sessions

| path | writer |
|---|---|
| `intake/raw/plans_2026-11-16/brandt_ramanujan/` (incl. `FLTInputs/`, `mk_inputs.py`) | A |
| `intake/raw/plans_2026-11-19/flt_ramanujan/` (incl. `FLTWidthInputs/`), `.lake/fltram_*` | B |
| `Vendor/FLT/`, `scripts/pipeline/vendor_flt.py`, `vendor_flt_ports.json` | B during Track 1; otherwise whoever Tom names, one at a time |
| `Vendor.lean`, `dag/STATE.md`, `dag/backlog.tsv`, `docs/ARCHITECTURE.md`, this file | both: own lines only |

- **The interface is `RHIntake.FLTInputs.*`.** A changes it only by regenerating with `mk_inputs.py`, and messages B with
  the stems that changed; B rebuilds its door.
- **Shared files:** stage only your own lines (a blob of HEAD plus your lines, `git update-index --cacheinfo`). Never
  commit another session's uncommitted lines. Never fix another session's breakage while it is fixing it.
- **One large build at a time on the machine:** check `ps` before starting one. Single-file checks may run beside a
  build only when memory allows.
- **Before anything goes into `Vendor/`:** the clash check of §3.2, and a load of everything `Vendor.lean` imports.
