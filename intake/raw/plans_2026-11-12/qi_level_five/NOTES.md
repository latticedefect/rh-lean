# `PFLevelK 5`: photon-free positivity of the `ℚ(i)` form at level 5

Tom 2026-11-12: "can you set something to prove level 5 might as well get the certificate", "chase run with it".

**`RH.QiCheck5.pfLevelK_five : PFLevelK 5`**, unconditional, axioms `[propext, Classical.choice, Quot.sound]`
(`Cover5.out`), and **`riemannHypothesis_of_pfLevelK_ge_six`**: `WeilCriterionK` and `PFLevelK n` for every `n ≥ 6`
give Mathlib's RH. Built like level 4 (`../../plans_2026-11-11/qi_level_four/`), file for file; every file compiled at
the pin against the intake modules in `.lake/intake_build/` (`scripts/intake_graph.py build`), each with its `.out`.

## The level-5 form

At level 5 the prime weights `Λ(n)(1 + χ₋₄(n))` are `log 2` at 2, `0` at the inert 3, `log 2` at `4 = 2²` and `2 log 5`
at the split 5, which sits at the window edge (`A_g(log 5) = 0`). So the new term against level 4 is the prime power 4.

| file | what it proves |
|---|---|
| `LevelFive.lean` (`RH.QiLevelFive`) | `primeCombK_five`, `weilFormK_five` (`= QK5 = QK − log 2 · A_g(log 4)`), `pfLevelK_five_iff`; the spectral form `QK5_eq_spectral` with kernel `KQ5 = KQ − log 2 cos(τ log 4)`; the door **`pfLevelK_five_of_magicW`** (a weighted certificate `MagicKW5`: frequencies `> log 5`, photon `Π_{log 5}`) |
| `Lift5.lean` (`RH.QiLift5`) | `log_five_bounds` (`1.60943791 < log 5 < 1.609437914`, from the log series), `photonK_five` (`Π_{log 5} = (2/√5)(cos(τ log 5) + 3τ sin(τ log 5))/(τ² + ¼)`), `KQ5_eq`, the rational certificate (`certCp`, `certS`, `certD`; `certC = c′√5/2`, so `c Π = c′ P₅`), **`cert_lift_tail5`** (the inequality on `τ ≥ 25`) |
| `CheckComp5.lean`, `CheckSound5.lean` (`RH.QiCheck5`) | the rational checker (level 4's plus a sharper sech bound `cosh x ≤ (eˣ + 1/(1 + x + x²/2))/2`, the term `−W log 2 cos(τ log 4)`, the photon at `log 5`, the 14-term cosine sum) and its soundness **`piece_sound5`** |
| `chunks/` (166 files, `gen_chunks.py`, `build_chunks.sh`, `build_one_chunk.sh`; log `build_chunks.log`) | the 664 pieces of `[0, 25]` (step `1/256` on `[0, 1]`, `1/64` on `[1, 4]`, `1/16` on `[4, 10]`, `1/8` on `[10, 25]`), four per chunk, each by `decide +kernel`: 166 ok, 0 failed, 92–143 s per chunk at 5 processes |
| `CoverCore5.lean`, `Cover5.lean` | `region_pos5`, `Fexp5_eq`, `pfLevelK_five_of_regions`; `region0` … `region3` from the chunks, **`pfLevelK_five`**, **`riemannHypothesis_of_pfLevelK_ge_six`** |

## The certificate

From `compute/receipts/2026-11-12_qi_five_magicW` (registered before the run; positive): the sparse certificate with 14
frequencies `s_j = log 5 + 0.05 j` (rounded to 6 decimals, `min s_j − log 5 = 0.05`), `Σ|d_j| = 677`, photon coefficient
`c = c′√5/2` with `c′ = −0.135981` (`gen_cert.py`, `certificate.json`, `certificate_rational.json`: normalised minimum
0.422 on `[0, 20]`, `F(0) = 0.0274`). The pieces were chosen by `checker_proto.py` (exact `Fraction` arithmetic; level 4's
sech bound `cosh x ≤ (eˣ + 1)/2` lost about 0.04 near `τ ≈ 0.2` and failed 76 pieces at step `1/128`; the sharper bound
and step `1/256` pass all 664, tightest bound 0.0148 at `τ ≈ 0.15`). The tail starts at 25, not 20: the new term
`−log 2 cos(τ log 4)` takes most of `KQ`'s margin at 20.

## What is left on the route

`WeilCriterionK` (classical, the explicit formula of `L(·, χ₋₄)`), and `PFLevelK n` for every `n ≥ 6`. Level 6 adds the
split prime 5 with weight `2 log 5/√5`, where the gap-absorption step fails (`dedekind_transfer`) and the measured minimum
drops from 1.18 to 0.37 (`dedekind_gaussian_ladder`); a level-6 certificate needs its own search.

Not frozen; filed in `dag/backlog.tsv`.

## In the tree (2026-12-16)

The folder's Lean is in the tree, raw (import lines rewritten, a `-- MOVED from` line on top). `Vendor/Whole/Nov12/QiLevelFive/`
holds `Cover5.lean` (`Vendor.Whole.Nov12.QiLevelFive.Cover5`) and all 166 chunks `QiChunk5_<r>_<c>`: 50 copied on 2026-12-14
(their copies are still in `chunks/`) and 116 moved on 2026-12-16. `LevelFive`, `Lift5`, `CheckComp5` are in `Vendor/Nov12/`,
`CheckSound5`, `CoverCore5` in `Vendor/Whole/Nov12/`. Axioms: `Axioms.lean` → `axioms.out` (the 116 chunks and `Cover5`),
`MOVED_axioms.out` (the other 50). Record: `../../plans_move_2026-12-16/`.
