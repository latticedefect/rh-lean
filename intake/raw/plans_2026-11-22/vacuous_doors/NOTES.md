# vacuous_doors: door hypotheses that are false, refuted in Lean (2026-11-22)

Tom: "you should mark the vacous stuff please". Found while comparing the outside proof's digest with every door
(`paper/digest_vs_path_2026-11-22.md` §6).

Built: `sh intake/raw/plans_2026-11-22/vacuous_doors/build.sh` (about 5 s): `gen.py` writes `VacuousDoors.lean`, and
`lake env lean` writes `VacuousDoors.out`. No error; 48 refutations `RH.VacuousDoors.f01` … and `zeta_neg_two`, each on
`[propext, Classical.choice, Quot.sound]` (`VacuousDoors.out`); 172 checks `#hyp_refuted`, on 129 doors, all of
`RH.WiringAuto` (`Vendor/Whole/Nov15/WiringAuto.lean`, 250 doors).

## What is checked

- `fNN : ¬ P` for each false form `P`, by a witness: a bound in one variable over all of `ℝ` or `ℕ` at `0` or `100`
  (`∀ (n : ℕ), 2 ≤ n`, `∀ (x : ℝ), x ≤ 17 / 10`, …); `x ^ φ` bounds at `4` (`4 ≤ 4 ^ φ`); `log x ≤ 0.337` at `2`;
  "every function is a window / bump / odd window / shell window" at `g = 1`; the rung, `eisL`, `completedRung` and
  `RungDefiniteUpTo` statements at `D = −8`, `t = 0`, where the argument is `−2` and `ζ(−2) = 0` (`zeta_neg_two`).
- `#hyp_refuted D k fNN` (a command defined in the file): the `k`-th explicit binder of the door `D`, counted as
  `scripts/routes.lean` counts the hypothesis lines of `dag/ROUTES.md`, has no free variables and its type is `isDefEq` to
  `P`; otherwise the file fails. It logs `VACUOUS D k fNN`. A door with such a binder proves its conclusion from nothing.
- `scripts/routes.py` reads `VacuousDoors.out` and marks those doors VACUOUS in `dag/ROUTES.md` (the hypothesis and the
  refutation by name), only if the output has no error and the refutation prints the standard axioms.

## Candidates not marked

From the comparison's graders and an exact scan of the hypothesis text (`gen.py`):
- `∀ s, ζ s = 0 → ½ < Re s → (s(1 − s)).im = 0` (`RH.Shot.rh_of_selfAdjoint`, `zeta_ne_zero_of_selfAdjoint`,
  `zeta_ne_zero_of_selfAdjoint_of_noRealZero`): true under RH, not false.
- `∀ g, IsTest (conv g g)` (`door_298`, `door_506`, `door_522`): false, not refuted here (it needs a convolution without
  compact support).
- `∀ D, OrbitDefinite D` (`door_113`, marked through another hypothesis): not refuted here (it needs zeros in the strip).
- `∀ z, aeval z (jensenPoly 3 0) = 0` (`door_499`): not refuted here (it needs the Jensen polynomial nonzero).
So `door_298`, `door_499`, `door_506`, `door_522` are not marked, though their hypothesis is false as read.

Door: none (marks doors; no route). Namespace `RH.VacuousDoors`, area "Doors, hubs and reductions" in `scripts/viewer.py`.
