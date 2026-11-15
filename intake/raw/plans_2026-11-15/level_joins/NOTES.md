# level_joins — the routes that take the widening step one level at a time, joined in Lean

Tom 2026-11-15: "do we wire it all in and togther", "Yes, both in order".

`LevelJoins.lean`: 14 theorems (`RH.LevinsonStep`, `RH.Connections.Wire`), compiled with `test.sh` (no errors, no
warnings), axioms `[propext, Classical.choice, Quot.sound]` (`LevelJoins.out`). Intake only, nothing frozen. It imports the
intake modules `LevinsonStep` (`plans_2026-11-13/levinson_step/`) and `GrassmannLoops` (`plans_2026-11-15/wilson_cycles/`)
and the sealed `widen_core_iff`, `widen_core_two`, `riemannHypothesis_of_widen_core`, `crossBound_of_posAt`,
`posAt_succ_iff_crossBound_of_shell`, `pfLevel_of_magicP`.

## The hub
The step at `n` is `PosAt n (n + 1)`: the form of level `n` is nonnegative on photon-free windows of level `n + 1`. It is
`PFLevel (n + 1)` (sealed `widen_core_iff`) and the conclusion of the open statement `widen_core_ge_three`.

## Arrows proved here
| Statement | Says |
|---|---|
| `weilForm_nonneg_of_statPos`, `pfLevel_of_statPos`, `oddPos_of_statPos` | stationary positivity at length `log x` gives the Weil form `≥ 0` on every window of level `x`, `PFLevel x`, and the odd sector at `x` |
| `statPos_iff_sectors` | stationary positivity at `log x` ⇔ the form `≥ 0` on every window of level `x` and the odd sector positive at `x` |
| `statPos_succ_iff_cross`, `cross_iff_sectors` | given stationary positivity at `log n`: `Cross (log n) (log (n + 1))` ⇔ stationary positivity at `log (n + 1)` ⇔ both sectors at level `n + 1` |
| `pfLevel_succ_of_cross`, `posAt_succ_of_cross` | Levinson's step gives `PFLevel (n + 1)` and the step `PosAt n (n + 1)` |
| `crossBound_of_cross` | **Levinson's `Cross` at `n` gives the shell's `CrossBound n`** |
| `pfLevel_succ_of_crossBound` | `PFLevel n`, shell positivity and `CrossBound n` give `PFLevel (n + 1)`, at every `n ≥ 2` |
| `crossBound_of_pfLevel_succ` | `PFLevel (n + 1)`, however proved, gives `CrossBound n` |
| `crossBound_of_loop_completion` | a completion of the loop sum at level `n + 1` gives `CrossBound n` |
| `riemannHypothesis_of_mixed_steps` | door: if for every `n ≥ 3` with `PFLevel n` one of (shell: `CrossBound n` and shell positivity; Levinson: stationary positivity at `log (n + 1)`; loops: a completion at level `n + 1`; a certificate `WeilMagicP (n + 1)`) holds, RH holds |

## What the join shows
- The three splittings are not one inequality. `CrossBound n` is the step itself on photon-free even windows.
  `Cross (log n) (log (n + 1))` is the step in both sectors at level `n + 1`, the pole term included: it asks in addition
  for the odd sector and for the windows with a pole moment. So `Cross ⇒ CrossBound` is proved, and no arrow from
  `CrossBound` to `Cross` is available; the missing part is named: `OddPos (n + 1)` and the Weil form on windows of level
  `n + 1` with `poleMoment ≠ 0`.
- A certificate, a loop completion or a Levinson step at one level each give the same next level, so a proof may change
  coordinates from one level to the next (`riemannHypothesis_of_mixed_steps`). Leaving the Levinson coordinate is one-way:
  its hypothesis at `n` is stationary positivity at `log n`, which `PFLevel n` does not give.
- The null-window route is stated in `PosAt` already (sealed), so it needs no arrow here.

## Not done
- No arrow from `PFLevel x` to the form on all windows of level `x` (the pole direction) at one level; only the global
  statement is sealed.
- The fields (`ℚ(i)`, `ℚ(√−3)`, `ℚ(√5)`) are not joined to these: their open inputs ask for a GRH as well.
