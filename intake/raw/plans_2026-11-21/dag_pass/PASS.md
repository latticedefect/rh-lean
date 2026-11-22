# dag_pass (2026-11-21): every door against everything proved, nothing taken as sealed

Tom: "I think you should go over the dag and what we have please don't take anything sealed and look for a solution".

## Method

`scratch/match.py` (output `scratch/match.out`, run from the repository root) reads both graphs.

**What it reads.**
- The 9569 frozen statements in `dag/routes.jsonl`: every `Theorems/` and sealed `Vendor/` statement, with its hypotheses,
  conclusion, whether it is open and which open statements it reaches.
- The 4985 intake theorems in `dag/intake_graph.jsonl`, with their printed axioms.

**Doors.**
- 808 in all.
- 601 frozen doors: the generator's doors, concluding `RiemannHypothesis`, the thesis RH, the leaf, or `ζ s ≠ 0`.
- 207 intake theorems concluding RH, `ζ s ≠ 0` or `EveryCharacter`, on standard axioms.
- Seal status is ignored: sealed, intake and Prove2me-proved statements are all read the same way.

**Proved.**
- 3639 closed proved statements in all, meaning statements with no hypotheses of their own.
- A frozen statement counts as proved if it is not open and reaches no open statement; an intake theorem, if its axioms are
  within `propext`, `Classical.choice`, `Quot.sound`.

**Inputs.**
- A door's variable is a parameter when its conclusion mentions it (`s` in `riemannZeta s ≠ 0`).
- A hypothesis is a parameter condition when it mentions a parameter and binds nothing itself (`1/2 < s.re`, `Nat.Prime q`).
- Every other hypothesis is an input of the route. That includes the conditions on witnesses that the door does not
  return, such as `x₀` in `… ⊢ RiemannHypothesis`.
- An input is discharged when a closed proved statement has exactly that conclusion, after normalising whitespace.

## Result

**No door has its inputs proved.**
- The pass finds six doors with every input discharged.
- Four are `ζ ≠ 0` where it is known: real `σ ∈ (0, 1)` (`RH.Shot.riemannZeta_ne_zero_of_real`), `Re s > 1`
  (`RH.OneSided.zeta_ne_zero_of_one_lt_re_of_softLower`), `Re s = 0` (`riemannZeta_ne_zero_re_zero`), and the negative odd
  integers (`RH.P2M.riemannZeta_neg_odd_ne_zero`). None is RH.
- Two are equivalences (`RH.Door4.casimirTransfer_iff_rh`, `RH.WardSpectral.spectral_iff_rh`) that the equivalence pattern
  did not catch; neither proves RH.
- Earlier runs of the pass counted more hits. Each was read by hand and was a parsing artifact (an input that rebinds `s`
  read as a parameter condition), corrected in the final rule.

**Every input is at least as strong as RH.** Each door is a Lean proof of `input → RH`, so proving any input proves RH. Of the
811 distinct inputs, the record has 30 as equivalent to RH by a sealed or intake `Iff`; the others are RH or stronger.

**Open statements.** There are six (frozen, `open: true`):

| statement | what it says | doors resting on it |
|---|---|---|
| `RH.Stitch.TransferStep.widen_core_ge_three` | `0 ≤ W_n(g)` on level-`(n+1)` windows from photon-free positivity at `n ≥ 3` | the root `RH.riemann_hypothesis`, `RH.zeta_ne_zero_of_half_lt_re` |
| `RH.generalized_riemann_hypothesis` | GRH right of `½`, the second root | none in the frozen graph |
| `RH.Golden.goldenRH` | RH for the golden `L`-function | none |
| `RH.NaturalHodgeWiring.windowRealisation_tower` | the window realisation on the Brandt tower | none |
| `RH.Thesis.CC.Skel.sonin_trace_identity`, `eps_form_bound` | the Connes–Consani skeleton at levels `1 < x ≤ 2` | none |

The live path rests on exactly one of them, `widen_core_ge_three`. The two Connes–Consani statements are at the base levels
`1 < x ≤ 2`, which the live path does not use (it starts from `widen_core_two` at level 3).

## The inputs, by family

From the full list in `match.out` (the number of doors needing each input in brackets):
- **The transfer route** (the live path's family):
  - the step `∀ x ≥ 2, PFLevel x → PFLevel y` for `y ∈ [x, x+1]` (33);
  - the base `∀ x ∈ (1, 2], PFLevel x` (27);
  - photon-free positivity at every level (9);
  - the step at every prime power, `PrimeStep p k` (11), and between them, `FreeStep n` (6);
  - the cross bound `CrossBound n` for `n ≥ 10¹⁰` (10).
- **The golden ladder:** `Fib.PFLevel x₀` with the step `PFLevel x → PFLevel x^φ` (22–23).
- **Connes–van Suijlekom approximants:** a family of ground states `ξ_k`, even, with Fourier data matching windows `g_k`,
  the truncated Weil quadratic form bounded below by `λ* + δ_k`, `δ_k > 0` (20–44 per field). The open content is the
  uniform gap.
- **A function carrying ζ's zeros:** an `L` analytic on `Re s > ½`, `L(2) ≠ 0`, vanishing at every zero of `ζ` there, with
  `L ≠ 0` on `Re s > ½` (29–31). The open content is the last condition.
- **Horn:** `HornLimit` and `PositivityDescends` (18).
- **Weil's criterion:** `RH.WeilParity.WeilCriterion` (14), the even sector `EvenSectorPositive` (9, recorded as equivalent to
  RH).
- **Levinson:** `StatPos (log n)` at every `n` (14), `StatPos L` for every `L > 0` (12, recorded as equivalent to RH), and
  `Cross (log n) (log (n+1))` (6).
- **One-input doors:** 304 doors need exactly one input: a named statement such as `CompanionUnitary`, `CascadeBridge`,
  `XiIsLeeYangLimit`, `DeepRHZeta`, `EveryCharacter`, `E8Lines`, `D4Lines`, `D2Lines`, `DimCascade`, or one of the families
  above.

## Verdict

There is no solution in the DAG. Every route ends at an input that implies RH, and none of those inputs is proved by
anything in either graph, sealed or intake. The routes differ in the language of the input (positivity of a form, a uniform
spectral gap, a convergence, a nonvanishing, a unitary realisation) but not in its strength.

A solution would have to be a proof of one of these inputs from something outside the explicit formula. That means an input
that knows where ζ's zeros are: a positivity source for the whole Weil form (Weil's own route, the Hodge index theorem, exists
over function fields and not over `ℚ`), or a new count such as the outside tree's Stepanov mechanism. Nothing in the record is
such an input today.

## What the pass does not cover

- It matches conclusions literally. An input provable by combining several proved statements, or by a proved statement with
  hypotheses that are themselves discharged, is not detected. Any such combination would itself be a Lean proof of RH from
  proved statements, and `lake build FinalCheck` would then show no `sorryAx`; it does not (`dag/STATE.md`, the FinalCheck
  line).
- It does not check whether an input is false. A door whose input is false is a dead route; the record's negatives are in
  `LIVE_PROOF.md` §8.
- The intake doors are those whose conclusion mentions RH, `ζ ≠ 0` or `EveryCharacter`. Doors to other targets, such as GRH
  forms, are not included.

## What the kernel says has to close (Tom: "can't you run the lean kernal to see what we need to close")

`lake env lean FinalCheck.lean` (3.6 s, `scratch/finalcheck.out`):
`'RH.riemann_hypothesis' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`, and the same line for
`'RH.generalized_riemann_hypothesis'`. Both `#guard_msgs` fail, as they should while a root is open.

`scratch/Holes.lean` (8.7 s, `scratch/holes.out`), a scratch metaprogram: it walks each root's dependency cone through the
environment, reading the type and the body of every constant it reaches (theorem bodies read directly from `thmInfo`;
`ConstantInfo.value?` returns nothing for imported theorems at this toolchain), and lists every declaration whose own term
mentions `sorryAx`:
- `RH.riemann_hypothesis`: a cone of 68,496 constants, and exactly one hole, `RH.Stitch.TransferStep.widen_core_ge_three`.
- `RH.generalized_riemann_hypothesis`: a cone of 52,890 constants, and exactly one hole, the root itself (`by sorry`; no route
  is wired into it).

So, from the kernel: to close RH, prove `widen_core_ge_three`
(`∀ n ≥ 3, PFLevel n → ∀ g, IsWindow (n+1) g → poleMoment g = 0 → 0 ≤ weilForm n g`) and nothing else. To close GRH, give the
root a proof; the intake routes to `EveryCharacter` (`alpo_skeleton`, `windowed_landau`, `iwasawa_node`) end at their own named
open inputs and are not wired into it.

## Can Lean back out a solution? (Tom: "and can it back out a solution?")

The kernel checks proofs; it does not search for them. Lean's automatic search was tried on the one hole in
`scratch/SearchHole.lean` (output `scratch/search_hole.out`, 10 s): `widen_core_ge_three`, stated over the same
definitions with Mathlib imported.
- `exact?` could not close the goal.
- `aesop` made no progress on
  `n : ℕ, 3 ≤ n, PFLevel n, g : ℝ → ℝ, IsWindow (n+1) g, poleMoment g = 0 ⊢ 0 ≤ weilForm n g`.

A search can only assemble a proof out of statements that already exist. The goal is as strong as RH and no proved statement
gives it, so no search over the library can find it. What Lean can back out is the hole itself and its exact goal, above.

## Correction (2026-11-21, Tom: "check the news")

This pass and the session's replies said that nothing gives RH and that nobody has a proof. That was wrong about the outside
tree. As of 2026-11-21:
- Levent Alpöge's archive is the one under `.lake/alpo/x/lean/src`: 175,187 Lean files, released 2026-11-20, whose `Main.lean`
  states `theorem riemannHypothesis : RiemannHypothesis := rhOfAll`.
- It is reported certified by the Lean FRO and the Mathlib Initiative in a joint statement of 2026-11-21: statement and proof
  correct, the statement checked against Mathlib's `RiemannHypothesis` by two tools.
- A. Sutherland (MIT) reports the five main theorems on the three standard axioms and every module replayed. Another report
  says two independent kernels (nanoda, con-leche) accepted the export.

Sources: leanprover-community.github.io/blog/posts/riemann-hypothesis/, casrai.org/news/anthropic-levent-alpoge-claude-lean-
riemann-hypothesis-claim-2026, news.ycombinator.com/item?id=50574968, github.com/tamnd/riemann-lean (read as reported; not
built here)

Since then (2026-11-22, `plans_2026-11-21/alpo_topshape/`), part of the outside tree was built here, against our Mathlib:
- `TopShape`'s cone, `TopPlug` and Green's classification: 17,293 of its 175,187 modules, 0 failed;
- the door `RH.AlpoTopShape.riemannHypothesis_of_vWin_hyps` is on standard axioms;
- their `EveryCharacter` is ours by `rfl`.

The rest (`VWin`, `HypsAlt`, 144,359 modules) is not built here..

What stays true: this repository's own root still has one hole, `widen_core_ge_three`. No door in our DAG is discharged, and
the outside proof does not run through our hole. Its route is `EveryCharacter`, which reaches our `alpo_skeleton` chain.
