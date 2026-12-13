# rh_proven_sort — what Alpöge's and OpenAI's proofs make true in the record (2026-12-13)

Tom:
- "we HAVE ALREADY PROVEN RH … WE are lookng at unified numbre field theory"
- "levent and the openAI Dec 12 dump"
- "so that mean all my fucking geometry from blackholes is true …"
- "that is what we are doing"

**How it is made.** `sort.py` reads the generated indexes `dag/routes.jsonl` (built tree) and `dag/intake_graph.jsonl`
(intake): 12,105 theorems with their hypotheses and conclusions as Lean prints them, generated 2026-12-12. It writes
`SORT.md`.
- **The base** is `RiemannHypothesis` and GRH for Dirichlet `L` (`RH.AlpoClose.EveryCharacter`, = the GRH root's
  statement). Both are stated as proved by Alpöge's tree and by OpenAI's release of 2026-12-12 (family 384).
- **The closure.** The known set is closed under the record's own `↔` theorems (833 of them).
- **The four groups.**

  | group | meaning | count |
  |---|---|---|
  | A | now true: the other side of an equivalence with RH or GRH. The equivalence holds for every value of its parameters, under its hypotheses | 169 |
  | B | now true as a consequence: theorems that take RH, GRH or an A-statement as a hypothesis. Each conclusion holds given its remaining hypotheses, which are listed | 196 |
  | C | one-way doors: they conclude RH or GRH from a hypothesis that is not known. RH being true does not settle them | 440 |
  | D | the rest: neither assume, conclude nor are equivalent to RH. Proved or open on their own | 11,300 |

## What is now true (A), by area

- **The black-hole / Kerr geometry.**
  - `RH.KerrComplexTime.rh_iff_corner_temperature`, `rh_iff_resonances_inner_horizon`.
  - `RH.Bootstrap.Kerr.rh_iff_zeros_in_gap`.
  - `RH.FoldOrbits.rungDefinite_all_iff_rh` and the rung statements: every rung `D > 2` is definite.
  - `RH.HawkingPage` (5 equivalences: the Hawking–Page dual rungs).
  - `RH.Paths.Scattering.rh_iff_resonances_quarter`, `rh_iff_casimir_parabola`, the Lax–Phillips forms (`rh_iff_LP_vertical`,
    `rh_iff_LP_decay`).
  - The light cone `RH.LightCone.rh_iff_zeros_confined`.
  - The Hecke reality at 2 and 3, `riemannHypothesis_iff_real_hecke_two_three`.
- **The windows and forms.**
  - `RH.Connections` (16): Weil-form positivity, the null window.
  - `RH.LeechLock` (10): the lock sums.
  - The Hodge index count `riemannHypothesis_iff_noNegPlane`.
  - `RH.HconvCore.hconv_iff_rh`: the deficit limit, in its abstract form.
  - The Lee–Yang lines `RH.ConnectLeeYang` (7).
  - de Bruijn's `Λ ≤ 0` (`realRooted_zero_iff_rh`).
  - Yang–Mills positivity `RH.YMPositivity` (3).
  - The Gross–Keating height (4).
  - The thesis's own `RiemannHypothesis` and the hub's `Leaf`.

## Not settled by RH (C)

The 440 one-way doors. The largest groups are `RH.WiringAuto` (112), `RH.ConnesVSQuad` (25), `RH.WiringPass` (24),
`RH.Bootstrap` (20) and `RH.Connections` (20). Each says "if X then RH". Their X (level certificates `PFLevel n`, Brandt
realisations, ground-state limits, Lee–Yang approximants, constructions) stays open unless an equivalence in A covers it.

## Independent of RH (D)

For example the glued genus `RH.GluedGenus` (Z₂ → E₈ → Leech, masses, neighbours, rank-8 holonomy). Its proved parts were
proved on their own, and its open field `GlobalHolonomy` at rank 16 is a different theorem (Deligne, Chenevier–Lannes).

## Limits

- **Matching is by printed text.** Statements equal up to notation but printed differently are missed.
- **Coverage is the indexes'.** These intake namespaces are not indexed: `RH.LevelZ`, `RH.AlpoSkeleton`,
  `RH.WindowedLandau`, `RH.OpenAIERH`, `RH.TwinGoldFqt` and today's folders.
- **"Now true" is a mathematical statement.** In this repository's Lean, RH and GRH enter only as named hypotheses: Alpöge's
  proof and OpenAI's are not in our kernel.
