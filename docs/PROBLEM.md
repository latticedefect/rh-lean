# The problem

Draft of 2026-10-25, written from `LIVE_PROOF.md` (read in full) for Tom to correct. Nothing below is a status; status is
computed from Lean (ARCHITECTURE principle 4).

## 1. The target

One theorem, Mathlib's own statement, at the pinned commit `0df444a` (`Mathlib/NumberTheory/LSeries/RiemannZeta.lean`):

```lean
def RiemannHypothesis : Prop :=
  ∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1), s.re = 1 / 2
```

The root node of this repository is `Theorems/Thm_RH_riemann_hypothesis.lean` stating `theorem RH.riemann_hypothesis :
RiemannHypothesis` and nothing else. No file may restate, weaken, or re-define it: `riemannZeta`, the trivial zeros and the
pole are Mathlib's, so the meaning of "done" is fixed by Mathlib, not by us.

## 2. What is assumed

- The Lean 4 kernel (v4.33.1), and for the final check a second independent kernel.
- Mathlib at `0df444a`, as the meaning of every constant in the statements.
- The three standard axioms `propext`, `Classical.choice`, `Quot.sound`. Nothing else: no `axiom`, no `sorry` on main, no
  `native_decide`, no external theorem taken on trust.

Classical theorems that are not in Mathlib (Deligne's bound, Gross–Waldspurger, Weil's criterion, Hecke's continuation,
Deshouillers–Iwaniec, …) are not assumed. Each one that a route needs is a visible leaf of the DAG in the `Imported` tier,
open until proved in Lean here or upstream.

## 3. What counts as done

`lake build FinalCheck` passes: `#print axioms RH.riemann_hypothesis` prints exactly `[propext, Classical.choice,
Quot.sound]`; the comparator restates the root with Mathlib alone and closes it from our theorem on a Linux box (Gate C).
Until then the repository is a DAG of frozen statements and generated solutions whose frontier (the `sorryAx` leaves
FinalCheck lists) is the exact, honest list of what is still open.

Partial results count only as nodes: a proved reduction of the root to named inputs is a node; a proved theorem about
the levels, the explicit formula, the Pontryagin structure, is a node. None of them is "RH modulo X" in prose; each is a
Lean theorem whose hypotheses are its open inputs.

## 4. Where the work stands (from the live proof, 2026-10-25)

Three routes exist in Lean, each proved end to end on standard axioms except for named inputs:

1. **The κ route** (`KappaRH.riemannHypothesis_of_kappaOne`, the terminal theorem of 2026-10-25): RH from a symmetric
   photon tower (`PreTower` data) in which every level's own finite-height window form, ghost removed, has at most one
   negative square on a resolving span (`KappaOne`). Inputs: the tower's existence (`symmetricLevelTower_exists`) and
   `KappaOne` at every level; per level a finite Gram-signature check, for all levels RH. From OpenAI's tree it uses only
   definitions of the target (`η₀`, `L(η₀) = ζ·L(χ₋₃)`, the regularised L), not the 7/8 theorem, probe, contract or
   signal; the Mathlib-only port that removes even those is specified (live proof §7.12.16) and not yet done.
2. **The Weil-sectors route** (`Discharged.riemannHypothesis_of_sectors'`): RH from Weil's criterion plus even- and
   odd-sector positivity of the explicit-formula form; `ArchIntegrable` and `TailTheta` are theorems.
3. **The forward Brandt route** (Mathlib-only, `brandt_bridge`): `L(η)` for the cubic ring-class character is zero-free on
   `Re s > θ` iff the forward Brandt levels are eventually zero-free on compacts of `Re s > θ` (`brandt_rows_zeroFree_iff`);
   ends at `L(η)`, not ζ.

The live proof's own verdict, which this document adopts: every one of these inputs is RH-strength as stated; the
proof, if RH is true, is a theorem about the **family** of levels at once, a level-uniform inequality derived from the
structure shared by all levels (the exact Deuring window, the Fricke pair, Deligne at every index, positivity and
log-concavity of the cusp theta, Eichler self-adjointness) and transported to the limit by the pinning and Hurwitz theorems
already proved. Which inequality, from which uniform structure, is the open mathematics.

What is proved, standard axioms, and will become nodes: the argument principle on a rectangle (Mathlib lacks it); the
level's finite-height explicit formula with no assumption left, with effective conductor `q/N₀ = |D|` through the Fricke
dual; the Brandt tower with Deligne at every index from Ramanujan at the primes; the Π₁ pencil structure, κ ≤ 1 for its
Gram matrices, the off-line-pair lemma and the per-level certificate `visible_on_line_of_κ`; the constructed photon levels
with continuation, light-up and collective identities; Weil parity with `h ≡ 0`; the archimedean join; Hecke's
continuation for the motive; the Möbius door (`MertensSqrt → RH`); `ξ` and its zero characterisation.

What is dead and will not become a node (live proof §8): the ½ chain (17 of 18 leaves refuted in Lean, the 18th by
arithmetic); lifting OpenAI's contract onto the Brandt rows (θ = 1, exact certificate); every Gram realisation tried;
Hermite–Biehler below 1; pentagonal amplification; the weight-aspect family sum; the Mellin self-convolution; the
retracted 31/36 wall. Three thesis axioms prove `False`, so everything consuming them is vacuous.

## 5. Out of scope

- Shrinking OpenAI's zero-free region: their method is capped at θ* ≈ 0.874957 (exact LP) and 41999/48000 is landed;
  their trunk is read in place as a dependency and never vendored or edited here.
- The Prove2me public mission "The Riemann Hypothesis": its frontier is RH restated plus six numerical slices at heights
  100–106; the nine mirrored statements in `Theorems/` are a structure test, not targets.
- Rigorous numerics of ζ (Turing's method, Riemann–Siegel with error bounds) unless a route needs a finite height.
- GRH for the Hecke family beyond what a route states as an input.
- The thesis's physics (QCD, masses, cosmology). Only the arithmetic objects (Brandt levels, CM rows, Fricke dual,
  photon line, Lee–Yang/Krein structure) enter, and only through Lean statements.
- Sage as evidence: a number has a receipt and may motivate a statement; it never discharges one. Only a `decide`/`rfl`
  certificate in `Certificates/` turns a computation into a theorem.

## 6. How the proof path is laid out

The DAG root is §1. Below it, the terminal theorems of §4 as nodes, each reducing the root (or `L(η)`) to its named
inputs; below those, the proved components as nodes with their dependency edges; at the bottom, every open input as a
leaf in the `Conjecture` or `Imported` tier, named exactly as the live proof names it. Statements enter through
`replan/` branches with a blind read-back (Gate A); solutions enter one per `node/` branch, generated from `intake/raw`
by the pipeline with recorded drift repairs to v4.33.1 (Gate B); `LIVE_PROOF.md` moves here and grows here only, its §8
the register of negatives. Every number has a receipt; every negative is registered the day it happens.
