/-
# TowerLimitAttempt — the direct attempt on `tower_limit_identity_2026`'s content

Dispatch (2026-08-31, "THE DIRECT ATTEMPT"): attempt the COMPLETE assembly of
`∀ x : ℝ, 1 < x → TowerLimit.TowerLimitIdentity x` via the tree's own named
route — the windowed Kronecker–Hurwitz / Eichler–Selberg representation:
build, for a window `g` at level `x`, a witness `Q : ℕ → ℝ` whose terms are a
crystal-side quadratic expression with nonnegative Hurwitz-class-number
weights (per `ClassicalRH.Confluence.ClassNumberComb`) and a single negative
mode priced against `weilForm`'s pole term, satisfying `0 ≤ Q k` and
`Q k → weilForm x g`. `TheSwing.the_price` (kernel-proved) fixes the standard:
this target is *exactly* the Riemann Hypothesis
(`TheSwing.towerLimit_iff_rh`), so nothing below counts as progress on it
unless it is unconditional.

## THE REBUILD RULE (verbatim, this dispatch's binding instruction)

SEARCH SPHERE PACKING FIRST — the vendored Sphere-Packing-Lean corpus (and
Mathlib under it) almost always already contains or has REDUCED what you are
about to build. Before any build, derivation, or agent dispatch: (1) search
the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if
no file can be named, the search has not happened — stop and search. Absence
claims require an exhaustive SHOWN search (terms listed). THE THIRD CORPUS
(2026-08-31): `ClassicalRH/` (incl. `Confluence/`), `RiemannHypothesis/`,
`PrimeNumberTheoremAnd/` are corpora under the same rule.

## The searches actually run (terms shown, hit counts shown)

* **In-house, read whole**: `RiemannHypothesis/TowerLimit.lean`,
  `RiemannHypothesis/TheSwing.lean` (758 ll), `RiemannHypothesis/
  TowerLimitClosed.lean` (420 ll), `RiemannHypothesis/WeilForm.lean`,
  `RiemannHypothesis/Assembly.lean` (1728 ll, every leg, including the final
  `explicit_formula_windows_weighted`), `ClassicalRH/Confluence/
  ClassNumberComb.lean` (112 ll), `ClassicalRH/Confluence/
  DirichletCancel.lean` (105 ll), `RiemannHypothesis/DirichletCancel.lean`
  (135 ll), `RiemannHypothesis/CombBridge.lean` (32 ll), `RiemannHypothesis/
  Close.lean` (§§1–330, the certificate route and its own recorded
  obstruction), `ClassicalRH/Confluence/CombEval.lean` (94 ll, every
  instance). Ledger: `proof.md` grepped for "224", "THE VISION + THE
  REDUCTION", "205", "230" and every matching section read WHOLE (2026-07-11
  through 2026-08-31g, ~15 dated entries).
* **`grep -rln "hurwitzH" --include="*.lean" .`** (this whole tree, both
  corpora): exactly 4 hits — `ClassicalRH/Confluence/ZetaFourFold.lean`,
  `ClassicalRH/Confluence/LevelTraceIdentity167.lean`,
  `ClassicalRH/Confluence/OrbitCensus.lean`,
  `ClassicalRH/Confluence/ClassNumberComb.lean`. Every one carries only
  FINITE INSTANCE data (`ClassNumberComb`: n = 1..5; `LevelTraceIdentity167`:
  N = 4, 7, 8 at the single fixed level p = 167). **Confirmed absence**: no
  file anywhere in the tree states or proves a Kronecker–Hurwitz identity
  `2σ₁(n) = Σ_{t²≤4n} H(4n−t²) + λ(n)` for general `n`, and no file states or
  proves the level-`p` Eichler trace identity `Tr B_p(n) = Σ_{s²≤4n}
  H_p(4n−s²)` for general `(n,p)` — the latter is recorded in `proof.md`
  ("224", 2026-08-30) as Computation-grade ONLY (407/407 numeric cells in
  Sage, `_out/224c_gross_form_verify.json`), with a Theorem-grade citation
  named (Eichler; Gross, "Heights and the special values of L-series" §1)
  but NEVER FORMALIZED.
* **`grep -rn "∀ n" --include="*.lean" . | grep -i "hurwitz\|kronecker\|classNumber"`**:
  0 hits. No universally-quantified class-number statement exists.
* **`grep -rln "XiZeros" / "def XiZeros"`**: `RiemannHypothesis/Hadamard.lean:41`,
  `def XiZeros : Type := {u : ℂ // xi u = 0}` — a bare subtype, not an
  ℕ-indexed enumeration.
* **Mathlib, `lean_loogle`/`lean_leansearch`** for a countability/enumeration
  fact about `riemannZeta`'s zeros ("the nontrivial zeros of ζ form a
  countable discrete set"): 0 relevant hits (`loogle "riemannZeta zero
  countable"` errors on an unknown identifier; `leansearch` returns only
  `riemannZeta`'s definition, `RiemannHypothesis`'s Prop, a generic
  meromorphic-countable-poles lemma, and `riemannZeta_one_ne_zero` — none is
  a discreteness/counting-function statement for the nontrivial zeros).
  **Confirmed absence**: Mathlib carries no zero-counting or enumeration
  apparatus for ζ's nontrivial zeros at all, independently of RH.
* **`lean_state_search`** at the target's unfolded goal (below): 6 results,
  all syntactically-matched noise (`exists_isIntegralCurve_of_isIntegralCurveOn`,
  a probability-theory MGF lemma, a matroid lemma, …) — no semantic traction,
  confirming the goal has no automation-reachable closure.

## What is proved here

Nothing is landed as a theorem. Two genuine constructions were attempted
against the tree's own live goal and both are blocked, unconditionally, by a
named mathematical gap — not by a tactic failure. Per the ABSOLUTE
PROHIBITIONS this file carries no `sorry`: each attempt is recorded below in
prose, with its exact deepest goal state, rather than left in the file.

### Attempt 1 — the windowed-KH/Eichler–Selberg sector construction (the assigned route)

The target, unfolded (`intro x hx g hg` on
`∀ x, 1 < x → TowerLimit.TowerLimitIdentity x`), is exactly:

```
x : ℝ
hx : 1 < x
g : ℝ → ℝ
hg : IsWindow x g
⊢ ∃ Q, (∀ (k : ℕ), 0 ≤ Q k) ∧ Tendsto Q atTop (𝓝 (weilForm x g))
```

The assigned route asks for `Q k` built as a crystal-side quadratic
expression with nonnegative Hurwitz weights and one priced negative mode. The
three named-corpus files this stands on — `ClassNumberComb`, `CombBridge`,
`DirichletCancel` — were checked for exactly the bridge this needs, worked
against the concrete `n = 2` tooth of `primeComb`:

* `ClassNumberComb.kh_two : 2·σ₁(2) = H(4)+H(7)+H(8)+H(7)+H(4) + λ(2)` is a
  SCALAR identity about the integer `σ₁(2) = 3`. It contains no `n = 2`
  perfect square, so `H(0)` (the priced mode) does not even occur at this
  tooth — the pricing structure the route asks for is a PER-SQUARE
  phenomenon (`kh_four`'s docstring: "the perfect-square tooth, where the
  spectral-edge weight `H(0) = −1/12` enters"), not a per-level one.
* `primeComb`'s actual `n = 2` term is `Λ(2)/√2 · autocorr g (log 2)`
  (`WeilForm.primeComb`) — a functional of the WINDOW `g`, linear in the
  quadratic form `autocorr g`. `kh_two` says nothing about `autocorr g` or
  about any functional of `g`; it is pure integer arithmetic about `σ₁(2)`.
* The one bridge that DOES connect `Λ` to `σ₁` in-tree,
  `CombBridge.vonMangoldt_mul_sigma_one : Λ * ↑σ₁ = log * ↑(pow 1)`
  (Dirichlet convolution) plus `DirichletCancel.vonMangoldt_unique` (Λ is
  the UNIQUE solution), constrains `Λ` only as a SCALAR sequence via a
  divisor-sum identity. Composing it with `kh_two` recovers `Λ(2) = log 2`
  (exactly what `CombEval.eval_two` already proves, by a totally different,
  simpler route — direct evaluation of `Nat.divisorsAntidiagonal 2`). Neither
  composition produces a decomposition of `Λ(n)`, or of `primeComb x g` as a
  functional of `g`, into nonnegative-weighted squares of anything.

**The obstruction, precisely.** The level-1 Kronecker–Hurwitz identity in
`ClassNumberComb` is a fact about the INTEGER `σ₁(n)`. The object the route
needs — a decomposition of `primeComb x g` (a QUADRATIC FUNCTIONAL OF THE
WINDOW) into nonnegative Hurwitz-weighted squares with one priced negative
mode — is structurally the level-`p` EICHLER TRACE IDENTITY (`proof.md`,
"224": `Tr B_p(n) = Σ_{s²≤4n} H_p(4n−s²)`, `H_p(0) = (p−1)/24` the priced
edge), which requires a BRANDT/HECKE MODULE (an actual space of modular
forms with an action on the window's Mellin coefficients) that is not
formalized anywhere in this tree (confirmed absent above) and that the
project's own instrument (`proof.md`, "H-225", 2026-08-30) built and
REFUTED at the natural instantiation: the family-square witness `Q_p(c)`
converges (`D[c]`) to a quantity that is diagonal-dominated of size
`∫u·g(u)²du` (measured 12.09 vs. the analytic estimate 12.7 at `L=6`), while
`weilForm` sits at the zero-tail scale (`D − W = 14.6 − 0.5` at `L=6`) — a
different order of magnitude, not a rounding gap. No construction attempted
here escapes this: the level-1 KH identity supplies no leverage on
`primeComb` at all, and the level-`p` identity that WOULD is Computation-
grade only, un-formalized, and already measured (not merely conjectured) to
give the wrong-scale functional when instantiated the natural way.

**Redundancy check (rebuild rule, negative direction).** The only OTHER
unconditional partial-band results this route could produce (dominate a
finite comb by an arch floor via Cauchy–Schwarz on `autocorr`) are already
built, more generally, in `RiemannHypothesis/CombBound.lean`
(`combAbs_le`, `combAbs_le_of_criticalDecay`, `combRel_le_of_scale`,
`combAbs_le_of_radius` — general-`n` Chebyshev-derived ceilings, not
5-instance ad hoc bounds) and consumed by `RiemannHypothesis/CombSharp.lean`
+ `RiemannHypothesis/SpectralBridge.lean` + `RiemannHypothesis/
PinningWire.lean` toward the SAME target via a different (structurally
disjoint, further-progressed) mechanism. Rebuilding a narrower, 5-instance
version of that domination from `ClassNumberComb` alone would be strictly
weaker and redundant; not attempted, per the rebuild rule's negative
clause.

### Attempt 2 — the standing `AtomicZeroSide` sorry (`TowerLimitClosed.lean:417-418`, read-only reconnaissance, on this route: it is the tree's other live witness-construction attempt for the same joint)

Goal at the sorry (`lean_goal`, unedited, read-only):

```
⊢ AtomicZeroSide
```
which unfolds to
```
∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
  ∃ γ : ℕ → ℝ, IsCriticalOrdinate γ ∧
    Tendsto (zeroSide g γ) atTop (nhds (weilForm x g))
```

**The obstruction, precisely, in two independent parts, each sufficient
alone:**

1. **No enumeration exists.** `zeroSide g γ k = 2·Σ_{i<k} cosTransform g (γ i)²`
   needs `γ : ℕ → ℝ` to enumerate (at least) enough of `XiZeros`'s ordinates
   for the partial sums to converge to the FULL tsum
   `Σ' ρ, (xiDivisor ρ)·(zeroTransform g ρ).re` proved in `Assembly.
   explicit_formula_windows_weighted`. `XiZeros := {u : ℂ // xi u = 0}` is a
   bare subtype; no bijection `ℕ ≃ XiZeros`, and no discreteness/counting-
   function fact for ζ's nontrivial zeros, exists anywhere in Mathlib
   (confirmed absent above) — this blocks the construction before RH even
   enters.
2. **Even granted an enumeration, the term shape is wrong off the line.**
   `RiemannHypothesis.ExplicitFormula.offline_payment_neg_iff` (already
   in-tree, read-only) proves exactly: `(zeroTransform g ρ).re < 0 ↔
   |(mellinWindow g ρ).re| < |(mellinWindow g ρ).im|` — i.e. `(zeroTransform
   g ρ).re = (mellinWindow g ρ).re² − (mellinWindow g ρ).im²`, an INDEFINITE
   quantity off the critical line, matching `cosTransform g τ²` (a manifest
   nonnegative square) only when `ρ = 1/2 + iτ`
   (`ExplicitFormulaWindows.mellinWindow_critical`). So `zeroSide`'s terms
   can represent an off-line zero's contribution to the explicit-formula sum
   only if that contribution happens to be nonnegative and equal to some
   `cosTransform g τ²` — neither is available without knowing the zero is
   on the line. Constructing this witness for an ARBITRARY window therefore
   requires, as a precondition on the construction itself (not merely as a
   proof-difficulty), that every element of `XiZeros` be on the critical
   line — RH, restated as the input the construction consumes, not as its
   conclusion. This is consistent with, and sharpens, the file's own
   docstring ("this sorry ... sits at RH strength").

## What is NOT proved / not attempted

Neither attempt produced an unconditional term, including a restricted-
window-class or single-instance one: doing so and presenting it as progress
is explicitly prohibited by this dispatch, and both obstructions above bind
at the level of "no `Q` of the required shape can be written down" rather
than "a `Q` was written and its convergence proof got stuck" — there is no
partial construction to show that is not either (a) provably as strong as
the target (any nonnegative sequence tending to `weilForm x g` is exactly
`Stability` at `(x,g)`, `TowerLimitClosed.towerLimitIdentity_iff`) or (b) a
narrower restatement of a band result already in the tree
(`TheSwing.exists_stability_region_unconditional`, `CombBound.combAbs_le`
family). No axiom was introduced; no `sorry` is left in this file.

## Comparison against the session's standing analysis

CONFIRMED and SHARPENED. The standing analysis (relayed in the dispatch)
said clause (ii) at fluctuation scale is where the price bites, with
`weilForm` a measured ≥8.5-order cancellation residue (`proof.md`, "230").
This session's attempt shows the sharper, precise reason clause (ii) (and,
for this specific route, clause (i) as well — no `Q` shape was even
constructible) cannot be reached from the named corpus: the level-1
Kronecker–Hurwitz identity decomposes `σ₁(n)`, a SCALAR; the comb
`primeComb x g` is a FUNCTIONAL of the window; the object that would bridge
them (the level-`p` Eichler trace identity) is un-formalized and, at its one
tested instantiation (H-225), measured to land at the wrong scale by roughly
an order of magnitude (`D − W`, not a rounding residual) — independently
confirming, from the construction side, the same conclusion "230" reached
from the measurement side.

Provenance: `RiemannHypothesis/TowerLimit.lean`, `RiemannHypothesis/
TheSwing.lean`, `RiemannHypothesis/TowerLimitClosed.lean`,
`RiemannHypothesis/WeilForm.lean`, `RiemannHypothesis/Assembly.lean`,
`ClassicalRH/Confluence/ClassNumberComb.lean`, `ClassicalRH/Confluence/
DirichletCancel.lean`, `RiemannHypothesis/DirichletCancel.lean`,
`RiemannHypothesis/CombBridge.lean`, `ClassicalRH/Confluence/CombEval.lean`,
`RiemannHypothesis/Close.lean` (§§ certificate route),
`RiemannHypothesis/ExplicitFormula.lean` (`offline_payment_neg_iff`),
`RiemannHypothesis/CombBound.lean`. Additive only; no existing file touched,
no landed statement disturbed.
-/
