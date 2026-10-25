import RiemannHypothesis.CombBridge
import ClassicalRH.Confluence.DirichletCancel

/-!
# `DirichletCancel` — the RiemannHypothesis-side brick: Λ is DETERMINED by σ₁

The ledger's named next brick (`Closed.lean`, "Retirement program" item (i)): "the Dirichlet
cancellation lemma (σ₁(1) = 1 ⟹ ∗-cancellation), completing Λ-from-KH as a kernel chain with
`CombBridge.vonMangoldt_mul_sigma_one`." Shared by both close routes: it is route A's brick 1
and, through the teeth weld (`PinningWire.lean`'s "teeth weld" note, citing this exact brick),
route B's KH coordinates (`ClassicalRH/Confluence/ClassNumberComb.lean`).

## The rebuild rule, discharged (terms shown, all three corpora)

**Situation found — the brick is ALREADY PROVED, in the third corpus.**
`ClassicalRH/Confluence/DirichletCancel.lean` (112 lines, read whole) proves the entire
mathematical content this task specifies as T2–T4, and more (T5's biconditional and
existence-uniqueness forms): `eq_zero_of_mul_eq_zero_of_isUnit_apply_one` (the non-zero-divisor
lemma — strong induction on `n` over `ArithmeticFunction.mul_apply`'s `divisorsAntidiagonal`
sum, isolating the `(n,1)` term against `h 1`'s unit-cancellability), `sigma_one_cancel` (T3, the
named cancellation), `vonMangoldt_unique` (T4, the payoff, composed with **its own**
`ClassicalRH.Confluence.CombBridge.vonMangoldt_mul_sigma_one`), `vonMangoldt_mul_sigma_one_iff`
(T5, biconditional) and `existsUnique_mul_sigma_one_eq` (T5, existence-uniqueness). This file is
therefore the **thin `RiemannHypothesis`-side consumer** the task brief names as the fallback
plan, not a re-derivation: it restates T4/T5 for `RiemannHypothesis.CombBridge`'s own copy of the
bridge identity (`RiemannHypothesis/CombBridge.lean`, this task's anchor — a byte-identical `Prop`
to `ClassicalRH.Confluence.CombBridge`'s, both stated over the same global `ArithmeticFunction ℝ`
declarations `Λ, sigma, log, pow`, just proved independently in each corpus, per `CombBridge.lean`'s
own docstring: "Ported from 428's `Confluence/CombBridge.lean`") by composing with the ALREADY-PROVED
`ClassicalRH.Confluence.DirichletCancel.sigma_one_cancel` directly — zero new mathematics, one
`.trans`/`.symm` composition per theorem, exactly mirroring the ClassicalRH file's own proof shape.

**T1/T2 as literally worded in the task brief are not separately exposed as named theorems, and
searching confirms they cannot be obtained more cheaply from Mathlib than the route already
taken.** Search terms and hit counts:

* Mathlib `Mathlib/NumberTheory/ArithmeticFunction/{Defs,Zeta,VonMangoldt,Moebius,Misc,
  Carmichael}.lean` and the umbrella `Mathlib/NumberTheory/ArithmeticFunction.lean`, grepped for
  `IsUnit`/`isUnit` — **0 hits in every file**. The only invertibility content in the Dirichlet
  convolution ring is `Moebius.lean`'s `instance : Invertible (ζ : ArithmeticFunction R)` (inverse
  `μ`, via `coe_moebius_mul_coe_zeta`/`coe_zeta_mul_coe_moebius`) and the packaged unit
  `ArithmeticFunction.zetaUnit : (ArithmeticFunction R)ˣ` — for `ζ` specifically, not for a general
  arithmetic function characterised by its value at `1`. **Confirmed absence**: Mathlib carries no
  "`f` is a unit of the Dirichlet ring iff `f 1` is a unit of the coefficient ring" criterion (the
  literal T2 statement `IsUnit (↑(sigma 1) : ArithmeticFunction ℝ)` would need exactly this, since
  `σ₁ = ζ ∗ id` and `id` has no packaged inverse — `ClassicalRH.Confluence.DirichletCancel`'s own
  header states this same absence and for that reason takes the direct-induction route instead of
  general ring-unit machinery). A broader Mathlib grep for `IsUnit` co-occurring with
  `ArithmeticFunction` (any file) surfaces four hits — `LSeries/PrimesInAP.lean`,
  `LSeries/Nonvanishing.lean`, `LSeries/Dirichlet.lean`, `EulerProduct/DirichletLSeries.lean` — all
  about `IsUnit` in `(ZMod n)ˣ` for **Dirichlet characters**, an unrelated use of the word
  "Dirichlet" (characters, not convolution-ring units); none supplies the criterion.
* Vendored `SpherePacking/` (829 files): `Courant`/`Fischer`/eigenvalue terms are irrelevant here;
  the targeted sweep is `grep -rn "ArithmeticFunction" --include="*.lean"` outside the three named
  corpora — **0 hits** (the `ArithmeticFunction` API is used only inside `ClassicalRH/` and
  `PrimeNumberTheoremAnd/DerivativeBound.lean` in this tree, confirmed by the listing above).
* Third corpus (`ClassicalRH/`, `RiemannHypothesis/`, `PrimeNumberTheoremAnd/`): `DirichletCancel`
  — exactly one file, `ClassicalRH/Confluence/DirichletCancel.lean` (read whole, this session); no
  second copy exists anywhere in the tree (so this file is not a 15th duplicate — it is the
  documented thin-consumer fallback the task brief itself specifies for exactly this situation).
  `sigma_one_cancel` / `vonMangoldt_unique` / `eq_zero_of_mul_eq_zero_of_isUnit_apply_one` — each
  exactly one hit, all in that one file.

## What is proved here

Three theorems, each `RiemannHypothesis.CombBridge`'s own copy of T4/T5, by direct composition
with `ClassicalRH.Confluence.DirichletCancel.sigma_one_cancel` (imported, not re-derived):

* `vonMangoldt_unique` — **THE PAYOFF (T4)**: `∀ f, f * ↑σ₁ = log * ↑id → f = Λ`. Kernel form of
  "Λ-from-KH": once a windowed Kronecker–Hurwitz representation (route B,
  `ClassNumberComb.lean`) supplies the right-hand side `log * ↑id`, this cancellation FORCES the
  comb weights to be `Λ`.
* `vonMangoldt_mul_sigma_one_iff` — the biconditional form (T5): `RiemannHypothesis.CombBridge`'s
  identity is not merely necessary for `f = Λ`, it is sufficient.
* `existsUnique_mul_sigma_one_eq` — the existence-uniqueness form (T5): exactly one arithmetic
  function convolves with `σ₁` to give `log ∗ id`.

## What is NOT proved / not attempted

T1 (`(sigma 1) 1 = 1`) and T2 (`IsUnit (↑(sigma 1) : ArithmeticFunction ℝ)` as a ring-unit of the
*whole* Dirichlet ring) are not stated as standalone public theorems in either corpus — the
mathematics they would supply is already discharged, inline, inside
`ClassicalRH.Confluence.DirichletCancel.eq_zero_of_mul_eq_zero_of_isUnit_apply_one` (which only
ever needs `IsUnit (h 1)`, the value-at-1 fact, never the whole-ring `IsUnit`), and the Mathlib
search above confirms no cheaper route to the whole-ring statement exists. Nothing is left open by
this gap: `sigma_one_cancel` is unconditional on `ArithmeticFunction ℝ` (no side hypothesis), so
every consumer of this brick needs only the theorems below.

## Tier and discipline

Theorem-grade: every theorem below is a closed composition of two already-proved theorems
(`RiemannHypothesis.CombBridge.vonMangoldt_mul_sigma_one`, proved from Mathlib's
`vonMangoldt_mul_zeta`/`zeta_mul_pow_eq_sigma`, and
`ClassicalRH.Confluence.DirichletCancel.sigma_one_cancel`), with `#print axioms` expected to
return the pure trio. Additive only: no existing file is touched, `RiemannHypothesis.lean` is
deliberately not edited (mirrors `SpectralBridge.lean`'s discipline).
-/

namespace RiemannHypothesis.DirichletCancel

open ArithmeticFunction

/-- **Λ CHARACTERISED BY THE CRYSTAL'S ROW SUMS (T4, the payoff), on `RiemannHypothesis`'s own
`CombBridge` copy of the identity.** Composing the already-proved cancellation
`ClassicalRH.Confluence.DirichletCancel.sigma_one_cancel` with
`RiemannHypothesis.CombBridge.vonMangoldt_mul_sigma_one` (`Λ ∗ σ₁ = log ∗ id`): the von Mangoldt
function is *the* arithmetic function whose `σ₁`-convolution is `log ∗ id`. -/
theorem vonMangoldt_unique (f : ArithmeticFunction ℝ)
    (H : f * ↑(ArithmeticFunction.sigma 1) =
      (ArithmeticFunction.log : ArithmeticFunction ℝ) * ↑(ArithmeticFunction.pow 1)) :
    f = (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) :=
  ClassicalRH.Confluence.DirichletCancel.sigma_one_cancel f _
    (H.trans RiemannHypothesis.CombBridge.vonMangoldt_mul_sigma_one.symm)

/-- The characterisation in biconditional form (T5): the comb bridge identity is not merely
necessary for `f = Λ`, it is sufficient. (The forward direction is the bridge itself, so the
statement is not vacuous.) -/
theorem vonMangoldt_mul_sigma_one_iff (f : ArithmeticFunction ℝ) :
    f * ↑(ArithmeticFunction.sigma 1) =
        (ArithmeticFunction.log : ArithmeticFunction ℝ) * ↑(ArithmeticFunction.pow 1) ↔
      f = (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) :=
  ⟨vonMangoldt_unique f, fun h => h ▸ RiemannHypothesis.CombBridge.vonMangoldt_mul_sigma_one⟩

/-- **Λ IS THE UNIQUE SOLUTION** (T5): existence (`RiemannHypothesis.CombBridge`) plus the
cancellation — exactly one arithmetic function convolves with the crystal's row-sum function to
give `log ∗ id`, and it is the prime comb's weight. -/
theorem existsUnique_mul_sigma_one_eq :
    ∃! f : ArithmeticFunction ℝ,
      f * ↑(ArithmeticFunction.sigma 1) =
        (ArithmeticFunction.log : ArithmeticFunction ℝ) * ↑(ArithmeticFunction.pow 1) :=
  ⟨(ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ),
    RiemannHypothesis.CombBridge.vonMangoldt_mul_sigma_one, fun f hf => vonMangoldt_unique f hf⟩

end RiemannHypothesis.DirichletCancel
