# V291 intended Lean surface — not yet compiled or dispatched

The paper argument passed independent review. These are proposed exact
formalization targets, not Lean proofs or kernel-checked signatures. Root
owns this specification; a separately gated formalizer may add necessary
helpers but must not weaken the mathematical hypotheses/conclusions.

## Foundation and exact objects

Compile and audit V288 first; import `EndpointMass` (and its source-matched
`TwistedLocalizationBound` supplier). Reuse V287.blk and V288.endpointMass /
localizationR unchanged. For the prime-objective corollary import frozen
`WindowLPFindings` from V282 as well; do not replace its rpow kernel with a
new unrelated definition. The block equality V287.blk=V282.blk is definitional.

```lean
namespace DesertTargetAudit.V291
open Finset

noncomputable def endpointCoeff (x w : ℝ) (n : ℕ) : ℝ :=
  if n ∈ DesertTargetAudit.V287.blk x w then
    ∑ m ∈ (DesertTargetAudit.V287.blk x w).filter
      (fun m => m ≠ n ∧ 1 < Nat.gcd m n),
      |Real.sqrt m - Real.sqrt n| / ((n : ℝ) * m)
  else 0

noncomputable def windowN (x : ℝ) : ℕ := ⌈4 * x⌉₊ - 1
noncomputable def lowerPrimes (x : ℝ) : Finset ℕ :=
  (DesertTargetAudit.V287.blk x 2).filter Nat.Prime

noncomputable def primeDeficit (x : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ p ∈ lowerPrimes x, Real.log p - g p

noncomputable def primeObjective (x w : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (DesertTargetAudit.V282.blk x w).filter Nat.Prime,
    DesertTargetAudit.V282.kW x w p * g p
```

For model hypotheses below set N:=windowN x, y0:=(N+1)/2 (natural division).
This y0 equals ceil(N/2); prove/use its exact relation rather than assuming
real x is integral. Use the original box and divisor rows literally:

```lean
(hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
(hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n)
(hW : ∀ m, (windowN x + 1) / 2 ≤ m → m ≤ windowN x →
  ∑ d ∈ Nat.divisors m, g d = Real.log m)
(hJ : DesertTargetAudit.V288.endpointMass g (2*x) 2 ≤
  DesertTargetAudit.V288.localizationR (2*x) 2)
```

No premise bounds Lambda's signed sum or prime distribution. hJ is a
hypothesis for arbitrary g; actual Lambda feasibility must use compiled
V288 after that unit passes its own review, not an unproved custom axiom.

## Required mathematical endpoints

1. **Coefficient identity/nonnegativity.** For real x>=2,w>1 and any g,
   endpointMass(g,x,w) = sum_(n in blk x w) endpointCoeff(x,w,n)*g(n).
   endpointCoeff is nonnegative and zero off its block. Preserve one unordered
   edge, once at each endpoint, with no spurious factor 2.

2. **Remote-quarter lower bound (E).** For every real x>=128 and composite
   n in blk(x,2) (hypothesis `¬ Nat.Prime n`; n>1 follows from membership),

```lean
1 / (256 * Real.sqrt 2 * (n.minFac : ℝ) * Real.sqrt x)
  ≤ endpointCoeff x 2 n
```

   Also prove `1/(512*x) ≤ endpointCoeff x 2 n` and, on blk(x,4),
   `1/(1024*x) ≤ endpointCoeff x 4 n` for composites. Every proper prime power
   is included. Use exact remote half-open intervals and a proved lower count
   of multiples; finite numerical enumeration is not a replacement.

3. **Joint total deficit (D).** Under x>=128 and hg0,hgB,hW,hJ above,

```lean
primeDeficit x g + ((lowerPrimes x).card : ℝ) * (Real.log 2 - g 2)
  ≤ 1024 * (1 - 1 / Real.sqrt 2) *
      ((Real.log (4*x))^2 + 3 * Real.log (4*x))
```

   The first useful intermediate is the same left side bounded by
   `1024*Real.sqrt x*V288.endpointMass g (2*x) 2` without hJ.
   Derive g(1)=0; enumerate the four distinct divisors of 2p for p in A;
   prove 2p lies in B/Y, and show g(2p)=log(p)-g(p)+log(2)-g(2).
   The lower bound at 2p uses minFac(2p)=2, and summing uses the coefficient
   identity and nonnegative g. Do not omit the common-offset term.

4. **Prime-objective distance (P).** Under the same hypotheses and
   `hw : w=2 ∨ w=4`, prove

```lean
|primeObjective x w g - primeObjective x w ArithmeticFunction.vonMangoldt|
  ≤ 7168 * (1 - 1 / Real.sqrt 2) *
      ((Real.log (4*x))^2 + 3 * Real.log (4*x)) / Real.sqrt x
```

   Reuse V282.kW and prove the elementary `|kW|≤7/sqrt(x)` envelope over
   the actual block. Upper primes lie in Y and are pinned by their own W
   rows. The lower-prime deficits are nonnegative by the box. This is a
   prime-only distance statement, not a bound on the actual prime objective.

5. **Composite cover (C), separately scoped finite lemma.** On columns
   {1,...,N}, j=endpointCoeff x 4, arbitrary residual r, M>=0 and
   `r n ≤ M/sqrt(x)` on composite n in U imply
   `r n - 1024*M*sqrt(x)*j n ≤ 0` there. Sum the positive-part box costs,
   retaining every low and prime column, with exact added price
   `1024*M*(3*log(4*x)^2+7*log(4*x))`. For the stated endpoint-price
   certificate class, `|y|≤K/sqrt(x)` gives M=7+3K. Do not silently extend
   this bound to arbitrary signed numerical cut fields G^Tz.

The first formalization unit may stop at the coefficient and joint-deficit
endpoints if explicitly scoped that way; P/C remain paper-only until separately
proved. Completion of a subset must not be called a proof of all V291 claims.

## Build and review requirements

No source-only artifact counts as a proof. Use fresh source-matched upstream
objects, default Lean limits, complete transitive axiom inventory with exactly
one record per constant, only propext/Classical.choice/Quot.sound, and independent
nonauthor Lean review. Preserve frozen inputs and old verifiers. Run all builds
through the shared slot with whole-job accounting; Docker resource admission
is still unresolved. There is no formalizer or build dispatch from this file.

This unit supplies a quantitative necessary constraint in the stronger
J-feasible model. It supplies no absolute signed prime/W estimate, no result
for old finite-twist/L-only feasible sets, and closes no S/I/TwoWidthBound node.


## Additional reviewed paper target (F)

Under endpoint (D)'s full hypotheses plus explicitly
`hJU : V288.endpointMass g x 4 <= V288.localizationR x 4`, for w=2 or4:

```lean
|DesertTargetAudit.V282.deltaW x w g - DesertTargetAudit.V282.detBlk x w|
  ≤ 7168 * (1 - 1 / Real.sqrt 2) *
      ((Real.log (4*x))^2 + 3 * Real.log (4*x)) / Real.sqrt x
    + 14336 * (3 * (Real.log (4*x))^2 + 7 * Real.log (4*x))
```

Use (E) to bound total composite mass for g and actual vonMangoldt by
1024*x*R_U each, then the kernel bound and (P). Actual vonMangoldt J_U
feasibility must come from compiled V288. This target has independent paper
PASS in CLAUDE_FULL_REVIEW.json, not a Lean proof. A core E/D-only unit leaves
this target paper-only; no blanket V291 proof claim is then permitted.
