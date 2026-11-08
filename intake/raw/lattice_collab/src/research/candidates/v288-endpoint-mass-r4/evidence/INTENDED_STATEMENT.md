# V288 endpoint-mass row — intended statement and paper derivation

Status: paper argument and uncompiled Lean interface, not a proved Lean unit.
Purpose: certify a single linear necessary constraint for the window LP that
dominates every bounded twist. It changes the feasible set; it is not an
equivalent numerical optimization and supplies no signed RH estimate.

Use the frozen V287L source at committed e7ace351085e57a6037b5b74ef4919d1111a0a8f.
Import its module and reuse DesertTargetAudit.V287.blk and its public lemmas.
Do not modify V287L or copy its 400-line development into a replacement module.

## Intended Lean surface (to be checked before any build)

```lean
namespace DesertTargetAudit.V288
open Finset
noncomputable def edgeSet (x w : ℝ) : Finset (ℕ × ℕ) :=
  (DesertTargetAudit.V287.blk x w ×ˢ DesertTargetAudit.V287.blk x w).filter
    (fun q : ℕ × ℕ => q.1 < q.2 ∧ 1 < Nat.gcd q.1 q.2)

noncomputable def pairWeight (m n : ℕ) : ℝ :=
  (Real.sqrt n - Real.sqrt m) / ((m : ℝ) * n)

noncomputable def endpointMass (g : ℕ → ℝ) (x w : ℝ) : ℝ :=
  ∑ q ∈ edgeSet x w, (g q.1 + g q.2) * pairWeight q.1 q.2

noncomputable def twistedLoad (g θ : ℕ → ℝ) (x w : ℝ) : ℝ :=
  ∑ q ∈ edgeSet x w, |θ q.1 * g q.1 - θ q.2 * g q.2| *
    pairWeight q.1 q.2

noncomputable def localizationR (x w : ℝ) : ℝ :=
  (Real.sqrt w - 1) / Real.sqrt x *
    ((w - 1) * Real.log (w * x) * (1 + Real.log (w * x)) +
      w * Real.log (w * x))

-- Target 1, unconditional on the actual Mangoldt function:
theorem endpointMass_vonMangoldt_le (x w : ℝ) (hx : 2 ≤ x) (hw : 1 < w) :
  endpointMass ArithmeticFunction.vonMangoldt x w ≤ localizationR x w

-- Target 2, arbitrary nonnegative g:
theorem twistedLoad_le_endpointMass (g θ : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) (hθ : ∀ n, |θ n| ≤ 1)
    (x w : ℝ) (hx : 2 ≤ x) (_hw : 1 < w) :
  twistedLoad g θ x w ≤ endpointMass g x w
end DesertTargetAudit.V288
```

Every real x >= 2 and w > 1 is retained, including noninteger endpoints.
The block is the exact half-open Ico of natural ceilings. Every prime power
remains, and the edge set counts m < n once with no diagonal or factor 2.

## Paper derivation

On an edge gcd(a,b)>1, V287.charge a b equals Lambda(a). If a is a prime
power, V287.minFac_dvd_of_gcd gives minFac(a)|b. Otherwise Lambda(a)=0.
Thus the endpoint sum equals charge(a,b)+charge(b,a), even when both
endpoints are powers of the same prime.

For x>0, V287.weight_le bounds the nonnegative pair weight by
c=(sqrt(w)-1)*sqrt(x)/(x*x). Therefore J <= c sum_edges (charge+reverse).
V287.pair_sum_le, product_sum_eq and card_dvd_le bound this by
c*((w-1)*x*sum_block Lambda(a)/minFac(a) + sum_block Lambda(a)).
Set M=ceil(w*x)-1. The existing sum_div_minFac_le, sum_vonMangoldt_le,
monotonicity of log, and final_algebra give EXACTLY localizationR.
This is the same scalar-charge tail already proved inside V287's main proof.
The new unit should reuse those public suppliers and only assemble the new
finite-sum conclusion; no prime distribution or RH supplier is added.

For Target 2 use abs(A-B)<=abs(A)+abs(B), nonnegativity of g,
abs(theta)<=1 and nonnegative pair weights; then sum. It follows that a
feasible row J(g)<=R implies every bounded-twist row. Do not claim the
converse. Averaging sign twists alone gives only J+NC_1<=2R, not J<=R.

## Scope and first review

Review these two statements and the source-to-proof dictionary independently.
Check exact endpoints, all prime powers, swap multiplicities, the constant,
normalizations, and reuse of public dependencies. Search for an existing named
endpoint-mass theorem before calling this a new project result.
The conditional total-deficit theorem, linear coefficient implementation,
LP experiments, asymptotic signed bounds and RH implications are separate tasks.
A helper identity is permitted only if needed for these two targets.
No compute or Lean build is dispatched by this paper packet.

Later formalization requires a fresh packet/gate, a source-matched fresh build
including frozen V287 suppliers, exactly one transitive axiom record per owned
constant, standard permitted axioms, no admissions or raised limits, and a
fresh independent Lean review before release. Do not weaken verifiers.

