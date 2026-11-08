# V291 composite endpoint coefficients and joint deficit

**Independently Lean verified, core endpoints 1–3 (E/D) only.**

For every real x >= 128 and composite n in [x,2x), the incident coefficient is at least
`1/(256*sqrt(2)*minFac(n)*sqrt(x))`. The uniform consequences are `1/(512*x)`
on [x,2x) and `1/(1024*x)` on [x,4x). All proper prime powers and real endpoints remain.
The exact expansion of endpoint mass as the sum of coefficient times g has no factor two.

For arbitrary g satisfying the original nonnegative/log box, divisor rows W and upper-block
endpoint-mass bound J, the joint deficit is at most
`1024*(1-1/sqrt(2))*((log(4*x))^2+3*log(4*x))`.
The joint deficit includes `card(lowerPrimes x)*(log(2)-g(2))`; no common offset is discarded.

[Exact scope](INTENDED_CORE.md) · [Independent review](review/REVIEW.md) ·
[Release](RELEASE.json) · [Reproduction](REPRODUCE.md)

Both mathematical modules and their audit were rebuilt independently with fresh V287/V288
suppliers. All five objects and the audit log match the author's build. There are 95 owned
constants, each with exactly one transitive axiom record, using only propext, Classical.choice
and Quot.sound. An independently written typed harness checks the intended definitions and
statements; its 21 constants have their own complete audit. Default Lean limits were used.
The upstream Mathlib compiled cache was source-matched, not rebuilt from source here.

The original specification is retained verbatim in evidence/ORIGINAL_INTENDED_STATEMENT.md.
The only definition-surface repair parenthesizes the primeDeficit summand `(Real.log p-g p)`.
Author development records remain historical evidence; the independent review supplies acceptance.

P/C/F, an absolute signed prime bound, LP optimum, converse, TwoWidthBound, S, I and RH remain
outside this unit. Existing actual-height transfer is unchanged. This result supplies structural
arithmetic constraints, not the missing universal signed estimate.
