# Accepted V198 uniform original off-profile correlation decay

**Lean verified with independent intended-object review.** One C>0 is chosen
before all positive shells n,m, actual b:ShellIndex m, ordered i,j:ShellIndex n
with whole-profile nonmatch, and every nonzero real t, such that

    norm(V177.outerCorrelation n hn m hm b i j t)
      <= C * (((m:Real)^16 * (n:Real)^16) / abs(t))^(1/7681:Real).

The requested abs(t)>=1 endpoint is explicit. This bounds the unchanged
original sphere integral: pointwise profile zeros and stationary points remain.
Physical k/12, both b appearances, both inverse norms, literal factor order,
original measure and complete shell domains are preserved.

For s=m^8*n^8 and u=abs(t), the proof chooses
 a=(s^2/u)^(1/7681) and epsilon=a^3840/s>0.
Exact power identities make the localization term 2^(1/3840)*a and the
cost contribution K_cost*a. Existing V191 and V197 theorems discharge both
analytic bounds. Thus C=C_loc*2^(1/3840)+K_cost>0 works uniformly.
The denominator 7681=2*3840+1 is derived exactly; no fitted exponent or
assumed decay premise occurs. See [CorrelationDecay.lean](CorrelationDecay.lean).

[Independent review](review/REVIEW.md), [validation](review/VALIDATION.json),
[axiom audit](evidence/Audit.log). All 23 fresh source/object/log triples
match; 251 baseline identities are checked. All 3 defining-module
constants (3 public, 0 private,
0 generated) pass full transitive axiom checks at default
limits, using only permitted standard axioms. The genuine V191 and V197
supplier branches are retained.

This result closes the actual off-profile correlation decay obligation only.
Original-weight summation, composite-to-pair transfer, baseline sign,
independent signed control, uniform H-G transfer and exact RH implication
remain separate open duties. Actual height remains proved. Frozen TASK/REPORT
retain the author stage; RELEASE/current STATE register acceptance.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v198-correlation-decay/check.py --output .build/v198-native
```

In shared motu check the driver before recovery and writes. Immutable pins
remain enforced; NEXT_TASK is historical navigation. A focused commit and
verified normal push precede another unit.
