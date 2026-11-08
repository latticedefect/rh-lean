# Independent V291 P/F review

**PASS at P/F relative-distance scope.** Reviewer `/root/v291_pf_review` is not
candidate author `/root/v291_pf_author`. There are no mathematical corrections.
This report does not promote canonical proof state.

The reviewed candidate freeze is
`91ec7dee98a10d50f9fdaf8c99f39fbb05384a093a821a5cc266f530507af0ba` (22 pins),
mathematical source `a27a23559a5a8fd1da29922e16d7f94d778bd2b0435f4d9cab37acd641dc0077`,
and audit source `85d807ac59776223325bf3295c1555e75e0b820df6a88dea25d50e119880f827`.
I compared original specification `830e2141…`, `INTENDED_PF.md` `87b788ed…`,
the full candidate, and the substantive V282/V288/accepted E/D suppliers.
The same-turn 108-manifest/8,533-file recovery supplied by root was reused.

## Intended objects and hypotheses

`primeObjective` and `compositeObjective` (source lines 23 and 27) are exactly
the prime restriction and complete nonprime complement of V282's original
kernel sum. The blocks are `Ico ceil(x) ceil(w*x)`, retaining real half-open
endpoints. Every proper prime power remains in the nonprime complement.
`ExpectedSurfacePF.lean` independently expands the block, window, rpow kernel,
prime/composite restrictions, full sum and original determinant; eight `rfl`
equalities bind them to the imported definitions. The determinant expansion
retains the actual Mangoldt-minus-one data, not a replacement objective.

The two final typed checks quantify all real `x >= 128`, exactly `w=2 or4`,
and arbitrary `g : Nat -> Real`, with literal nonnegative/log box on
`1..ceil(4*x)-1` and divisor rows from `(N+1)/2` through `N` using natural
division. P retains J_B. F retains both J_B and the additional J_U. Constants
7168 and14336 and every logarithm and square-root argument match the original
P/F statements. No hypothesis asserts a signed Mangoldt estimate.

The kernel envelope (line57) uses the exact V282 block count and rpow identity,
positivity and `a>=x` to establish `abs(kW)<=7/sqrt(x)`. Upper prime pinning
(line135) uses the proved exact natural row endpoints and the prime's own W
row. The difference is then supported on lower primes (line148). Their
deficits are nonnegative by the box. Crucially, line203 removes the accepted
D common-offset term only after deriving `g(2)<=log(2)` and its nonnegative
cardinality multiple. Multiplying the deficit bound by the kernel envelope
gives P (line218), with no prime-distribution premise.

For F, accepted E gives the complete composite mass bound (line238), including
prime powers. Actual Mangoldt mass (line275) uses the proved V288
`endpointMass_vonMangoldt_le`; its feasibility is not an extra assumption.
The two masses, exact width-four price and kernel envelope produce the
14336 composite distance (line296). The full prime/nonprime partition
(line361), V282 `detBlk_eq_deltaW` and the triangle inequality give F
(line369). These are relative bounds only.

## Independent kernel and axiom evidence

One admitted empty-output build compiled V287, V288, E, D, V282, transfer,
transfer audit, the independent typed harness and its separate module-owned
audit. All nine Lean targets exited0 at default limits in57.933 seconds total.
All seven project objects and the transfer audit log are byte-identical to the
author evidence. Runtime peak observed footprint was1,053,286,816bytes within
the16GB/one-thread/900-second admission; the shared slot and legacy lock drained.

Lean4.28.0 executable and native preparation08c50af5 are pinned. The92 direct
module identities comprise87 pinned library source/object identities and five
freshly rebuilt project suppliers. Mathlib revision is
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The upstream cache was hash-matched;
it was not rebuilt from source. Full imported-module membership, not namespace
prefixes, covers35 candidate constants:19 source declarations, zero private
source declarations and16 generated constants. All35 transitive axiom records
match the author in order and content. All24 harness constants (22 source,
two generated) are separately audited. Only `propext`, `Classical.choice` and
`Quot.sound` occur. All559 direct constant references and22 frozen pins match.

The original runner exited1 **after all nine compilations** because its final
comparison expected `declaration` keys in the historical author's `name`-keyed
JSON records. The raw log and admitted runner remain unchanged. Root authorized
metadata-only recovery; `finalize_evidence.py` normalizes that key and verifies
every remaining audit, module, dependency, object, harness and pin assertion,
including exact equality to normalized author `BUILD_RESULT.json` ade401d2.
The extractor's first metadata-only attempt also encountered an absent parser
hash field; its retained v1 is documented in `POSTPROCESS_ACK.json`. The final
extractor instead checks the unchanged frozen parser digest and exits0. There
was no Lean retry or mathematical edit. `VALIDATION.json` distinguishes the
nine successful kernel exits and successful metadata validation from the
original wrapper/postprocessor exit1.

## Boundary

P and F are fully proved implications with the explicit original feasible-model
hypotheses. They supply no absolute signed prime/W bound, no composite-cover
C endpoint, no LP optimum or converse, no TwoWidthBound, S, I or RH claim.
Accepted actual-height and core E/D scopes remain unchanged. Root owns any
integration or canonical promotion. No review jobs remain live.
