# Exact RH interfaces

31 October 2026. Bounded source reconciliation; no new theorem or Lean build.
The [evidence](EVIDENCE.json) captures exact statements and saved axiom logs.
All 7,479 inventoried Lean paths are unchanged against their saved manifests.
The V120–157 additions have no explicit RH endpoint-name match in the saved
[query](NEW_ENDPOINT_QUERY.json); that text filter is navigation, not a
semantic absence proof. The older [endpoint audit](../../all-lean-rh-map-audit-2026-10-29/RH_ENDPOINT_REVIEW.md)
and its explicitly limited historical dispositions remain applicable.

| Existing Lean interface | Exact outstanding premise | Why current results do not supply it |
| --- | --- | --- |
| `Generations.riemannHypothesis_of_twisted_bound`, V116 `OriginalMellinRH.lean:329` | For one fixed real t, every ε>0, the compensated symmetric partial sums of Λ−1 are O(x^ε) as all x→∞. | The proposed G estimate is one-sided, tapered, uncompensated and restricted to X≤(log t)^a as t grows. No inspected supplier changes these quantifiers. |
| `Generations.rh_iff_mirror_eq_conj`, `HalfPair.lean:145` | At every nontrivial zeta zero s, 2^(1−s)=conj(2^s). | V149/V150's finite-dimensional profile signs and field-unit/Galois representation do not establish this equality at zeta zeros. |
| `Generations.riemannHypothesis_of_heightDefect_lt_two`, `HeightDefect.lean:274` | For every real window a,b, the actual zero-count heightDefect(a,b)<2. | This is a defect of zeta zeros, not the physical/field-norm imbalance. Its conclusion includes simplicity of every strip zero, stronger than RH alone. |

All three are genuine conditional interfaces with saved standard-only axiom
outputs. The Mellin copy is byte-identical to the historical source. Both other
component bodies occur unchanged in the saved merged `Generations.lean`; their
saved log entries are at lines 508 and 196. This reuses historical build
evidence and does not claim a fresh transitive build of those components.

The exact implication from the map's moving-height G-bound to Mathlib RH remains
an unfilled statement in the inspected dependency chain. This does not prove
that implication false or exhaust every possible historical reformulation.
The 29 October inventory still labels 128 other historical explicit-header
groups as catalogued rather than exhaustively transitively audited. Apparent
old closures relying on custom analytic axioms, admissions or propositions
equal to `True` must not be promoted to an RH proof.

The map must retain the existing interfaces and their precise premises while
keeping the actual-height return, uniform transfer and signed bound separate.
No route is closed by relabeling the algebraic profile symmetry as zeta-zero
symmetry, or by substituting a fixed-height premise for a moving-height one.
