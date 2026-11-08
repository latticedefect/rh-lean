# Accepted V189 actual composite rotation amplitudes

**Lean verified with independent intended-object review.** For arbitrary real
composite parameters and every ordered r,s:Fin8, independently define

    a_rs(v) = (v_r*E_s(v)-v_s*E_r(v))/2,
    B_rs(v) = (a_rs(v):Complex)*exp(+I*t*phi(v)).

The exact V188 field and original phase are retained. There is no extra cutoff.
For every epsilon>0 and real t, these are globally smooth, locally zero near
C-zero/profile-zero points, with zero full ambient derivatives on those strata.
Under explicit P,Q!=0, the exact product rule is

    DB_rs(v)[w] = exp(+I*t*phi(v)) *
      (Da_rs(v)[w] + I*t*a_rs(v)*Dphi(v)[w]).

The phase derivative is the actual V181 covector C/(8PQ). Regular stationary
C=0 is included. Exact positive-shell sphere restrictions display the original
phase/profiles and preserve physical k/12, both b occurrences, both inverse
norms, literal order, all ordered indices and the factor1/2. These are ambient
derivative restrictions; no phase differentiability at profile zeros is asserted.

[Source](CompositeEscapeOscillation.lean), [independent review](review/REVIEW.md),
[validation](review/VALIDATION.json), [axiom audit](evidence/Audit.log).
All 14 fresh source/object/log triples match; 251 upstream identities are
checked. All 24 defining-module constants (21 public,
0 private, 3 generated) pass exhaustive transitive axiom checks
at default limits, with only permitted standard axioms and no empirical premise.

The proved actual-height connection is retained. Frame sums, integration by
parts, cost/height, signed control and the exact RH implication remain open.
No decay or manifold-derivative theorem is claimed. Frozen TASK/REPORT preserve
the author stage; RELEASE/current STATE register acceptance.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v189-composite-escape-oscillation/check.py --output .build/v189-native
```

Immutable input pins remain enforced; NEXT_TASK is historical navigation.
A focused commit and verified normal push precede another unit.
