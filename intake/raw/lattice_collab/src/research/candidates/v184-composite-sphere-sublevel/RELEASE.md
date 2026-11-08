# Accepted V184 actual composite sphere sublevel bound

**Lean verified with independent intended-object review.** One constant K>0
works for every positive outer shell m and return shell n, every actual b and
ordered i,j outside V158.outerProfileMatch, and every epsilon>0:

    sphereMeasure.real {y : ClockSphere | ||C(b,i,j)(y)|| <= epsilon}
      <= K * (m^8 * n^8 * epsilon)^(1/3840).

C is exactly the unchanged V181 orthonormal composite cross-gradient vector
at physical k/12 indices. The measure is the original sphere probability
measure. Both b occurrences, literal product order and both inverse norm
factors are retained through the existing definitions. K is independent of
all shells, indices and epsilon.

The new signed-chart numerator identities transfer V183's arithmetic gap to
both charts. Exact component bounds, chart preimages, measurability and finite
volume connect the generic polynomial estimate to the actual sphere set.
The field-norm degree eight gives cross-gradient degree fifteen. Chart
substitution gives degree at most thirty in seven variables, so the existing
proved exponent 1/(d*2^k) becomes 1/(30*2^7)=1/3840. These are derived,
conservative bounds; no optimality, new root level or numerical phenomenon
is asserted. No empirical premise occurs.

[Sphere proof](CompositeSphereSublevel.lean), [chart proof](CompositeChart.lean),
[independent review](review/REVIEW.md), [validation](review/VALIDATION.json),
[complete axiom audit](evidence/Audit.log). All ten fresh author/reviewer
source/object/log triples match; all 251 upstream identities are checked.
Both new defining modules are exhaustively audited, including generated and
private constants, using only permitted standard axioms at default limits.

This is a polynomial-vector sublevel law. Tangency, phase regularity across
zero profiles, almost-everywhere conclusions, oscillatory decay, uniform
escape cost, height bounds, independent signed control and RH remain separate.
The proof assumes neither tangent identification nor evaluated P,Q nonzero.
Frozen TASK/REPORT preserve the author stage; RELEASE/current STATE register
acceptance.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v184-composite-sphere-sublevel/check.py --output .build/v184-native
```

The checker compiles original prior proof paths and both new modules, with
immutable suppliers pinned. NEXT_TASK's recorded hash remains historical
task-selection evidence. A focused commit and verified normal push precede
another proof unit; resolve the actual commit from Git after success.
