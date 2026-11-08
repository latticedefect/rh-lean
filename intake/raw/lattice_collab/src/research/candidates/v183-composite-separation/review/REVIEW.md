# V183 independent proof review

**PASS at the actual arithmetic coefficient-separation scope.** Reviewer
`/root/v183_review` is neither author `/root/v183_composite_separation` nor
metric-helper author `/root/v183_composite_separation/metric_helper`.

For every positive natural outer shell m and return shell n, every actual
b and ordered i,j, failure of V158's independent whole-sphere profile predicate
implies a V181 cross-gradient coefficient of absolute value at least
`(6^16 * (12^4*m*n)^8)^(-1)`. The original-coordinate endpoint has bound
`D^(-1)`, with `D=(12^4*m*n)^8`. These are explicit clearing denominators;
minimality is not claimed.

I inspected both complete defining modules and the substantive supplier
statements. The raw integer input, composite and oriented `P*dQ-Q*dP`
polynomials are independently defined. The raw map is literally
`star j (star i (star b (star h (star (octConj b) v))))`. Extracting physical
`k/12` contributes four factors, including both b occurrences; the unchanged
normalized collision contributes inverse shell norms m and n. Degree-eight
field-norm scaling gives D. The input Q remains unnormalized, so the exact
cross-gradient carries one D. Its coefficient is an integer divided by D.
V182 supplies a nonzero component on the exact whole-sphere complement,
and a nonzero integer coefficient has absolute value at least one.

The generic metric bridge retains the diagonal monomial product and the
additional covector scale. Homogeneity forces degree fifteen for each nonzero
coefficient; the proved coordinate-scale lower bound `1/6` yields `6^16`.
No coefficient gap, nonvanishing evaluation or missing estimate is assumed.

The fresh offline pinned Lean 4.28.0 build passes at default limits for all
eight original-path targets. Their source/object/log hashes match the author;
251 upstream triples, all 21 frozen members and all 18 declared inputs match.
The exhaustive defining-module audit covers 46 constants: 35 public,
11 generated, zero private. Only `propext`, `Classical.choice`, `Quot.sound`
occur transitively. Seven mathematical logs are empty. The initial Docker
socket restriction was resolved before compilation. The successful run had
network disabled and repository sources mounted read-only.

No generic-real arithmetic gap, pointwise/AE nonvanishing, zero-set estimate,
sphere decay, uniform cost, height estimate, signed control or RH implication
is established. The actual-height connection and three distinct RH obligations
retain their prior scope. No proof, frozen evidence, Git or canonical state was
edited. No reviewer build or successor remains live. Root owns registration,
focused commit and verified normal push.

Reproduce with a fresh output directory:

```sh
python3 research/candidates/v183-composite-separation/check.py --output .build/v183-review-fresh --upstream .build/source-rebuild-final-2026-10-31 --docker
```

Exact commands, environment, declarations, suppliers and comparisons are in
`VALIDATION.json`, `BUILD_RESULT.json`, `COMMANDS.json`, `DECLARATIONS.json`,
`COMPARISONS.json` and the retained logs beside this review. The historical
NEXT_TASK pin matches at review time; only its 17 immutable supplier/release
companions are enforced by the reproduction checker.
