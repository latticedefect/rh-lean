# V197 uniform original composite escape cost

Status: `lean_candidate`, author verification PASS; independent intended-object review pending.

`UniformEscapeCost.lean` proves one K>0 selected before all positive n,m,
every actual b:ShellIndex m, ordered i,j:ShellIndex n and every epsilon>0,
such that the unchanged actual V191.compositeEscapeCost is at most
K/epsilon². The originally requested 0<epsilon<=1 endpoint is explicit.
There is no profile-nonzero, C-nonzero, whole-profile-nonmatch, per-triple
constant or assumed cost bound in either endpoint.

The exact original ordered coefficient is

```
a_rs(v) = (v_r E_s(v) - v_s E_r(v))/2.
```

The full ambient product rule is proved from actual V188 smoothness and
coordinate projections. With ||v||<=1 and ||E(v)||,||DE(v)||<=A, coordinate
contraction and operator composition give ||a_rs(v)||<=A and
||Da_rs(v)||<=2A, retaining the literal half and every ordered r,s.
The unchanged coordinateTangent r s v is bounded by 2||v||, including the
diagonal. Applying the full ambient coefficient derivative to this tangent
bounds each original term by 4A. Summing all 64 ordered Fin8-by-Fin8 terms
in the unchanged V190.compositeEscapeDivergence gives |D(v)|<=256A.

The original sphere is a probability space. The proof uses V191's already
proved unconditional absolute-divergence integrability and integral_mono on
sphereMeasure to integrate the pointwise bound. V196 provides one K0>0
before all actual shells, triples, positive epsilon and sphere points, with
A=K0/epsilon². Hence K=256K0>0 controls the exact V191 cost for every
positive epsilon. It does not reauthor smoothness, frame identities or IBP.

Physical k/12, both b appearances, both inverse norms, literal
return-after-outer order, original profiles/cutoff/epsilon powers, all
ordered frame terms, diagonal terms, the half factor, complete shell domains
and original probability sphere measure are retained by unchanged imported
definitions. Zeros, stationary fields and profile matches remain included.

The compiler graph is the union of the actual V191 integration branch and
V196 field-bound branch. Twenty supplier modules in INPUTS.compiler_modules,
UniformEscapeCost and Audit give22 fresh targets. The standalone checker
verifies all251 unchanged baseline source/object/log identities and all41
immutable source/release/context pins. The42nd pin, NEXT_TASK, is historical
navigation excluded from compiler enforcement and separately matches at
freeze. The offline image pins Lean4.28.0 and Mathlib
8f9d9cff6bd728b17a24e163c9402775d9e6a365. The portable checker has no
owner-driver dependency; author writes and builds were separately guarded.

The final fresh combined validation passed at default limits:

```sh
python3 research/candidates/v197-uniform-escape-cost/check.py --output .build/v197-author-final --upstream .build/source-rebuild-final-2026-10-31 --docker
```

The first complete attempt compiled all20 suppliers and encountered one
unknown norm-simplification lemma in the new proof plus one sequencing-style
warning. Explicit norm(2)=2 and a sequencing cleanup resolved both. Only the
affected proof/audit were then rebuilt successfully before final fresh
combined validation. All20 supplier triples equal the initial build; both
own source/object/log triples equal the successful affected build. Final
logs contain no errors or warnings. Commands, original failure, affected
iteration, final results, comparisons and preservation are retained.

The complete defining-module audit covers nine constants: eight public,
zero private and one generated endpoint `_simp_1_1`. Only `propext`,
`Classical.choice` and `Quot.sound` occur. No admissions, unproved custom
axioms, native shortcuts or raised proof limits are used. FREEZE.json pins
the complete author package. No author jobs remain live.

No epsilon optimization, original-weight summation over prime powers,
composite-to-pair transfer, baseline sign, independent signed-height bound
or RH implication is claimed. The proved actual-height connection remains;
uniform actual H-G transfer, independent signed every-height control and
exact RH implication remain distinct open obligations. No successor runs.
