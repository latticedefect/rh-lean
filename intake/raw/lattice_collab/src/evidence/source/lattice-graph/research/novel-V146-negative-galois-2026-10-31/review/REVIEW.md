# V146 independent nonauthor review

**PASS at the stated Lean scope.** Reviewer: `/root/v146_review`.
The reviewer did not author any V146 mathematical or discovery source and
modified only this new review directory and the assigned runtime packet.
No proof correction was required. The frozen author manifest SHA256 is
`1ba44c8bef8a07c916456814a2d2768fe59f38bca6547ff5efb587bc3020ad75`;
the author validation SHA256 is
`65614735974e98c8b6e05ed913b208ee0dfb46786970db085ae38ddfa2d3af48`.

The exact endpoint `DesertOctavian.V146.negative_rational_admission_iff`
quantifies over both Boolean delta/kappa labels and all rational s,u,t,w.
Its only mathematical premises are `s²+t²=2(u²+w²)` and nonzero actual
`quaternion s u t w`. It derives nonzero U and classifies existence of a
same-field rational multiplier satisfying **FieldUnit** and the actual
normalized **ScalarSymmetric** condition. For kappa positive the criterion
is the selected boundary `s=0` or `t=0`; for kappa negative it is either
boundary or either of the two rational conics. This does not assert that
every U is admitted, nor that an admitted operator has ordered factors.

`NegativeCore` defines the literal sign map and negative operator using the
preserved `fieldMul`, `outer` and `normSq`. The upstream outer is precisely
`star b (star h (star (octConj b) v))`, with its parentheses intact. The
preserved `weightedInner` has weights `(1,2,3,6,1,2,3,6)`.
`NegativeBridge.rawNegativeOperator_balanced` is proved by all eight source
coordinate identities; normalization uses `normSq(b)=4U` and its nonvanishing.
There is no unproved identification hidden in the actual-operator bridge.

`alpha_scalar_iff_constraints` proves necessity by actual basis evaluations
and constant field coefficients, and sufficiency by the whole weighted
bilinear identity. No s/t coordinate is divided out in this universal law.
The four explicit cases and the nonzero-stratum support iff theorems cover
all twelve s/t strata; zero kernels on the kappa-positive branches are
included. General-field uses retain `[Field K] [CharZero K]` and U≠0 where
needed. On the rational nonzero balanced domain, simultaneous s=t=0 or
u=w=0 is impossible. No individual u/w exclusion is added to the endpoint.

`NegativeUnit` proves both alpha inverse directions with denominator only
`2U`. Its scaling identity is equality of complete eight-coordinate field
products. `fieldUnit_iff_alpha` cancels the nonzero scale at every coordinate;
it is not a scalar norm test. The W, interior, B4 and B5 products retain
respectively one, one, one and three nonscalar cross equations. The actual
unit iff theorems transfer complete support and all these equations back
through alpha. Interior admission uses `xy=0`; boundary existence uses
explicit full-product witnesses. All existential labels inhabit the same
field as the multiplier, hence are rational in the endpoint. The rescaling
`negative_conic_rescaling_iff` checks both maps with halves/doubles and
correctly exchanges the two conic branches.

`negative_scalar_formula` keeps
`(-4t alpha0−4s kappa alpha4)/normSq(b)` explicitly. There is no skew-only
replacement. The independently checked discovery diagnostic has scalar
`2/5`, witnessing why the term matters. Coordinate t is not analytic height;
physical normSq is distinct from the field norm and from G/H arithmetic.

The independent fresh offline build used pinned Lean4.28.0 and mathlib
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`, default proof limits, and the
author's pinned image. All seven objects are byte-identical to the author
objects. Five mathematical modules build without diagnostic output; the
two instrumentation modules supply the complete source-matched audits.
There are 59 public,126 private,67 generated and14 supplier constants:
266 distinct named transitive audits,451 raw audit outputs. Only `propext`,
`Classical.choice` and `Quot.sound` occur. Environment enumeration by owning
module confirms that generated/private names are not omitted. Instrumentation
implementation auxiliaries are excluded as nonmathematical commands.

The independently derived actual mathematical import closure contains
5 new modules and23 preserved suppliers. All55 preserved source/object
pairs match their released hashes;32 are present but unused. Import lookup
order resolves the new modules to fresh objects and each supplier to its
recorded object. All7,349 prior research Lean paths and53 separate Prime
paths are unchanged. Exactly seven new Lean files are accounted for:
five mathematics and two instrumentation. No prior release or branch file
was altered. The first sandbox attempt could not access Docker; that failed
attempt is retained separately, followed by the successful authorized build.

The separate `PAPER_REVIEW.md` and `paper_check.json` pass at
paper_argument/exact_external scope. The independent certificate replay is
byte-identical; original-table reconstruction checks all four bidirectional
constant-row identities, twelve supports and full products. Rational B5
one-axis reduction and u/w-axis primitive descent remain paper, as the frozen
root report explicitly states. The discovery supplies no Lean premise.

`ROOT_REPORT_SCOPE.json` freezes the reviewed report, next-target prose and
root verifier. `REVIEW_VALIDATION.json` records complete hashes, audit names,
import closure and object equality; `verify_review.py` rechecks without
repairing evidence. Canonical promotion remains root/coordinator work.

Actual ordered-pair realization/completeness, original-lattice return,
full-profile converse and complete original-weight coverage remain open.
Uniform actual H−G transfer, signed every-height control and exact moving-
height RH implication remain separate open duties. This bounded review is
complete, with no live build job and no successor launched.
