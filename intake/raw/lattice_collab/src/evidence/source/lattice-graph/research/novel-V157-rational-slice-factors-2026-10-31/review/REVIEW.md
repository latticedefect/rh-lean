# V157 independent proof review

**PASS at the stated Lean scope.** No correction to the frozen mathematical
sources or their report is required. Semantic findings are recorded in
[SEMANTIC_REVIEW.md](SEMANTIC_REVIEW.md); the reproducible machine checks and
exact input/artifact hashes are in [REVIEW_VALIDATION.json](REVIEW_VALIDATION.json).

For every rational full8 b,a with b supported on {0,2,4}, b4≠0, full FieldUnit a
and actual identity admission ScalarSymmetric, the proof constructs rational
F,P and N>0 with Q=q(b)>0 and

    B=(Q*N)^(-1) L_P L_F,  q(F)=q(P/Q)=N.

The literal identity holds on every real vector. For every rational i≠0,j,
`L_j L_i/q(i)=B` on every real input iff `j=B(bar(i))` and
`i∈span_Q(bar(P),F)`. Every represented pair has equal positive norms.
All coordinate-zero strata remain; every real scalar operator, including ±I,
is excluded. V156 supplies the full arbitrary-multiplier admission kernel;
V144/V133 supply the complete real plane law after the actual product and
positive Gram have been proved. Rational plane descent is proved explicitly.

A fresh independent offline build compiled RationalConic, SliceFactors,
FactorAdmission, Inventory and Audit at default limits. All five objects are
byte-identical to the author objects. Toolchain: pinned image
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`,
Lean4.28.0, mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
The first sandbox attempt could not access the Docker socket and compiled
nothing; its diagnostic is preserved. The authorized retry exited0 cleanly.
All candidate inputs were unchanged across the build.

Independent source enumeration and environment attribution cover34public,
25private and13generated declarations. Together with42named upstream suppliers,
114distinct declarations have transitive audits (173raw audit outputs), using
only propext, Classical.choice and Quot.sound. No admissions, custom axioms,
native shortcuts, raised limits or disabled linters were found. The complete
56source/object import closure matches preserved V156/V144 release evidence,
and actual search-path precedence resolves every imported object correctly.
All author, arithmetic, product, classification and discovery freezes match.
The earlier arithmetic wrapper is checked against its preserved stage bytes.

The unchanged same-depth independent discovery replay matches both certificate
files:16checks,282polynomial entries. The original PB table parser and all64terms
of each product were checked. This exact external certificate is not a Lean
premise. All7421priorresearch Lean paths and53separate Prime paths are unchanged;
the only5newLean files are the three proof and two audit modules. The bounded
historical evidence retains29sources/35excerpts/3inventory comparisons; its
mutable DIRECTORY_INDEX input is preserved as a byte-identical review snapshot.

No original lattice/shell realization, source multiplicity, original-weight
estimate, wider outer/Galois coverage or RH obligation is promoted. Uniform
transfer, signed every-height control and the exact moving-height implication
remain separate. NEXT_TARGET correctly requires map/history reconciliation
after release before another derivation. No jobs or successor remain.

Read-only recheck:

    python3 lattice-graph/research/novel-V157-rational-slice-factors-2026-10-31/review/verify_review.py
