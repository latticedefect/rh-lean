# V173 next substantive target

The positive-odd four-square lower law is now supplied by this release once
its final gate passes. Do not redo modular splitting, Hurwitz division,
labelled ideals, norm correction, generator realization or label separation.

Next prove the actual odd-split eight-square lower count, then transfer it
through the already verified V171 actual-shell injection.

For n≥1, use k=0,...,n−1 and concatenate ordered signed tuples of norms
2k+1 and 2n−(2k+1). Both levels are positive odd. Prove the concatenation lands
in the literal V171 EightSquareShell n and that the first four coordinates
recover k from their squared norm; both tuples are recovered coordinatewise.
This gives an injection from the dependent disjoint union of product levels.
No multiplicity or overlap assumption may replace that injection.

Use V173 `odd_le_fourSquareCount` on both levels and finite cardinality laws:

    R8(2n) ≥ Σ_{k=0}^{n−1} (2k+1)(2n−2k−1),
    3 * Σ_{k=0}^{n−1} (2k+1)(2n−2k−1) = 2n³+n.

These concatenation, cardinality and exact finite-sum steps remain OPEN.
Use integer/rational algebra to avoid silent truncated division. With V171
`eightSquareCount_le_shellCard`, the intended consequence is

    3 * shellCard n ≥ 2n³+n  for every n≥1,

hence a universal positive cubic lower bound on the actual denominator's shell
factor. Preserve every signed/ordered tuple, zero coordinates and all n,
including even and ramified levels; physical k/12 is already retained by V171.
Read exact V171 ShellFrame.lean definitions and saved counting evidence first.

After this theorem, separately combine V170's exact signed residual bound with
V115 collisionNormalization≥2 to derive decay. Original-weight summation,
baseline calibration, actual-height reader control and the three distinct RH
duties remain open; cubic growth alone is not an RH proof.

Keep the minimal map and dependency graph current. Require intended-object
Lean at default limits, standard transitive axioms, source-matched fresh build
and independent nonauthor review. Preserve branch/ and all frozen releases.
