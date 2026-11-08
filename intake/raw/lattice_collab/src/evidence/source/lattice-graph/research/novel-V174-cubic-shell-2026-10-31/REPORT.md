# V174 actual-shell cubic growth and signed residual decay

For every n≥0, the complete actual shell cardinality r_n satisfies

    2n³+n ≤ 3r_n.

For every n≥1, the literal residual denominator D_n=r_n L_n satisfies

    4n³+2n ≤ 3D_n,    hence    (4/3)n³ ≤ D_n.

One fixed C≥0, chosen before every n≥1, bounds both

    |V159.e_n n| ≤ C/n,
    |V158.signedHistoryCoefficient n − V159.c_id| ≤ C/n.

The same C works for both inequalities. It is 3K/4 from the existing V170
existential uniform K; no numerical value or computable C is asserted.

## Construction and preserved objects

`OddSplit.lean` injects the full dependent disjoint union of ordered signed
four-square levels of norms 2k+1 and 2(n−1−k)+1, for k:Fin n, into the literal
V171 EightSquareShell n. The first four-coordinate norm recovers k; both
blocks are recovered coordinatewise. Finiteness and exact sigma/product
cardinalities retain all signs, orderings and zero coordinates, without a
quotient or overlap premise. V173 supplies each positive-odd lower count.

`OddSum.lean` proves the exact all-n identity 3Σ L_k R_k=2n³+n by induction,
explicitly using k<n to control natural subtraction. `CubicShell.lean`
combines it with the original V171 injection. The physical k/12 lattice scale
and complete actual shells are inherited through that proved embedding.
The V115 actual collision normalization L_n≥2 gives the original denominator
bound; no alternate normalization is introduced.

`ResidualDecay.lean` applies V170's complete signed-source bound to that
literal denominator. Both signs, the fixed full outer populations, original
multiplicities and symbolic baseline remain. No stronger arbitrary-varying-
outer uniformity is inferred from V170's fixed-population constant.

## Validation and limits

The release gate is a fresh combined default-limit pinned Lean 4.28 build,
complete environment/public/supplier transitive axiom coverage, exact frozen
source/object imports, unchanged prior Lean paths, and independent nonauthor
review. Only propext, Classical.choice and Quot.sound are permitted.
Before VALIDATION.json records these gates, the package remains a Lean candidate.
No statistics or external calculations supply any proof premise.

These are per-shell arithmetic and residual laws. Original-weight summation,
actual mixed-reader/off-profile remainder calibration, numerical baseline
value/sign, independent height-dependent reader control, uniform H−G transfer
and exact moving-height implication to RH remain open. The earlier actual-height
connection is preserved. The bounded next-source reconciliation is saved in
analysis/root/WEIGHTED_NEXT_LOOKUP.json; it does not promote paper reader claims.
