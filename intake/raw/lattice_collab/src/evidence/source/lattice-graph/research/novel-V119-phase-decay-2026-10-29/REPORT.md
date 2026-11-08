# V119: actual pair integration and its remaining cost

The desert phase, smooth cutoff and integration-by-parts route now connect to
the original pair overlap in Lean. One absolute C>0 satisfies, for every
complete shell n>=1, noncolliding pair, epsilon>0 and t!=0:

    ||pairOverlap n t k l|| <= C*(n^8*(2epsilon))^(1/3840)
                              + escapeCost(n,k,l,epsilon)/|t|.

The theorem is actual_pairOverlap_bound_by_escapeCost in PairIntegration.lean.
The cost is an explicit finite derivative integral over the actual probability
sphere. No IBP identity, smooth zero-set extension, or phase identification is
assumed. The original conjugation order fixes the positive cross-gradient sign.

The next proof is a uniform escapeCost<=K/epsilon^2 estimate. Constants chosen
separately for individual pairs would not suffice. Uniform pair decay and the
original-weight transfer remain open pending this bound and the quantified
summation and limit argument.

Discovery tested two mechanisms. A Lean theorem with original Mangoldt/taper
weights proves positive quadratic-mixture variance does not preserve signed
order at large heights. A softened-clock energy candidate gives a half-log
budget at a scale that loses overlap with the actual clock, according to a
saved paper argument; only its exact marginal integral is Lean-proved. These
results narrow the next signed mechanism but give no signed upper estimate.
See discovery/REPORT.md for the finite modular tests and all proof boundaries.

Release verification uses a fresh eleven-module build, named transitive axiom
reports, independent reviews and unchanged-prerequisite manifests. The completed
outcome is recorded in VALIDATION.json. Only standard axioms are permitted;
there are no admissions, custom axioms, native shortcuts, raised limits or
statistical proofs.

The actual-height connection remains proved. Uniform transfer, the signed
same-height bound and the exact implication to RH remain separate open tasks.
