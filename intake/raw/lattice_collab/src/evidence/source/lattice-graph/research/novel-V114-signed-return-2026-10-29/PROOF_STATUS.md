# What is proved in Lean, and what is not

2026-10-29. The owner explicitly asked whether discoveries are being
proved in Lean and whether statistical arguments are being used as proof.
No statistical test, sampled trend, floating-point zero decision, or
probabilistic hash equality establishes a theorem in this run.

Not all of the analytic research is formalized in Lean. The categories
below are deliberately separate. A Lean theorem conditional on an estimate
does not establish that estimate. A verified checksum subtraction does
not verify the computation that produced the checksum.

| Result | Current proof status | Remaining formalization |
|---|---|---|
| Finite weighted transfer, using the exact Mangoldt weights and prime powers | Lean, with the amplitude error as an explicit hypothesis | Prove that hypothesis for the actual octavian clock in Lean |
| A power of log divided by a positive power of height tends to zero | Lean, using Mathlib's analytic theorem | None for this general statement |
| Eventual upper bounds transfer in both directions under a uniform vanishing error | Lean, with the comparison error as an explicit hypothesis | Connect the full natural-return construction and its analytic estimate |
| Prime2/3 conjugation identities and rational norm-preservation counterexample | Unconditional Lean polynomial identities | Identify the coordinate norm with an abstract field norm if that abstraction is used |
| A universal nonidentity collision between norm1 and norm2 lifts | Unconditional Lean polynomial identities; both norms checked | Abstract norm identification and lattice membership are separate |
| Jacobi polynomial equation, sixteen lower moment-data identities, logarithmic coefficient-data and squared-norm-data | Lean over rational polynomials and rational sums | Identify these data with the spherical integrals/projection in Lean |
| First nonzero actual source degree is32 | Paper reduction plus two complete exact modular enumerations | Formalize shell enumeration provenance, the low-degree theorem and the analytic projection |
| Four orthogonal rational lines per nonidentity collision class; universal bound on L_n | Reviewed algebraic paper proof with exact64×8 kernel certificates | Formalize the Galois descent and kernel certificates |
| Exact collision classes for shells1,2,3,5 | Complete exact integer coefficient comparisons | Formalize the enumeration and its link to complete shells |
| Nontracial limiting state, every-height ordering defect, return covariance and growing-word estimates | Independently reviewed analytic paper proofs | Formalize the oscillatory integrals, coset representation and uniform estimates |
| Signed desert gate inequality | Open | A new signed upper estimate is still required |

The four Lean modules contain42 theorem declarations in total:
9 in `DeterministicTransfer.lean`, 16 in `returns/NontracialWitness.lean`,
8 in `collisions/CollisionWitness.lean`, and9 in `source/SourceJacobi.lean`.
The count includes helper lemmas and checksum arithmetic; it is not a
count of42 independent discoveries or42 fully formalized analytic results.

The final combined `certificate_bundle.lean` and `lean_check.log` are the
reproducible kernel audit. The accepted dependencies are the usual
propext, Classical.choice and Quot.sound. No sorry, native_decide,
custom axiom, or raised resource setting is part of the successful proof.
Intermediate compiler errors are retained under `attempts/` and do not
belong to the final audit.

The analytic amplitude estimate from V113 remains the central unformalized
input to the formal transfer theorem. The first source-degree theorem has
a different gap: its exact shell computation is reproducible and independently
replayed, but its provenance is not checked by the Lean kernel. These are
explicit proof obligations, not statistical assumptions.
