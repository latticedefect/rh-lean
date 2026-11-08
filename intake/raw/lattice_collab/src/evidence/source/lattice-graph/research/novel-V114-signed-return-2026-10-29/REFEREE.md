# V114 independent review and validation

2026-10-29. Read [PROOF_STATUS.md](PROOF_STATUS.md) before interpreting
the scope of any certificate. No statistical test is used as proof.

## Exact computation and replay

The source degree32 witness was evaluated by two independent integer
algorithms, over two distinct moduli, on both complete shell-pair lists.
The first performs biquadratic trace squaring. The second parses the
original table independently and evaluates the four split embeddings,
with a different aggregation order. Both produce nonzero residues.
The root reran the second implementation successfully and independently
checked the rational scaling and norm certificate. Cached-shell
completeness uses the previously established E8 count, and is not
inferred from a search plateau. The full enumeration is outside Lean.

The collision script compares all108 integer matrix entries per class
key. It checks cached-shell membership, size, norm and lattice action.
It does not accept probabilistic hash equality. The structural four-line
theorem uses a separate64×8 exact kernel certificate for each of four
imaginary quadratic generators. Zero free columns and explicit nonzero
six-by-six minors prove the kernel dimensions. These kernel certificates
are not yet formalized in Lean.

The root replayed the small nontracial rational witness and reviewed
the original-table definitions in both universal Lean witness files.
The original source and previous run's manifest are checked unchanged
in `VALIDATION.json`.

## Lean audit

The combined certificate contains four modules and42 theorem declarations,
including helper lemmas and arithmetic of supplied checksum values:

- `DeterministicTransfer.lean`: nine theorems. The actual Mangoldt weights,
  prime powers, taper and height are retained. The amplitude bound is an
  explicit hypothesis. The logarithmic envelope and eventual-bound
  equivalence are actual general analytic Lean theorems.
- `returns/NontracialWitness.lean`: sixteen unconditional rational
  polynomial theorems from the original table, including preservation,
  conjugation, inverse, prime2-square and counterexample identities.
- `collisions/CollisionWitness.lean`: eight unconditional rational
  polynomial theorems, including the universal cross-shell field-norm
  polynomial equality and a nonidentity evaluation.
- `source/SourceJacobi.lean`: nine polynomial/rational-data statements.
  The checksum arithmetic does not certify the source of its checksums.

Individual modules and the combined `certificate_bundle.lean` are checked
with the existing local Lean4.28 image. The final log contains42 clean
axiom reports, with dependencies only on propext, Classical.choice and
Quot.sound. No sorry, native_decide, new axiom, or increased resource
setting is used. Intermediate compilation diagnostics are retained under
`attempts/`; the final successful audit is `lean_check.log`.

Reproduction command:

    docker run --rm --platform linux/arm64 \
      -v /Volumes/data/Projects/motu/lattice-graph/research/novel-V114-signed-return-2026-10-29:/work:ro \
      --entrypoint sh motu-lean-audit:lean4.28.0-arm64 \
      -c 'cd /opt/lean-audit/snapshot/source && lake env lean /work/certificate_bundle.lean'

## Independent paper reviews

- `returns/REVIEW-source-degree.md`: Rodrigues boundary terms, logarithmic
  coefficient, harmonic tensor, both normalizations, CRT size and the
  exact relation between the first Gaussian term and angular mass.
- `source/REVIEW-word-state.md` and `collisions/REVIEW-word-state.md`:
  left/right cosets, inverse closure, positive covariance without a trace,
  the original-table ordering witness, word denominators and error powers.
- `source/REVIEW-collision-structure.md`: field-norm similitude descent,
  the forbidden conjugation label, exact linear kernels, four orthogonal
  lines and the uniform bound on L_n.
- `collisions/REVIEW-deterministic-transfer.md`: the exact formal theorem
  statements, their use of prime powers and their analytic hypotheses.

The root checked the same key points. In particular, the source's
H-invariance is only asserted for H_fin inside the finite unit-generated
group. It is not asserted for H_all in the infinite shell-generated group.
The collision norm-similitude argument uses composition of linear maps,
not invalid octonion reassociation. The arithmetic bounds are independent
of the unevaluated constants in the analytic oscillatory estimate.

## Conclusions that are not drawn

The exact computations do not prove an all-prime norm-squareclass law.
The nonidentity collisions among the cached shells do not justify a
rank-one mixed Gram formula for every prime. The first nonzero source
tensor is small in the certified lower bound; nonvanishing does not
constitute a gate-sized effect. The positive coset covariance and its
uniform convergence do not supply a signed upper bound.

The analytic state limit, its all-height defect, spherical projection,
and uniform return estimates remain reviewed paper proofs. A full Lean
proof of the complete source theorem or desert gate is not claimed.
