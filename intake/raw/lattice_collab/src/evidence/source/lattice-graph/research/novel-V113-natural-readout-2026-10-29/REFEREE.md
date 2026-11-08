# V113 validation and independent review

2026-10-29. Exact finite computations, Lean algebra certificates, and
analytic paper proofs are separate validation categories. None is used
as a substitute for the others. No original research corpus was edited.

## Exact certificates

- `source_kernel.py/json` rebuilds the rotation from the original Lean
  table and checks all sixteen principal-angle pairs, including the
  symbolic two-parameter binary family. It also checks initial kernel
  coefficients and the phase mean/variance constants.
- `readout/left_clock_stabilizer.py/json` solves all24 possible block
  permutations exactly, proves the disjoint supports by symbolic matrix
  checks, and validates the four integral plane lattices. Maximal-minor
  gcd1 for each embedding confirms primitiveness. The counts agree with
  the complete cached shells of norms1,2,3,5.
- `readout/uniform_constants.py/json` verifies the integral degree-eight
  field-norm polynomial, with835 monomials, the original coordinate
  denominator12, and the rational optimization exponents.
- `clock/constants.py/json` checks the commutator path denominator,
  antipodal factor4, and the rational positive norm-limit lower bound.
- `clock/two_block_check.py/json` reconstructs the complex-coordinate
  matrix directly from the original multiplication. Both pair blocks,
  their unitary normalization and square−I, and the Hopf angle agree.
  Independent beta-moment checks verify seven Legendre coefficients;
  four addition identities and the probability-normalized polynomial
  norms check the series normalization.
- `invariant/invariant_exact.py/json` uses arbitrary-precision Gaussian
  integer evaluations and a rational5×5 inverse to determine A2,A3 on
  the invariant harmonic quotient. All imaginary-part equations are
  checked. `invariant_block.py/json` obtains the same actions with other
  null points modulo65537, including fresh point checks.
- `invariant/block_structure.py/json` checks the exact zero commutator,
  coprime characteristic factors, ranks and both restricted A3 formulas
  using rational arithmetic. A separate SymPy review also checked the
  saved inverse, characteristic factorization and commutator.
- `invariant/second_prime_action.py/json` independently parses original
  `starZ`, without importing an earlier computation module. At a second
  prime1000033 and three new Gaussian null points, all30 scalar equations
  for the five basis columns and both complete shells agree with the
  stored rational matrices reduced modulo that prime.
- `invariant/next_blocks.py/json` records the bounded modular extension
  through degrees34,36,38,40. These zeros are modular evidence only.

All scripts completed successfully. The root reran the source kernel,
uniform arithmetic constants, rational block structure and commutator
constants; the corresponding `_root_check.log` files are saved. Independent
new-point and new-prime action checks supplement the exact interpolation.
There was no need to repeat V110/V111's complete14.5-million-path replay.

## Lean scope

`NaturalReadoutCertificates.lean` and the identical
`certificate_bundle.lean` contain12 theorems. Local Lean4.28 accepted them
cleanly. `lean_check.log` contains12 axiom reports, with dependencies only
on propext, Classical.choice and Quot.sound. There is no sorry, new axiom,
warning, or raised resource setting.

The certified statements cover zero-mass covariance cancellation,
positivity of the binary logarithmic expression, angle partition,
positive-amplitude complex phase extraction, skew-adjoint algebra,
the oscillatory optimization and shell exponent, rational lower-bound
constants, the prime shell majorant, companion coefficients, and the
second angle-kernel coefficient.

They do not formalize the integrals, monodromy, polynomial sublevel bound,
analytic limits, invariant theory, or the entire gate transfer. Those
are paper proofs with separate reviews.

Reproduce the check using the existing local image:

    docker run --rm --platform linux/arm64 \
      -v /Volumes/data/Projects/motu/lattice-graph/research/novel-V113-natural-readout-2026-10-29:/work:ro \
      --entrypoint sh motu-lean-audit:lean4.28.0-arm64 \
      -c 'cd /opt/lean-audit/snapshot/source && lake env lean /work/certificate_bundle.lean'

## Independent paper reviews

The clock branch reviewed the source kernel, invariant quotient and
uniform return in `clock/REVIEW-source-kernel.md`,
`clock/REVIEW-invariant-block.md`, and `clock/REVIEW-uniform-return.md`.
The invariant branch independently reviewed monodromy and the source/
return arguments in `invariant/REVIEW-monodromy.md` and
`invariant/REVIEW-source-return.md`. The readout branch provided a second
independent monodromy review in `readout/REVIEW-monodromy.md`.
The complete prime-power transfer has its own review in
`clock/REVIEW-gate-transfer.md`.

The root checked the main arguments independently. Points requiring
particular care were:

- The uniform oscillatory estimate uses an arithmetic lower coefficient
  bound before a fixed metric change, not a false rationality claim after
  taking square roots. Odd homogeneity supplies both stereographic
  hemispheres. The cutoff vanishes near every clock singularity, because
  the gradient of each nonnegative polynomial vanishes at its real zeros.
  The integration-by-parts cost is exactly O(ε^(−2)); the optimization
  yields421, and shell cardinality then yields1279.
- The source covariance subtracts the common radial variance ψ₁(4).
  Total source mass zero cancels it. Laguerre polynomials occupy pure
  Gaussian degree2n, so the first fifteen projection-moment identities
  follow from the established angular cutoff without assuming a positive
  source or locating its first nonzero component.
- Monodromy takes place on the complexified sphere. Each relevant
  isotropic linear factor defines a distinct smooth irreducible divisor.
  Access paths and meridians preserve any presumed relation; isolating
  its coefficients does not presuppose independence. The result is
  spatial L2 nonvanishing, not pointwise nonvanishing at every y.
- The invariant calculation uses the standard E8 invariant generator
  degrees2,8,12,14,18,20,24,30 as an explicitly declared input. Below
  degree120 an alternating invariant must vanish. The five independent
  null-cone evaluations then determine the entire invariant quotient.
  The all-shell conclusion also uses the reviewed V110 harmonic-theta
  coefficient formula; it is not inferred solely from two modular zeros.
- In the binary family the pair directions are independent, and their
  radii cancel from the norm ratio. The common pair matrix squares to−I,
  making the pair correlation real. The resulting square is nonnegative,
  but this does not exclude its scalar zeros.
- The full-norm two-step return retains the radial phase n^(−it).
  The complete-shell normalization is1/r_n, so its angular part really
  is ||B_n g_t||². Passing to fixed L_n normalization produces a uniform
  summable error for the actual Mangoldt weights, including prime powers.

## Limits retained in the conclusions

The source is signed; its positive norm expansion does not make it a
positive measure. The first nonzero source degree is still only known
to be at least32. The invariant degree32 block commutes exactly, but
higher modular zeros do not establish a universal commutativity law.
No group orbit enumeration, clock Gram conditioning theorem, or scalar
zero exclusion for the binary overlap has been inferred.

The return amplitude is uniformly positive in the asymptotic desert.
Constants and height thresholds are unevaluated. The fixed-normalization
transfer is a proved comparison with vanishing error, not a cancellation
estimate. Its remaining signed expectation contains the ordinary prime
phases. No claimed inequality for G_X, zero-free strip, or proof of RH
is supplied by this run.
