# Current research example

`examples/current_work.prime` is a finite, exact program on the project's
actual eight-coordinate carrier. It illustrates the current research objects
and links their existing evidence; it does not compute the full historical
corpus, the complete signed source T, or an RH estimate.

Run it from the project root with
`python3 prime-language/prime.py run prime-language/examples/current_work.prime`.
The `check` command is the separate Lean compilation/build route. A successful
exact run is finite CPU evidence; source references are not newly proved facts,
and compiled checks do not establish universal compiler correctness.

## Representation and expected results

The ordered radical basis is
`[1,sqrt2,sqrt3,sqrt6,i,i*sqrt2,i*sqrt3,i*sqrt6]`.
`lattice(c)` takes integer **lattice coefficients**, forming
`sum_j c_j * Generations.octB j / 12`. It does not take stored radical
coordinates. The two lift coefficient vectors follow the already proved
`DesertOctavian.fourSquareCoefficients` formula:

| Value | Lattice coefficients | Physical radical vector | Squared norm |
| --- | --- | --- | --- |
| x2 | `(2,0,0,0,1,0,-1,0)` | `1+i` | 2 |
| z3 | `(0,4,0,-6,1,26,16,15)` | `sqrt2+i` | 3 |
| yunit | `(1,0,0,0,0,0,0,0)` | `(1+i*sqrt3)/2` | 1 |

The `norm` readout is `normSq`, not its square root. `field` is the commutative
radical field product and `star` is the literal octavian product. For example,
`field(sqrt2,sqrt2)=2` while `star(sqrt2,sqrt2)=-2`. The displayed associator
is `-2*i*sqrt6`, so changing parentheses is observable.

The fusion check represents exactly
`(1-zeta24)^2*(1+sqrt2)*((sqrt2+sqrt6)/2)*(sqrt2+sqrt3)=-zeta24`
using **field multiplication**. The real-unit product has coordinates
`(4,5/2,2,3/2,0,0,0,0)`, squared norm 54 and field-norm polynomial 1.
These exact modulus/energy readouts precede logarithms. No place phase, log,
external height, imaginary depth, character weight or Euler/Gamma phase is
silently identified with another. The example makes no abstract-field or
scalar-part-to-embedding bridge beyond the referenced coordinate laws.

The two V123 profiles retain the ordered expressions
`z3 star (x2 star yunit)` and `x2 star (z3 star yunit)`. Both endpoints have
squared norm 6, but their field-norm polynomials are 1 and 1089. Dividing by
`2^4*3^4` and multiplying by 9 gives `1/144` and `121/16`.
The positive norms and unit witness required by `profile9` are explicit.
The number 144 here is an observable denominator, not a state, bit,
dimension or root-degree bound.

The two signed paths use illustrative unit weights. They preserve actual
factors and literal order, but they do not assert a complete source count or
implement the original Mangoldt/taper weights. The V124 history reference
explains why retaining provenance matters; this pair is not V124's four-path
insertion witness. Pair cancellation alone cannot prove T.

## Exact root bookkeeping

The context is `height=1001/2`, `cutoff=100000000000000000`, and
`n=4333224817852416=2^25*3^17`. Each row keeps quotient and residue exponent
digits, reconstructs `n=q*m^d`, and applies the integer cut `m^d <= floor(N/q)`.

| Degree d | m | q | floor(N/q) | Kernel height t/d |
| --- | --- | --- | --- | --- |
| 2 | 26873856 | 6 | 16666666666666666 | 1001/4 |
| 4 | 5184 | 6 | 16666666666666666 | 1001/8 |
| 8 | 72 | 6 | 16666666666666666 | 1001/16 |
| 16 | 6 | 1536 | 65104166666666 | 1001/32 |
| 24 | 2 | 258280326 | 387176218 | 1001/48 |

Levels 16 and 24 branch separately from 8; they are not consecutive divisibility
levels. Root degree does not restrict the carrier dimension or number of
states. The saved context retains original t separately from its kernel readout.

## Evidence boundary

The catalog pins each immutable source by SHA-256 and uses qualified declaration names
when the source is Lean. Validation links identify existing release evidence;
the legacy fusion entry uses the saved audit locating its original build.
Each open obligation has an empty declaration list, because it is not a theorem.
The catalog has 14 entries: nine scoped existing results and five open targets.
The three RH targets pin the frozen `RH_PROOF_MAP_AT_AUDIT.md`, whose relevant
obligations agree with the current frontier, rather than the mutable live map.

V127's outer norm-three parity is conditional on the stated actual all-input
profile-integrality premise (or the proved compatible-return supplier).
It does not supply scalar integrality P. Both-order P, complete signed sum T,
uniform actual transfer, the independent original-weight signed estimate and
the exact moving-height RH implication remain open. Successful finite program
checks change none of those statuses.

Author preparation checked the displayed arithmetic with exact Python
`fractions.Fraction`, using the literal `ClockAlgebra` multiplication rows.
The complete example then passed all 21 checks in the actual Prime interpreter;
its outputs included `1/144`, `121/16`, the fused coordinates, and all five
root reconstructions. All 14 catalog source hashes, qualified declaration
names, validation paths and program-name uniqueness were checked. Generated
Lean verification remains the root's integration check; its result belongs
to the final software validation.
