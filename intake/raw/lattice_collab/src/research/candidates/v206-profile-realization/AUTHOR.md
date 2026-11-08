# V206: a specified-sign primitive coprime obstruction

Author candidate; combined build and independent review are required before acceptance.

The endpoint `DesertOctavian.V206.actual_mpm_primitive_coprime_obstruction`
uses the original complete `ShellIndex` shells and physical `k/12` vectors.
Let `p` be an odd prime, `n = p^e >= 5`, and `m >= 1` with `Nat.Coprime n m`.
For `i : ShellIndex n` retain an original coefficient witness
`latticeVec c = i.1` with some coefficient not divisible by `p`.
For any `j : ShellIndex m`, the exact V205 transport with signs `(-,+,-)`
forces physical `i.1` into one of the four coordinate planes
`(0,7), (3,6), (1,5), (2,4)`.

The p-local coefficient premise is weaker than gcd-one primitivity. No
primitivity of the partner is imposed, and its norm need not be a prime power.
The sign hypothesis quantifies over every real input through V205's actual
octavian multiplication and three CM quadratic forms. It is not an empirical
profile label or an assumed classification.

## Proof mechanism

V205 confines both lifts to A=`{0,3,6,7}` or B=`{1,2,4,5}`.
A polarized CM entry has opposite signs of the positive physical norm on the
two cuts, excluding mixed A/B pairs. Within either cut, four exact product
identities follow directly from the full quadratic transport.

The diagonal coordinates are integral on the original lattice:

- A: `(2x0, 2x7, 2x6+4x3, 2x6-2x3)`, with
  `4 normSq x = z0²+6z1²+z2²+2z3²`.
- B: `(2x1+2x5, 2x1-2x5, 3x2+x4, x4-x2)`, with
  `4 normSq x = z0²+z1²+z2²+3z3²`.

Both integer recovery maps return **twice the original coefficient vector**.
For odd `p`, local primitivity therefore supplies a diagonal coordinate not
divisible by `p`. Coprimality and the scaled product identities imply that
`p^e` divides every cross-block product. A coordinate not divisible by `p`
forces divisibility by `p^e` of both coordinates in the opposite block.
Each square is at most `4 p^e`. A nonzero multiple would have square at least
`p^(2e) > 4 p^e`; hence that block vanishes. The diagonal equations then give
the asserted literal two-coordinate support.

## Scope and dependencies

`PrimePowerBlock` proves the integer arithmetic; `MPMCoordinates` proves the
actual real quadratic identities; `MPMLattice` proves original coefficient
integrality/recovery; `CoprimeObstruction` combines them on actual shells.
The eight-target checker rebuilds three V205 supplier modules, these four
modules and Audit. It verifies 251 baseline source/object/log identities and
17 immutable source pins. Defining-module auditing includes generated and
private declarations, even when their names begin with an older namespace.

The four planes and V114's paper geometry are historical. The new selected
claim is the universal **original-lattice p-local coprime obstruction for the
specified sign**, not a rediscovery of the planes or a full profile
classification. The positive-fiber and partner calculations remain paper or
exact external evidence; the restricted norm-5/7 search remains discovery.
No external calculation is a Lean premise.

Other signs, powers of two, norm 3, imprimitive couplings and any identity-profile
corollary are outside this endpoint. It does not supply the full carrier-weighted
signed estimate. V200's uniform transfer, the independent signed bound, and the
exact growing-height RH implication remain distinct map nodes.
