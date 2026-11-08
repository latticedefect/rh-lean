# V210 rational scalars and original coprime exclusion

Fresh combined author build passes all 21 targets and 12 owned constants
(10 public, 0 private, 2 generated), with 251 verified baseline
modules and 38 immutable pins. Source/object/log identities match the current
sources. Independent nonauthor review is pending. Final author build:
.build/v210-author-iter01/BUILD_RESULT.json.

ScalarBridge.rational_scalar uses an explicitly nonzero rational first vector
and a nonzero coordinate to identify the real proportionality scalar with a
rational quotient. The second vector may be zero. The physical_lattice_proportional_coefficients theorem uses triangular substitution in the literal
original octB lattice basis to recover coefficientwise real scaling from
physical k/12 scaling. It needs no nonzero-vector or prime restriction.

CoprimeScalar.coprime_square_obstruction excludes the integer identity
n*d^2=m*c^2 when p is prime, p divides n, Nat.Coprime n m and p does not divide c.
actual_not_proportional obtains the partner's original lattice coefficients
from actual ShellIndex membership, uses the physical norm and coefficient
bridges, and specializes that square identity at an original p-unit coordinate.
It excludes every real scalar without p!=2,3, prime-power, positive-norm or
partner-primitivity premises beyond the stated actual shell/coefficient data.

PositiveShell.rational_positive_fiber_iff specializes V209's real fiber law to
rational coordinate vectors of positive norm. actual_positive_coprime_iff_samePlane combines the actual scalar exclusion with the exact V209 two-way
fiber law: for positive shell norms and the stated prime-divisor, coprime and
original p-unit hypotheses, true,true linkedTransport holds iff both lifts
share one of (0,7),(1,5),(2,4),(3,6). The plane-label bridge is explicit.

The all-four-sign theorem retains V208's p!=2,3,n=p^e>=5,m>=1,coprime norm and
original first p-unit coefficient hypotheses. It concludes V206.knownPlane
for the first physical lift. The whole-ClockSphere profile endpoint obtains
a uniform sign pair from V205 and applies that theorem with the same scope.
These are necessary first-lift support results. They do not prove a full-
profile iff, support sufficiency, both-partner confinement, or general
prime-norm/partner classification.

The required fresh combined build covers the three new mathematical modules
plus Audit and all seventeen V205-V209 mathematical dependencies in check.py.
Check all 38 immutable pins and 251 baseline module identities. Derive final
public/private/generated/total counts from the exact compiled defining-module
inventory; no provisional count is a release gate. All owned constants and
endpoint suppliers require default limits and only propext, Classical.choice,
Quot.sound, with independent nonauthor semantic review before acceptance.
No external certificate, admission, custom axiom or native shortcut is used.

The original carrier-weighted mixedGate bound, signed H/G moving-height upper
bound and exact RH implication remain open. Actual height and V200 transfer,
and the existing V205-V209 results at their precise scopes, remain intact.
