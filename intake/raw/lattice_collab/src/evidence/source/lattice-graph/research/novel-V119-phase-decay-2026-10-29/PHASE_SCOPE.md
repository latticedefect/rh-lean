# V119 actual differential and smooth localization

The three modules `PolynomialDifferential.lean`, `PhaseDifferential.lean` and
`PhaseCutoff.lean` compile at unchanged default limits against the immutable
V115–V118 objects. The final sequential local build is recorded in
`phase_chain_check.log`. Its twenty terminal axiom reports contain only
`propext`, `Classical.choice` and `Quot.sound`; root owns the fresh full audit.

## Actual phase and differential

`euclideanPolynomial_hasFDerivAt` proves the analytic Fréchet derivative of
polynomial evaluation in `ClockEuclidean`, with components equal to the
polynomial partial derivatives. It is proved by polynomial induction and
analytic sum/product rules, rather than assuming the formal derivative is
an analytic derivative. The evaluations are globally smooth.

The actual profile `euclideanClockProfile n k` is the V117 orthonormal
polynomial, and `euclideanClockProfile_sphere` identifies it with the original
shell rotation on the existing sphere. Thus the following phase is exactly
oriented by the original `pairOverlap`:

    psi_kl = (log q_k - log q_l)/8.

`actual_pair_integrand_eq_phase` proves the pointwise identity
`conjugate(clock_k)*clock_l = exp(i*t*psi_kl)`, including the original physical
rotation and height t. `pairOverlap_eq_phase_integral` proves the corresponding
integral identity. Total `Real.log` is used at zero exactly as in the original
clock; the algebraic identity does not require positivity.

The analytic differential does require q_k,q_l nonzero. Under those explicit
hypotheses, `clockPairPhase_hasFDerivAt_crossGradient` gives

    D psi_kl(v)[w] = <F_kl(v),w> / (8*q_k(v)*q_l(v)),

where F is the already verified actual orthonormal cross-gradient. In
particular the sign is positive, matching conjugation of k followed by l.
`clockPairPhase_contDiffAt` proves smoothness on that domain.

## Actual zero sets

Actual complete-shell profiles are globally nonnegative. Fermat's theorem
therefore proves their full Fréchet derivative is zero wherever a profile is
zero. This yields `clockCrossGradient_zero_of_profile_zero`: either profile
zero forces the actual cross-gradient vector to be zero. Conversely,
`clockProfiles_pos_of_crossGradient_ne_zero` proves both profiles strictly
positive wherever F is nonzero. These claims use the actual shell premises;
no factorization or zero-set derivative hypothesis is assumed.

## Constructed smooth localization

A fixed real smooth bump has inner radius1 and outer radius4. Set
`chi(u)=1-bump(u)` and `a(u)=chi(u)/u`, with Lean's total division at zero.
The code proves a is globally smooth: the numerator vanishes identically in
a neighborhood of zero. It also proves the exact identity `u*a(u)=chi(u)`.

For epsilon>0, the actual cutoff is

    chi_epsilon(v) = chi(||F(v)||^2/epsilon^2).

It is globally smooth, takes values in [0,1], vanishes when `||F||≤epsilon`,
and equals1 when `||F||≥2*epsilon`. It vanishes identically near every zero of
F. The localized escape field

    V_epsilon = 8*q_k*q_l/epsilon^2
                * a(||F||^2/epsilon^2) * F

is globally smooth and radially orthogonal. On the nonzero-profile domain,
`clockPairPhaseDifferential_escape` proves the exact identity
`D psi(V_epsilon)=chi_epsilon`.

Finally `localizedPairOscillation_contDiff` proves that the literal expression
`chi_epsilon*exp(i*t*psi)` is globally smooth for actual shell pairs. At a
profile zero, this follows from actual local cutoff vanishing, not from a
false assertion that the logarithm itself is smooth at zero.

## Boundary

These modules establish actual analytic differential identities and constructed
smooth zero extensions. They do not yet supply a uniform derivative/divergence
bound in n and epsilon, an estimated integration-by-parts remainder, or
pairOverlap decay. The independently proved rotation IBP identity is recorded
in `REVIEW-sphere-ibp.md`; quantitative assembly remains separate. Weighted
uniform transfer, a signed same-height upper estimate and the exact RH
implication remain distinct obligations.
