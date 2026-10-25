# Independent reassessment: where the pressure source must land

12 September 2026. Tom Blackburn's thesis construction; independent mathematical
analysis prepared with AI assistance. This is a paper derivation, not a new
Lean verification or a claim of RH. Sol's active Lean files were left unchanged.

The current tooth-resolved construction escapes the earlier common-vector
scalar-flatness obstruction. The pressure pseudoinverse and Bessel estimates
also give a valid uniform upper bound without a level-uniform positive spectral
floor. The remaining issue is the distribution of the independently constructed
source across the teeth and their spectra. The exact calculation below makes
that issue testable.

Follow-up: `GLOBAL_THETA_WEIL_COMPATIBILITY_2026-09-12.md` applies this defect
identity to compact cutoffs of a theta/Casimir null mode. It gives a paper proof
that the unit-scale trial weights, both target limits, and literal prime-3
energy matching cannot all hold on every window. The broader total-energy
matching interface does not require that additional toothwise match.

## 1. Start with the current pressure construction

Fix a finite cutoff and use an orthonormal eigenbasis in the actual Eichler
metric. A retained coordinate has tooth base prime q >= 2, positive weighted
tooth eigenvalue lambda, and a floor 0 <= kappa <= lambda. Here lambda and
kappa include the von Mangoldt/square-root coefficient already present in K.
Write y(f) for its independent, linear source coefficient. Indices with zero
eigenvalue are omitted, exactly as in the pressure solve.

The existing construction is

\[
 v_{q,e,j}(f)=\frac{y_{q,e,j}(f)}{\sqrt{\lambda_{q,e,j}}},\qquad
 \tau_{q,e}=\frac{16\kappa_{q,e}}q.
\]

Consequently, with all sums over retained coordinates,

\[
 E(f)=\sum |y(f)|^2,\qquad
 N(f)=\sum\frac{16\kappa}{q\lambda}|y(f)|^2.
 \tag{1}
\]

This follows by substitution, with no asymptotic or arithmetic assumption.
It applies to real coordinates or squared complex moduli. An omitted source
component contributes neither form; recovering its analytic energy remains a
separate condition.

These are the energy and norm in the unit-scale pressure specialization.
The general `GoldenToothResolvedWindowLiftEstimates` additionally allows an
independent energy scale alpha. Its consequences are treated in section 5;
they must not be silently identified with the unit-scale formulas.

## 2. Exact defect identity and a concentration theorem

Define Delta = E - N/8. Equation (1) gives

\[
 \boxed{\Delta(f)=\sum
 \left[\left(1-\frac2q\right)
       +\frac2q\left(1-\frac\kappa\lambda\right)\right]
 |y(f)|^2.}
 \tag{2}
\]

Both terms in brackets are nonnegative. Thus the finite one-eighth inequality
is immediate, but (2) also identifies exactly how equality can occur.

**Equality statement.** Delta(f) = 0 if and only if every nonzero retained
source coordinate has q = 2 and lambda = kappa. Indeed, a finite sum of
nonnegative terms vanishes exactly when each nonzero source has zero bracket;
its first summand forces q = 2 and its second then forces lambda = kappa.
If a tooth has kappa = 0 it cannot carry a nonzero equality coordinate.

**Quantitative statement.** Let E_odd be the source energy on odd base primes.
For eta > 0, let E_high,2 be the source energy on q = 2 coordinates satisfying
lambda >= (1+eta) kappa. Then

\[
 E_{\rm odd}\le3\Delta,\qquad
 E_{{\rm high},2}\le\frac{1+\eta}{\eta}\Delta.
 \tag{3}
\]

Proof: for odd primes q >= 3, the bracket in (2) is at least 1/3. For the
specified q = 2 coordinates, kappa/lambda <= 1/(1+eta), so the bracket is at
least eta/(1+eta). Sum the corresponding nonnegative terms. Since these sets
are disjoint, their union has energy at most

\[
 \max\left\{3,\frac{1+\eta}{\eta}\right\}\Delta.
 \tag{4}
\]

In particular, when E > 0 and Delta/E is small, almost all retained source
energy must lie on powers 2^e and within a small relative distance of the
corresponding positive floor. This does not confine the exponent e, the number
of golden copies, or the level P.

If the same maps satisfy E_P(f) -> D_Phi(f) and N_P(f) -> Var_nu(f), (3)--(4)
pass to limsup bounds with Delta replaced by
D_Phi(f) - Var_nu(f)/8. This is a conditional consequence of the two limits,
not their proof. No window attaining the boundary is assumed to exist.

## 3. Variance cannot escape to large base primes or far above the floors

The same formula gives a second useful necessary condition. For Q > 0, the
norm contribution from q > Q satisfies

\[
 N_{q>Q}\le\frac{16}{Q}E.
 \tag{5}
\]

For R > 0, the norm contribution from lambda > R kappa satisfies

\[
 N_{\lambda>R\kappa}\le\frac8R E.
 \tag{6}
\]

For (5), bound kappa/lambda by 1; for (6), bound it by 1/R and use q >= 2.
The bounds include kappa = 0, whose weighted norm is zero. Subtracting the
union of the two regions gives

\[
 N_{q\le Q,\,\lambda\le R\kappa}
 \ge N-\left(\frac{16}{Q}+\frac8R\right)E.
 \tag{7}
\]

Thus, for a fixed window with finite limiting energy and positive limiting
variance, a positive amount of variance must persist at bounded base primes
and bounded lambda/kappa. This is necessary spectral control, not sufficient
compactness: exponents and multiplicities can still grow without bound.

This also separates the role of pressure from normalization. With 0 < epsilon <= 1 and two
eigenvalues (epsilon, 1), kappa = epsilon, q = 2 and source (0,1), one has
E = 1 but N = 8 epsilon -> 0. The source map t -> (0,t) satisfies the Bessel
bound with constant 1 uniformly in epsilon, yet variance disappears. In
contrast, source (1,0) has E = 1 and N = 8 for every 0 < epsilon <= 1. Shrinking
floors alone neither establish nor prevent the required norm limit; source
placement decides it.

## 4. The two limits are two operator moments of the same source

On any fixed finite-dimensional test span, let J_P map a window to its retained
source coordinates, and let R_P be diagonal with entries 16 kappa/(q lambda).
Then

\[
 E_P=J_P^*J_P,\qquad N_P=J_P^*R_PJ_P,\qquad 0\le R_P\le8I.
 \tag{8}
\]

The required matching is simultaneously

\[
 J_P^*J_P\longrightarrow D,\qquad
 J_P^*R_PJ_P\longrightarrow V.
 \tag{9}
\]

Here convergence means the polarized quadratic forms on that span; extension
to all windows can use the existing dense-core machinery. A Bessel theorem
bounds the first operator. It does not identify either limit or the second
operator. An energy-only source match therefore remains materially weaker
than (9).

This suggests a focused experiment once actual arithmetic coefficients are
available: on the existing combined eleven-dimensional span, construct J_P
from that formula, without fitting target Ritz values. Record the full two
Gram discrepancies in (9), including cross terms, and the decomposition (2)
on low generalized-Rayleigh directions. This tests the arithmetic source
directly. The existing finite compression fits demonstrate feasibility but
do not supply that independently prescribed source.

## 5. Independent energy scales change the concentration statement

For the general consumer's scale alpha, keeping the existing tau unchanged,

\[
 \Delta_\alpha=\alpha E-N/8
 =\sum\left(\alpha-\frac{2\kappa}{q\lambda}\right)|y|^2.
 \tag{10}
\]

If alpha >= 1, this equals (alpha-1)E + Delta, so the preceding nonnegative
decomposition remains available. For alpha < 1, the all-vector shifted
inequality requires an additional support/spectral condition; the trial
weight theorem alone does not provide it. In particular, the q = 2 floor
mode requires alpha >= 1. Therefore (3) must not be asserted for an arbitrary
scaled lift merely because it inhabits the general interface. Absorbing alpha
into K and recomputing kappa also rescales tau; that changes the norm being
matched and must be checked against V.

## 6. Fixed level versus moving level

The logical implication from finite gaps and two limits does not itself
require cofinally many arithmetic levels. The current named consumer does
require them. A fixed-P, growing-cutoff-N direct sum would be a different
supplier and could have growing dimension, but needs its own complete
arithmetic indexing and both limits.

There is a concrete endpoint issue. The present `wavePhotonEigenvalue`
definition is sigma_1(n) except at n = P; its Ward theorem applies to n = P or
gcd(n,P) = 1, hence to every 1 <= n <= P. It is not the ramified-power Ward law
for all n beyond P.

If a proposed fixed-level extension supplies the standard ramified relation
T_(P^e) = W_P^e, with W_P^2 = I and degree 1, then

\[
 L_{P^{2r}}=I-W_P^{2r}=0\quad(r\ge1).
 \tag{11}
\]

Proof: W_P^{2r} = (W_P^2)^r = I. Such a tooth cannot realize a nonzero analytic
jump energy at log(P^{2r}) by any linear map. This is a conditional obstruction
to a literal toothwise match using those operators, not a rejection of every
fixed-level construction. A separate sector or a different matching identity
would need to account for those terms. Taking N -> infinity alone does not
remove them. No ramified-power extension has been claimed from the current
two-field involution structure.

## Source anchors and next use

- `lean_rh_final/RHClose/PressurePseudoinverse.lean`: `pressureSolve`,
  `pressureEnergySq_eq_retainedSourceSq`, and `pressureForm_le_nine_sourceNormSq`.
- `lean_rh_final/RHClose/ToothResolvedCarrier.lean`:
  `GoldenToothResolvedWindowLiftEstimates` and its `ofEnergyBlocks` constructor.
- `lean_rh_final/RHClose/InvoluteQToP.lean`: `wavePhotonEigenvalue`,
  `wave_photon_eigen`, and `wave_photon_eigen_through_level`.
- `RH_PROOF_PATH_2026-09-11.md`, read in full, especially the September 12
  tooth, pressure, and newest FLT source checkpoints.
- `GOLDEN_TOOTH_RESOLVED_CARRIER_2026-09-12.md` and
  `GOLDEN_PRIME_WEIGHT_RULE_2026-09-12.md`: combined-span feasibility and the
  explicit trial status of tau.

FLT's constructed arithmetic correspondence and Petersson convolution identity
remain useful inputs for an explicit J_P. The Ricci/thermodynamic dictionary
identifies the finite norm and dissipation on the same perturbation. Equations
(2) and (9) specify what such a construction must additionally deliver. The
next substantive advance is an arithmetic source formula with these two
moments, rather than another abstract upper-bound adapter.
