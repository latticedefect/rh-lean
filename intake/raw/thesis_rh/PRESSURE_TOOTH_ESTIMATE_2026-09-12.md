# Pressure elimination and a weighted tooth estimate

12 September 2026. Finite mathematical derivation; not a Lean compilation or
a derivation of gravity from the arithmetic carrier.

## Existing pressure equations

The continuum system in `12_cosmology_gravity/chapter.md`, section 12.2.1a,
and receipt `04_substrate/sage/191_euler_phase_gravity_field_equations.sage`
has chemical force F=sum_a zeta_a grad Phi_a and pressure equation

\[
\Delta\Pi=\operatorname{div}F-
\operatorname{tr}[(\nabla v)^2].
\]

The pressure removes the gradient part of the unconstrained acceleration to
preserve div v=0. On the periodic/decaying domain used by the energy identity,
its work on a divergence-free velocity vanishes by integration by parts.
It is a constraint mechanism, not an additional positive energy term.

There is a different scalar pressure in receipt 184:
p_psi=2g lambda^2, F_int=p_psi(1+t^3)/6, and
dt/dtau=-Mg lambda^2 t^2. This produces the checked golden-mode compression
ratio phi^4, given the constitutive coupling. It does not specify a linear
window-to-coefficient map.

The useful mathematical question suggested by the first equation is whether
a finite pressure solve can build coefficients from arithmetic edge data.
The following is an exact algebraic construction; identifying its source
with a physical pressure source or an actual theta lift is a separate task.

## Finite weighted pressure solve

Work in finite real Hilbert spaces V (vertices) and E (edges), using the
appropriate Eichler and edge metrics. Let D:V->E and K=D*D. For a tooth,
K is the von-Mangoldt-weighted Hecke energy operator. Sol's degeneracy
factorization supplies a candidate D after the width-coordinate isometry
and the square root of the von Mangoldt factor have been included.

Let K-dagger be zero on ker K and multiplication by 1/lambda on every
positive eigenvector. For any edge source y define

\[
v=K^\dagger D^*y,\qquad P=DK^\dagger D^*.
\]

Then

\[
Kv=D^*y,\qquad v\perp\ker K,\qquad Dv=Py.
\]

Indeed ker K=ker D, so D*y is orthogonal to ker K. Thus the inverse on
that complement solves the displayed equation uniquely. Also

\[
P^*=P,\qquad P^2=DK^\dagger K K^\dagger D^*=P.
\]

P is the orthogonal projection onto ran D. Consequently y-Dv is in ker D*.
This is the finite counterpart of the gradient/divergence-free split. The
retained vertex coefficient is the pressure potential; the pressure gradient
Py and the divergence-free residual (I-P)y are different objects.

For complete spectral detail, choose orthonormal eigenvectors e_i with
K e_i=lambda_i e_i, lambda_i>0, and set u_i=D e_i/sqrt(lambda_i).
The u_i form an orthonormal basis of ran D. With b_i=<y,u_i>,

\[
v=\sum_i\frac{b_i}{\sqrt{\lambda_i}}e_i,
\quad Py=\sum_i b_i u_i,
\quad \langle v,Kv\rangle=\sum_i b_i^2\leq\|y\|^2.
\]

This also shows that if the photon is a zero mode, v has zero photon moment.
All additional zero modes are removed as well. If K=0, take v=0 and P=0.

## The existing tooth weight cancels the inverse-gap factor

Choose 0<kappa<=min{lambda_i:lambda_i>0}. This is a level-dependent finite
spectral floor, not an asserted common positive floor across levels. Then

\[
\kappa\|v\|^2
=\sum_i\frac{\kappa}{\lambda_i}b_i^2
\leq\sum_i b_i^2=\langle v,Kv\rangle.
\]

Using the EXISTING trial tau=16 kappa/q with q>=2 gives

\[
N=\tau\|v\|^2\leq\frac{16}{q}\|y\|^2\leq8\|y\|^2,
\qquad E=\langle v,Kv\rangle\leq\|y\|^2,
\]

\[
\boxed{N+E\leq9\|y\|^2,\qquad N/8\leq E.}
\]

For a zero tooth, set kappa=tau=0. Summing over teeth therefore gives a
constant independent of the smallest positive eigenvalues:

\[
N_P(f)+E_P(f)\leq9\sum_n\|y_{P,n}(f)\|^2.
\]

Thus if actual LINEAR arithmetic edge-source maps satisfy a Bessel estimate
sum_n ||y_(P,n)(f)||^2 <= C ||f||_*^2 uniformly in P, the pressure construction
supplies the uniform bound in `GOLDEN_LIFT_LEAN_BRICKS_2026-09-12.md`, with
constant 9C, for the scale-one carrier. It also supplies linearity and
positive-support membership automatically. A further level-dependent energy
scale would have to be included explicitly in this estimate.

This identifies the shape a supplier must have. The actual finite solve and a
generic Hilbert-space supplier are now Lean-formalized below. They do not yet
prove the arithmetic matrix-coefficient identity or instantiate every required
degeneracy map.

## Lean verification of the inverse-gap consequence

`lean_rh_final/RHClose/PressureToothEstimate.lean` now formalizes the part of
this calculation exposed by the tooth interface and connects it to the
existing odd degeneracy source. Its seven checked theorems include:

- `primeTooth_norm_add_energy_le_nine_mul_source`: from the supported golden
  one-eighth inequality and one local source-energy bound, proves
  `normTerm + energyTerm <= 9 * sourceSq`;
- `toothResolved_norm_add_energy_le_nine_mul_sourceSum`: sums that estimate
  over every tooth `1 <= n <= P`;
- `toothResolved_norm_add_energy_le_of_besselBound`: combines the sum with a
  uniform Bessel bound and obtains `N_P + E_P <= 9 * bound`.
- `thetaCoefficientCarrier_energyTerm_eq_oddSourceSq`: identifies the
  weighted tooth energy exactly with the squared odd-degeneracy edge source
  `Lambda(n)/(2 sqrt(n)) * ||A_0 c_n(f)-A_1 c_n(f)||^2`;
- `thetaCoefficientCarrier_form_le_of_degreeZero_besselBound`: uses the
  character-lattice equation `sum_i c_(n,i)(f)=0` to discharge photon support,
  leaving only the concrete summed odd-source Bessel bound.

The module compiles, and all seven printed declarations report only
`propext`, `Classical.choice`, and `Quot.sound`. This proves that no uniform
positive lower bound on the spectral floors is needed for boundedness: the
existing one-eighth normalization cancels it. The formal specialization now
supplies the source-energy identity from the odd degeneracy lift whenever
`ThetaDegeneracyToothData` is instantiated, and supplies support from degree
zero. It does not yet instantiate those data and the positive cuspidal floors
over every golden level or construct the coefficient maps `c_n(f)`. Also, the
identity `thetaOddSourceSq = energyTerm` is not itself the needed Bessel bound:
using it as both the quantity to estimate and the assumed estimate would be
circular.

## Lean construction of the solve and independent Bessel supplier

`lean_rh_final/RHClose/PressurePseudoinverse.lean:39-271` constructs the
diagonal Moore--Penrose inverse-square-root solve from independently supplied
source coordinates:

\[
v_i=\begin{cases}y_i/\sqrt{\lambda_i},&\lambda_i>0,\\0,&\lambda_i\le0.
\end{cases}
\]

It proves exactly that the energy is the squared positive-mode projection of
the source, hence at most the full source norm; it proves the inverse-floor
cancellation and sums it over varying tooth dimensions. Lines `273-373`
transport this through the canonical eigenbasis of an actual symmetric
operator. All sixteen printed declarations report only `propext`,
`Classical.choice`, and `Quot.sound`.

`lean_rh_final/RHClose/PressureBesselSupplier.lean:48-293` supplies two
independent routes. Given ambient Hilbert vectors `a_(n,j)=R_g e_(n,j)` and
`y_(n,j)(h)=<a_(n,j),h>`, finite Cauchy--Schwarz proves

\[
\sum_{n,j}|y_{n,j}(h)|^2
\leq \|h\|^2\sum_{n,j}\|a_{n,j}\|^2.
\]

Consequently one output bound `sum ||a_(n,j)||^2 <= A_g`, valid at every
cutoff, gives `N_P+E_P <= 9 A_g ||h||^2` for every `P`. This matches the
quantifier order of the level-free automorphic theorem recorded in
`FLT_PHYSICS_BESSEL_SUPPLIERS_2026-09-12.md`. The theorem at `:239-266` allows
the dimensions, spectra, weights and finite family themselves to vary with
`P`, retaining the same `A_g`.

The cleaner second route, at lines `120-188`, assumes one combined
orthonormal family `e_(n,j)`, puts `z=R_g h`, and uses direct Bessel:

\[
\sum_{n,j}|\langle e_{n,j},R_g h\rangle|^2
\leq\|R_g h\|^2\leq C^2\|h\|^2.
\]

It therefore yields `N_P+E_P <= 9 C^2 ||h||^2` using only the selected
level-free operator bound. This route avoids the separate output square-sum
theorem if the arithmetic coefficients occur in this orientation. Its tower
version at `:268-293` permits a different orthonormal family at each cutoff;
there is no cross-cutoff orthogonality premise.

Finally,
`thetaCoefficientCarrier_form_le_of_hilbertOutputBound`
(`PressureBesselSupplier.lean:295-340`) connects the first supplier to the existing
theta carrier. It deliberately requires the exact remaining arithmetic weld at
each tooth:

\[
\operatorname{thetaOddSourceSq}_{P,n}(f)
=\sum_j |\langle R_g e_{P,n,j},h(f)\rangle|^2.
\]

Along with degree zero and the positive cuspidal floor, this identity yields
the full finite golden form bound. The direct counterparts
`thetaCoefficientCarrier_form_le_of_orthonormalSource` (`:342-383`) and
`thetaCoefficientCarrier_form_le_of_orthonormalOperatorBound` (`:385-421`)
require instead the identity with `<e_(P,n,j),R_g h(f)>` and immediately use the
operator bound. Either orientation is enough. Lines `423-499` additionally
formalize the upstream complex-Hilbert shape: the source is the real sum of
squared complex moduli, and
`thetaCoefficientCarrier_form_le_of_complexOrthonormalOperatorBound`
(`:457-499`) feeds it directly into the real carrier. Thus no informal
realification is needed; the exact weighted equality remains the arithmetic
premise. In total, the supplier's sixteen printed declarations report only the
standard trio, and both modules are imported by a successful
aggregate `RHClose.lean` build. The selected upstream FLT source itself uses a
different Lean version and has not been imported or recompiled here.

## The two limits remain a concrete test of this construction

At a tooth the two exact observables are

\[
E_P(f)=\sum_{n,i}|b_{P,n,i}(f)|^2,
\qquad
N_P(f)=\sum_{n,i}\frac{16\kappa_{P,n}}{q_n\lambda_{P,n,i}}
 |b_{P,n,i}(f)|^2.
\]

The energy sum contains only the gradient projection of the edge source.
Any discarded ker D* component must be absent or quantitatively controlled
when comparing with target energy. The weighted second expression must tend
to the target variance for the SAME source maps. An upper bound alone does
not establish either limit.

For example, a mode of fixed lambda=1 with kappa tending to zero has energy
|b|^2 but norm weight 16 kappa/q tending to zero. The inverse-gap cancellation
therefore proves boundedness without automatically proving covariance
convergence. This is the precise remaining spectral-distribution question
for this particular pressure construction.

Next source-level test: construct `h(f)`, the combined orthonormal family
`e_(P,n,j)`, and one fixed kernel `g`; first try the cleaner identity equating
the weighted odd-degeneracy source to
`sum_j |<e_(P,n,j),R_g h(f)>|^2` tooth by tooth. If its adjoint orientation is
the one supplied arithmetically, use the alternative
`<R_g e_(P,n,j),h(f)>` theorem. Discharge the common-ambient
eligibility/orthogonality, window-embedding bounds, and exact complex
squared-modulus normalization, then compute both displayed limits on the proposed dense core.
No physical pressure coefficient
or Newton constant needs to be inserted to prove the finite result above.
