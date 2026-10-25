# The involution evolves around [111]: a clock and lattice test

Tom Blackburn's clarification, 12 September 2026: the internal involution
evolves around [111], and this evolution is proposed as the flow of time.

**Result.** A moving family of internal reflections about this axis gives an
exact clock kinematics. Products of successive reflections generate continuous
rotation around [111]. Under an explicit preference for opposite neighbour
orientations, a pentagonal loop has a twisted ground state whose energy and
spectrum contain the golden ratio. Neither result alone derives Lorentzian
time or a golden spiral. The actual E8 Coxeter operator also passes an exact
30-step phase test, with a specific limitation on identifying its axis.

[Sage source](sage/axial_clock_pentagon_2026_09_12.sage) and
[receipt](sage/_out/axial_clock_pentagon_2026_09_12.json): 21 exact checks.
These supplement receipts 198 and 203, rather than replace their models.
No new Lean claim is made. The relevant existing reductions are
`ClassicalRH/Confluence/GramWitness.lean`, Mathlib's graph Laplacian identities,
and the explicit cycle matrix in `RiemannHypothesis/PentagonalPhase.lean`.
`GoldenAlgebra.lean` already supplies the pentagon identity 2cos(π/5)=φ.

## 1. What rotates, and what is involutive

For an eight-dimensional Myers–Perry spacetime the seven spatial directions
have three rotation planes and one unrotated line. The three signed angular
momenta are J₁,J₂,J₃. Labelling positive and negative orientations gives six
oriented channel labels, not six independent spins. There are eight possible
sign combinations before imposing equal alignment. Chapter 4 §4.1.3 explicitly
uses [111] in the three-channel representation; this is not yet an isometric
projection of the seven-dimensional spatial metric.

Let n=(1,1,1)/√3 in that representation. Write P=nnᵀ, Q=I−P and
A v=n×v. Then A²=−Q and An=0. Choose a unit u perpendicular to n and
M₀=I−2uuᵀ. This mirror fixes n and reflects one transverse direction.

Let Rₙ(θ)=exp(θA). The rotating family is

\[
\boxed{M(\theta)=R_n(\theta)M_0R_n(-\theta).}
\]

It satisfies

\[
M(\theta)^2=I,\quad M(\theta)n=n,\quad\det M(\theta)=-1,
\quad M(\theta+\pi)=M(\theta).
\]

On the transverse plane its mirror axis turns as θ changes. Applying the
*same* M twice restores the state; composing different successive M's gives

\[
\boxed{M(\theta+\delta)M(\theta)=R_n(2\delta).}
\]

Thus the recurring involution can generate axial phase transport. For a
parameter t and differentiable θ(t),

\[
\dot M=\dot\theta[A,M],\qquad
\operatorname{tr}(\dot M^T\dot M)=8\dot\theta^2.
\]

At constant rate ω, the mirror configuration repeats after π/|ω|. A vector
rotating by θ itself repeats after 2π/|ω|. These are different observables;
the factor of two must be preserved when defining a clock.

Using t to write this equation does not derive t from the model. An intrinsic
clock can instead be the **unwrapped** phase θ and its cycle count, provided
the dynamics makes θ monotone on the branch being considered. To identify
this clock with proper time requires a metric and a rate/lapse relation.
The opposite choice of phase orientation remains available. The symmetry
does not select a universal future or a thermodynamic arrow.

This is a precise version of rotation of the internal involution around
[111]. It does not turn an event horizon inside out. Such a claim would
require a transformation of the full metric and causal structure.

## 2. When hexagonal order requires defects

Hexagons tile a plane, and extruding that tiling into prisms tiles flat 3D
space. Consequently three-dimensional space alone does not require pentagons.

For a closed spherical **surface** network with three edges incident at
each vertex, Euler's identity gives a different conclusion. If Fₚ counts
p-sided faces, then 3V=2E, ΣpFₚ=2E and V−E+F=χ give

\[
\boxed{\sum_p(6-p)F_p=6\chi.}
\]

On a sphere χ=2. If only pentagons and hexagons occur, F₅=12. More general
faces give a net defect count, for example F₅−F₇=12 when only 5,6,7 occur.
On a torus χ=0 and all-hexagon networks are possible. This is about the
topology of a specified two-dimensional network, not a theorem about every
3D packing. It also cannot be applied directly to the S⁶ horizon of an 8D
Myers–Perry hole. A relevant S² surface or reduced carrier must be supplied.

There is a separate incompatibility between exact fivefold point symmetry
and a periodic Euclidean 3D lattice. That does not force an ordinary FCC
lattice to become quasicrystalline: an imposed preference for local fivefold
order and its energetic competition with periodic packing would be needed.
This distinguishes the chapter's geometric arithmetic from its physical
frustration interpretation.

## 3. A pentagonal interaction does produce golden algebra

Receipt 203's triangular face cells have a bipartite honeycomb neighbour
graph. They can alternate without frustration. To test an odd defect loop,
suppose the microscopic interaction prefers opposite mirror matrices. For
the phase θ, which has period π, an explicit energy is

\[
E=2\kappa\sum_{\langle ij\rangle}\cos^2(\theta_i-\theta_j),
\qquad\kappa>0.
\]

This neighbour preference is an assumption to derive from the cell
interaction. On a bipartite graph, a π/2 shift on one sublattice converts
this expression to receipt 203's synchronized form 2κΣsin²(θᵢ−θⱼ).
On a pentagon, no global two-sublattice assignment exists.

Set qᵢ=(cos2θᵢ,sin2θᵢ), with |qᵢ|=1. On a cycle with N vertices,

\[
E=\kappa\left[N+\sum_{\langle ij\rangle}q_i\cdot q_j\right].
\]

The adjacency matrix of C₅ has eigenvalues 2,φ⁻¹,φ⁻¹,−φ,−φ,
as already represented in `PentagonalPhase.lean`. Applying its lowest
eigenvalue bound separately to the two components gives

\[
\sum_{\langle ij\rangle}q_i\cdot q_j\geq-5\varphi/2,
\quad \boxed{E_{\min}=\frac{5\kappa}{4}(3-\sqrt5)>0.}
\]

The bound is attained by qᵢ at successive phase increments ±4π/5. The
mirror orientations θᵢ consequently advance by ±2π/5, modulo π. These are
the two chiral twisted ground states. On C₆, alternating qᵢ attains zero.
This is a global minimum proof for the specified isolated loop, not just
evaluation of a guessed configuration. Loops embedded in a larger network
share vertices, so their minima need not be simultaneously attainable.

The golden ratio has therefore appeared from an actual frustrated
interaction. The selected mirror step is 72 degrees, not the golden angle
360/φ²≈137.508 degrees. Neither a golden-angle sequence nor a logarithmic
golden spiral follows from this calculation.

There is, however, an exact **golden frequency ratio** in the small waves
about this ground state. Write θᵢ=θᵢ⁰+ηᵢ and give each cell the same positive
inertia ρ through (ρ/2)Σθ̇ᵢ². At Δθ⁰=±2π/5 the bond's second derivative is
−4κcos(4π/5)=2κφ. Hence

\[
\rho\ddot\eta=-2\kappa\varphi L_{C_5}\eta.
\]

The Laplacian eigenvalues are 0 and (5∓√5)/2, each nonzero value occurring
twice. Consequently

\[
\omega_-^2=\frac{2\sqrt5\kappa}{\rho},\qquad
\omega_+^2=\frac{(5+3\sqrt5)\kappa}{\rho},\qquad
\boxed{\frac{\omega_+}{\omega_-}=\varphi.}
\]

The uniform-phase mode has zero restoring frequency. This gives four stable
relative-phase modes and one neutral mode, with the golden ratio derived
from the pentagon and interaction. It assumes identical coupling strengths
and inertias and an isolated loop. The absolute frequency scale remains
√(κ/ρ); this is not the same operator as the golden Brandt H. The ratio also
means the two oscillatory families have no common exact period.

## 4. The 30-step E8 connection can be tested as an operator

The chapter's existing pentagon/hexagon comparison is 72°−60°=12°.
If those two rotations are composed about the same axis, their relative
phase is ζ₃₀=exp(2πi/30), of order thirty. Its minimal polynomial over
the rationals has degree eight:

\[
\Phi_{30}(x)=x^8+x^7-x^5-x^4-x^3+x+1.
\]

The new receipt constructs an actual product C of the eight simple Weyl
reflections of E8 and checks C³⁰=I, order(C)=30 and χC=Φ₃₀. This verifies
the operator spectrum behind the already-present Coxeter-number comparison.
The dimension-eight statement requires a representation over the rationals;
a real planar rotation already represents a 12-degree step in two dimensions.
The phase comparison alone therefore does not force E8 or eight physical
dimensions.

Also det(C−I)≠0: this E8 Coxeter transformation fixes no nonzero vector.
It cannot itself be the same full-space rotation as an axial map that fixes
[111]. A projection or representation relating these distinct spaces must
be specified. The E8 phase correspondence is an exact algebraic connection,
not yet the physical clock map.

## 5. Waves and interactions are the remaining dynamical bridge

For the existing phase action with a positive inertia ρ, receipt 203 gives
ρ η̈=−4κLη near a synchronized background. Thus relative internal phases
can carry collective wave modes, conditional on that kinetic term and the
specified links. This already gives a mathematical meaning to neighbouring
cells exchanging phase disturbances.

A stationary Kerr ergoregion does not automatically emit waves. Rotating
black holes can scatter and amplify suitable bosonic waves through
superradiance, and perturbed geometries can carry gravitational radiation.
Those are physical mechanisms to investigate, not evidence that the proposed
involution causes them. See the
[Brito–Cardoso–Pani review](https://arxiv.org/abs/1501.06570).

To obtain the lattice phase action from black holes one must identify the
actual metric or matter perturbation associated with M(θ), calculate its
scattering and transfer between cells, and derive the resulting phase
couplings and inertia. The sign favouring opposite neighbours is especially
important: the pentagonal frustration proof depends on it. A time-varying
basis change alone cannot produce physical radiation.

The resulting target is now concrete: a dynamical field reduction in which
the [111] axial phase is a physical clock, the cell perturbations produce
the neighbour interaction, and the network geometry selects its defects.
The clock kinematics, frustrated-pentagon golden spectrum, and E8 phase
comparison are established conditional pieces. A physical time direction,
golden spiral and Kerr-lattice solution remain to be derived from that action.
