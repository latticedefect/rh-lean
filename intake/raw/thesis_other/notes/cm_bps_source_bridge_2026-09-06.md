# CM/BPS source bridge: charge lattice, attractor, and reduction at 167

Date: 2026-09-06

This note isolates what follows from Ferrara–Kallosh–Strominger (1995), Moore
(1998), Deuring, and the exact Sage test
`experiments/sage/cm_bps_attractor_potential_2026_09_06.sage`.
The run log is
`experiments/sage/_out/cm_bps_attractor_potential_2026_09_06.log`; it ends with
`ALL CHECKS PASSED`, with symbolic and numerical checks labelled separately.

## Required corpus audit

Searches across both vendored Sphere-Packing trees, `lean_rh_final/SpherePacking`,
and the sibling `ClassicalRH`, `RiemannHypothesis`, and
`PrimeNumberTheoremAnd` trees used these terms: `complex multiplication`,
`supersingular`, `attractor`, `binary quadratic`, `discriminant`, `Legendre
symbol`, `quadratic form`, `even unimodular`, `E8 lattice`, and `Leech`.
This reduction stands on Mathlib's
`NumberTheory/LegendreSymbol/Basic.lean`, the binary-form hits
`ClassicalRH/Confluence/DegreeForm.lean` and
`RiemannHypothesis/DegreeForm.lean`, and
`SpherePacking/Dim8/E8/Basic.lean` for the actual integral even E8 lattice.
No searched corpus file supplies the BPS equations or Deuring's theorem.

## Exact published chain

**[Theorem-grade, within the FKS model.]** FKS study static, spherically
symmetric extremal black holes in four-dimensional `N=2` supergravity coupled
to vector multiplets. Their BPS mass is
`M=|z|=|q^(e)_Λ X^Λ-(i/2)q^(m)ΛF_Λ|` (eq. 14). Vanishing gravitino and gaugino
variations gives a first-order radial flow in `rho=1/r`. Its fixed scalar depends
on the charges and not on asymptotic moduli; the limiting solution is
Robinson–Bertotti. Their simply integrated magnetic family also chooses
`q^0=0` and all-real or all-imaginary special coordinates. This is not a
theorem that a rotating Myers–Perry black hole is BPS.

**[Theorem-grade, in Moore's `K3 x T^2`, `N=4` model.]** A dyonic charge pair
defines

```
Q_pq = (1/2) [[p^2,-p.q],[-p.q,q^2]],
D_pq = -4 det(Q_pq) = (p.q)^2-p^2 q^2 < 0,
tau(p,q) = (p.q + sqrt(D_pq))/p^2.
```

Positivity of `Q_pq` is required. The K3 factor is attractive with rank-two
transcendental lattice of Gram form `2Q_pq`; Shioda–Inose relates it to CM
elliptic curves. If both `L_pq=<p,q>_Z` and `Q_pq` are primitive, Nikulin
uniqueness gives Moore's `N(D)=h(D)`. Without primitive `Q`, Moore instead has
`N(D)=sum_m h(D/m^2)`. The class-number formula is therefore model- and
hypothesis-specific.

**[Theorem-grade, source convention.]** Moore has
`A/(4pi)=|Z_*|^2=sqrt(-D)`, hence `S_BH=pi sqrt(-D)` in `G_N=1` units. His
`N=8` section uses a positive quartic convention and writes
`S/pi=M^2=sqrt(D_quartic)`. The sign must be tracked. Neither formula is a
Kerr/CFT chiral-central-charge formula.

**[Theorem-grade.]** Deuring reduction sends a good CM elliptic curve to a
supersingular curve at 167 iff 167 is inert or ramified in its imaginary
quadratic CM field. When `167` does not divide `D`, this is `(D/167)=-1`.
Thus the exact bridge is

```
primitive positive charge pair -> Q_pq -> CM attractor tau_Q
-> good reduction at 167 -> supersingular iff (D/167)=-1.
```

Deuring lifting is not unique. Many CM discriminants and ideal classes can
reduce to the same supersingular `j`. The fifteen level-167 vertices are
supersingular isomorphism classes, not fifteen unique CM discriminants and not
a spacetime dimension.

## Exact constructive potential test

**[Computation-grade, exact Sage.]** For an integral positive form `(a,b,c)`,

`V_Q(x,y)=[a(x^2+y^2)+bx+c]/y`

on the upper half-plane has the unique critical point
`x_*=-b/(2a)`, `y_*=sqrt(-D)/(2a)`, exactly Moore's CM point. The Euclidean
Hessian there is `(2a/y_*) I`, positive definite, and
`V_Q(tau_Q)=sqrt(-D)`. With the hyperbolic metric
`ds^2=(dx^2+dy^2)/y^2`, negative gradient flow has linearisation
`-sqrt(-D) I`; every requested admissible form is a stable attractor.

The script checks representatives
`-3:(1,1,1)`, `-4:(1,0,1)`, `-7:(1,1,2)`, `-8:(1,0,2)`, and
`-20:(1,0,5)`. It also verifies the entropy chemical potentials

```
S=pi sqrt(4ac-b^2),
mu_a=2pi c/sqrt(-D), mu_b=-pi b/sqrt(-D), mu_c=2pi a/sqrt(-D).
```

Euler homogeneity and all three infinitesimal `SL2` orbit identities vanish
exactly. These are the charge-conservation checks: entropy is constant along
the U-duality orbit while the integral charge form itself remains fixed during
radial moduli flow.

The Legendre results are
`(-3/167)=(-4/167)=(-7/167)=(-8/167)=-1` and `(-20/167)=+1`.
The first four reduce supersingularly; `D=-20` reduces ordinarily at 167.

For any proposed projection of the Ricci vector field to moduli coordinates
`R=(R_x,R_y)`, equality with BPS flow up to positive time rescaling requires

`R_x (grad_h V)_y - R_y (grad_h V)_x = 0`

and `dV(R)<0` away from the fixed point. A positive time reparametrisation
changes speed only. The earlier nonzero-curl obstruction applies to the
specific edge mobility `diag(w)`; the BPS model uses hyperbolic mobility
`y^2 I`, so it neither conflicts with nor repairs that edge-coordinate result.
An explicit graph-to-`(x,y)` map would make this parallelism test decidable.

### Exact Hartnoll/Satake phase reduction and its limit

**[Theorem-grade algebra, exact Sage verification.]** Specialise the same
potential to

`V=(x^2+y^2-Ax+q)/y`

and its hyperbolic negative-gradient flow. Sage derives exactly

`x xdot + y ydot = -y(x^2+y^2-q)`.

The Satake circle `x^2+y^2=q` is therefore invariant. Parametrising its upper
half by `tau=sqrt(q) exp(i theta)` and
`lambda=2sqrt(q) cos(theta)` reduces the BPS flow to

```
theta_dot = 2sqrt(q) cos(theta)-A = lambda-A,
lambda_dot = -sqrt(4q-lambda^2)(lambda-A).
```

This is a direct BPS-potential evolution law for Hartnoll's phase variable. Its
fixed charge is `A`; positive time rescaling multiplies the right-hand side but
cannot reverse its direction. The script also integrates the full two-variable
flow for `A=1,q=2` from `(0.2,0.4)`, `(2,1)`, and `(-1,3)`. In all three runs
`V` is nonincreasing to tolerance `10^-12` over 10,000 RK4 steps and the
trajectory converges to `(1/2,sqrt(7)/2)` within `10^-10`, supporting the
symbolic basin result.

**[Computation-grade comparison.]** The saved exact-tangent Ricci data give the
negative golden root

`lambda_-(0)=-phi`, `lambda_dot_-(0)=-0.137340886388...`,

but the fine trajectory (`dt=0.025`) has
`lambda_-(30)=-1.313778748212... > -phi`. It first moves downward and then
turns around in the sampled numerical trajectory. This trajectory comparison
does not have a certified ODE error bound, although the independent step-size
comparison in `chemical_ricci_relationship.json` agrees to the stated numerical
tolerance. A one-dimensional autonomous fixed-`A` BPS law above cannot do
this under any positive time reparametrisation: uniqueness prevents crossing
its fixed point, and its sign is fixed on either side. Thus identifying the
actual Ricci golden eigenvalue with the same Satake root excludes the simplest
fixed-charge autonomous BPS phase flow. A moving `A`, additional moduli, or a
coupled potential remains compatible with this test.

## Existing writeup and the answer for Turok/Hartnoll

**[Identification-grade audit.]** Section 1 of the Turok writeup already states
the FKS fixed-scalar property, Moore's CM/class-number relation, and marks the
cell/BPS identification as a reading. Section 2d correctly separates inert CM
discriminants (supersingular cells) from split Heegner discriminants including
`-20`. The earlier entropy paragraph should not suggest that the `D=-20`
entropy match itself supplies a level-167 supersingular cell.

`lean/Framework/Substrate/BPSAttractorArithmetic.lean` proves numerical
identities only. Its comments omit Moore's compactification, positivity, and
two primitivity restrictions. Its statements equating primons, extremal Kerr,
and BPS attractors, and interpreting the four-level class-number sum as a
single black-hole count, remain identification-grade.

For Turok, once a cosmological modulus is independently identified with the CM
curve `tau_Q`, Deuring rigorously places it on a level-167 supersingular vertex
exactly on the inert side. For Hartnoll, the same Legendre symbols rigorously
control supersingular reduction and disappearance of the modular elliptic
terms at the `D=-3,-4` orbifold corners. This common arithmetic datum does not
by itself identify Hartnoll's RG or chemical potential with FKS radial flow.
The constructive next test is the displayed parallelism and descent condition.

## Myers–Perry and packing restrictions

**[Computation-grade scalar match; identification-grade physics.]** Equating
the `d=8` equal-spin Myers–Perry expression `2pi J/sqrt(5)` to Moore's
`pi sqrt(-D)` gives `D=-4J^2/5`; integral `J=5` gives `D=-20`. This is an
entropy equality only. The solution is rotating and higher-dimensional,
whereas the sourced BPS flow is static and four-dimensional. Moreover `-20`
splits at 167, so this scalar match does not land on a level-167 supersingular
cell.

**[Theorem-grade lattice facts; identification-grade cascade.]** E8 is the
eight-dimensional even unimodular lattice in the named corpus file. Dimension
16 has two even unimodular lattices (`E8+E8` and `D16+`), and dimension 24 has
24 Niemeier lattices, including the rootless Leech lattice. Selecting E8, one
16-dimensional lattice, and Leech as cascade rungs is additional framework
input; none of FKS, Moore, or Deuring turns those packing dimensions into the
fifteen supersingular-class count.
