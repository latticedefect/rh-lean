# Elser–Sloane, 8D rotation and the mechanisms that can produce 4D Kerr

Research continuation for Tom Blackburn's construction, 12 September 2026.
Separate calculations; no canonical chapter or correspondence text is changed.

**Result.** Several operations have been conflated under “projection.” They have
different mathematical outcomes. A direct Elser–Sloane metric quotient fails for
the explicit Myers–Perry alignment below. Fixed linear slices retain the wrong
large-distance decay for a massive 4D Kerr exterior. Integrating over four
spatial directions produces the correct mass and spin decay, but retains extra
fields. A product parent with those fields constant does reduce exactly to Kerr.
The last construction proves compatibility, not that the isolated 8D cell
dynamically becomes that parent.

| Operation | Established result | Status and scope |
|---|---|---|
| ES applied to a Lorentzian flat background | Signature depends on alignment of time with the retained plane | Theorem-grade linear algebra; exact computation |
| ES quotient of the specified equal-spin 8D metric | A projected inverse-metric component varies along one fibre | Theorem-grade obstruction for this specified map/alignment |
| Fixed affine section of an isolated 8D asymptotic exterior | Metric correction decays as distance to the power −5 | Theorem-grade asymptotic obstruction under the stated section assumptions |
| Integration of weak-field kernels over four spatial directions | Mass kernel becomes 1/R; retained spin kernel becomes 1/R³ | Theorem-grade integral identities; physical reduction is conditional |
| Isotropic internal-volume field retained in a torus reduction | Einstein gravity coupled to a scalar; a varying scalar excludes vacuum Kerr | Theorem-grade within the explicit reduction ansatz |
| Kerr × flat four-dimensional internal space | Exact 8D vacuum parent with exact Kerr quotient | Theorem-grade product construction; different parent from isolated Myers–Perry |

The algebraic receipt has **45 exact checks**, including an independent
linearized Ricci contraction. These are Sage/SymPy checks, not a new Lean
certification or independent validation of the proposed physical identifications.

## 1. Which projection, and where is time?

Use the two-shell matrix from [receipt 196](sage/196_elser_sloane_projected_moment_bridge.sage),
with φ=(1+√5)/2 and λ=5+√5:

\[
R=\begin{pmatrix}
1&\varphi&0&-1&\varphi&0&0&0\\
\varphi&0&1&\varphi&0&-1&0&0\\
0&1&\varphi&0&-1&\varphi&0&0\\
0&0&0&0&0&0&\varphi^2&\varphi^{-1}
\end{pmatrix},\qquad RR^T=\lambda I_4.
\]

This is the matrix used in the earlier factorisation note, not the distinct
five-shell map [I | φI]. Write P=RᵀR/λ. For a Euclidean unit vector u chosen as
the parent time direction, the Lorentzian background matrix is η=I−2uuᵀ.
The candidate projected inverse metric has flat part

\[
C_0=R\eta R^T=\lambda I_4-2(Ru)(Ru)^T.
\]

On the orthogonal complement of Ru its eigenvalue is λ. In the Ru direction
it is λ−2|Ru|²=λ(1−2|Pu|²). Consequently

\[
\boxed{C_0\text{ is Lorentzian}\quad\Longleftrightarrow\quad |Pu|^2>\tfrac12.}
\]

Equality gives degeneracy; a smaller projection gives a positive definite
matrix. For u=e₁,…,e₆, the signature is three positive eigenvalues and one zero.
For u=e₇ it is Lorentzian, with exceptional eigenvalue −2(1+√5).
For u=e₈ it is positive definite, with exceptional eigenvalue 2(1+√5).
These statements use the displayed coordinates and do not select physical time.

Thus a real ES map need not destroy a supplied Lorentzian signature. It also
does not supply that signature from its original positive definite lattice.
Receipt 196's complex-time continuation is another construction. Chapter 4
§4.5.3 labels its physical space/time interpretation as identification-grade.

## 2. An actual ES quotient test on the 8D black hole

Here make a definite, testable alignment:

\[
X=(x_1,y_1,x_2,y_2,x_3,y_3,t,z),\quad Y=RX,
\quad \eta=\operatorname{diag}(1,1,1,1,1,1,-1,1).
\]

The first six coordinates form the three rotation planes. The seventh is
Kerr–Schild time and z is the unpaired spatial coordinate. This alignment is
an explicit trial, not a derivation of the chapter's [111] clock interpretation.

Use the standard Kerr–Schild representation of Myers–Perry, given in
[Frolov, Krtouš and Kubizňák, Appendix E.3](https://utf.mff.cuni.cz/~krtous/papers/BHHSCI-LRR.pdf):

\[
g_8=\eta+H\,k\otimes k,\qquad
g_8^{-1}=\eta^{-1}-H\,k^\sharp\otimes k^\sharp.
\]

For three equal spins a,

\[
\sum_{i=1}^3\frac{x_i^2+y_i^2}{r^2+a^2}+\frac{z^2}{r^2}=1,
\qquad H=\frac{\mu r}{(r^2+a^2)^3F},
\quad F=1-\sum_i\frac{a^2(x_i^2+y_i^2)}{(r^2+a^2)^2}.
\]

On the positive common axis xᵢ=yᵢ=0, z>0, we have r=z, F=1 and k=dt+dz.
Therefore

\[
H(z)=\frac{\mu z}{(z^2+a^2)^3},\qquad
Rk^\sharp=(0,0,0,-2)^T.
\]

A metric quotient compatible with the parent inverse metric would require

\[
C^{ab}(X)=R^a{}_A\,g_8^{AB}(X)\,R^b{}_B
\]

to depend only on Y. This is the condition that the inner products of
pullbacks of base covectors be independent of the point in a fibre. But

\[
\boxed{C^{44}(X)=-2(1+\sqrt5)-\frac{4\mu z}{(z^2+a^2)^3}.}
\]

The vector v=(0,0,0,0,0,0,1,−φ³) satisfies Rv=0. Moving along v leaves Y fixed
and changes z; stationarity removes any dependence on the accompanying change
of t. Yet

\[
H'(z)=\frac{\mu(a^2-5z^2)}{(z^2+a^2)^4}.
\]

For the extremal cell r₀=a/√5 and μ>0, this derivative is strictly negative
on the positive exterior axis z>r₀. Two sufficiently close points on that
fibre are both exterior points and have different C⁴⁴. This disproves
projectability for this trial. The vanishing derivative exactly at r₀ does
not restore a quotient on any exterior neighbourhood.

This is stronger than the earlier fixed-angle-slice test: it uses the actual
ES matrix. Its scope remains this alignment and this metric-quotient rule.
It does not exclude field-dependent maps, averaging, or another parent metric.

## 3. Why choosing a linear slice cannot fix the decay

In asymptotically Cartesian coordinates an isolated eight-dimensional
Myers–Perry metric has g₈−η₈=O(μ/r⁵), as follows directly from its profile.
The dimension-dependent asymptotics are reviewed by
[Myers](https://arxiv.org/abs/1111.1903).

Let X=LY+b be a fixed affine section with bounded, constant differential L.
Assume its spatial directions escape to infinity with parent radius comparable
to the visible radius R, and its induced flat background is nondegenerate
Lorentzian. Then

\[
g_{\rm slice}=L^Tg_8(LY+b)L
             =L^T\eta_8L+O(R^{-5}).
\]

One constant normalization of the background leaves the decay exponent intact.
Its ADM mass is zero: the surface integral scales as R²∂h=O(R⁻⁴).
A massive asymptotically flat Kerr exterior has nonzero ADM mass and a 1/R
mass term. They cannot be isometric under the usual asymptotically flat
boundary conditions. This argument concerns these affine sections, not arbitrary
curved embeddings or nonlocal reductions.

A bounded, fixed-size fibre average with integrable weights likewise preserves
R⁻⁵ at sufficiently large distance. A scale-dependent measure or an unbounded
integration changes this argument's premises.

## 4. A constructive result: integration produces the mass and spin powers

Now test a different operation. Keep time and three spatial coordinates x,
and integrate four Euclidean spatial coordinates y. This is not automatically
integration along the ES fibres of §2. Let R=|x|>0. Radial integration gives

\[
\begin{aligned}
\int_{\mathbb R^4}\frac{d^4y}{(R^2+|y|^2)^{5/2}}
 &=2\pi^2\int_0^\infty\frac{\rho^3\,d\rho}{(R^2+\rho^2)^{5/2}}
 =\boxed{\frac{4\pi^2}{3R}},\\
\int_{\mathbb R^4}\frac{d^4y}{(R^2+|y|^2)^{7/2}}
 &=\boxed{\frac{4\pi^2}{15R^3}}.
\end{aligned}
\]

For example, substitute ρ=Rt and then u=1+t²; both remaining integrals
are elementary powers of u. The second identity also follows by differentiating
the first with respect to R and dividing by −5R.

The leading mass perturbation μ/r⁵ therefore gives A/R, with
A=4π²wμ/3 for a constant integration weight w. The weight must supply the
appropriate inverse-volume units. The leading term odd in a retained spin is
proportional to μa Jᵢⱼxʲ/r⁷ and becomes (Aa/5)Jᵢⱼxʲ/R³. Here J is the
unit antisymmetric generator of the retained rotation plane. Terms odd in
discarded coordinates integrate to zero in a symmetric domain. This only
describes visible leading multipoles; it does not prove that internal rotations
and their associated fields cease to exist.

For a finite ball |y|≤L the exact mass integral is instead

\[
I_L(R)=2\pi^2\left[
\frac{2}{3R}-\frac1{\sqrt{R^2+L^2}}
+\frac{R^2}{3(R^2+L^2)^{3/2}}\right].
\]

At R≪L it has leading behaviour 4π²/(3R); at R≫L it has leading behaviour
π²L⁴/(2R⁵). A finite acceptance window alone therefore does not give a 1/R
law to arbitrarily large distances. This is not the periodic-image Green
function of compact extra dimensions, which has different boundary conditions.

The integrals prove a mechanism for changing the decay exponent. Averaging
metrics does not in general commute with the nonlinear Einstein equations.
One must test the tensor and its extra fields, not just the Newtonian kernel.

## 5. The extra field can be identified and its effect calculated

First use the nonrotating weak-field limit as a necessary consistency control.
In eight-dimensional isotropic spatial coordinates, the static perturbation is

\[
h_{00}=\frac{\mu}{r^5},\qquad
h_{IJ}=\frac{\mu}{5r^5}\delta_{IJ},\quad I,J=1,\ldots,7.
\]

This follows by setting the areal radius to s[1+μ/(10s⁵)] to first order in μ.
After the preceding spatial integration, the raw visible metric has
h₀₀=A/R and hᵢⱼ=Aδᵢⱼ/(5R). Write h₀₀=2U and hᵢⱼ=2γUδᵢⱼ, giving γ=1/5.
A direct contraction of the linearized Ricci tensor gives

\[
R^{(1)}_{00}=-\nabla^2U,\qquad
R^{(1)}_{ij}=(1-\gamma)\partial_i\partial_jU
                         -\gamma\delta_{ij}\nabla^2U.
\]

Outside the source ∇²U=0 but ∂ᵢ∂ⱼU is nonzero. Thus this raw averaged metric
is already nonvacuum at first order. Matching the 1/R term alone is insufficient.

There is a precise candidate explanation. As a separate, explicitly assumed
Kaluza–Klein control, take four flat internal directions with a common scale σ(x):

\[
ds_8^2=e^{-4\sigma(x)}g^E_{\mu\nu}(x)dx^\mu dx^\nu
                  +e^{2\sigma(x)}\delta_{ab}dy^ady^b.
\]

Fields are independent of y, off-diagonal gauge fields are zero, and the
internal directions form a fixed-volume coordinate torus. These assumptions
are not satisfied merely by possessing an isolated Myers–Perry solution.
They are also distinct from Chapter 4 §4.5.3's noncompact phason interpretation.

The reduction can be derived explicitly. In the intermediate visible metric
gᴶ=e⁻⁴σgᴱ, warped-product curvature gives

\[
R_8=R_J-8\Box_J\sigma-20(\nabla_J\sigma)^2,
\quad \sqrt{-g_8}=e^{4\sigma}\sqrt{-g_J}.
\]

Integrating by parts changes the kinetic coefficient from −20 to +12.
The four-dimensional conformal formula is

\[
R_J=e^{4\sigma}[R_E+12\Box_E\sigma-24(\nabla_E\sigma)^2].
\]

Combining these formulas and discarding the boundary divergence gives

\[
\boxed{S_4=\frac{V_4}{16\pi G_8}\int\sqrt{-g_E}
                  [R_E-12(\nabla\sigma)^2]\,d^4x.}
\]

Hence Rᴱᵤᵥ=12∂ᵤσ∂ᵥσ and □ᴱσ=0. Even a null, nonzero gradient gives a nonzero
outer product. A real varying σ therefore excludes vacuum Kerr in this ansatz.
Constant σ does permit vacuum Kerr. This is an exact field-equation condition,
not just an unspecified request for “more dynamics.”

At first order the conformal change explains the raw γ=1/5. The internal
perturbation implies σ=A/(10R). Since gᴱ=e⁴σgᴶ,

\[
h^E_{00}=\frac{3A}{5R},\qquad
h^E_{ij}=\frac{3A}{5R}\delta_{ij}.
\]

The Einstein-frame metric has the vacuum linearized ratio γ=1. Scalar stress
is quadratic in the perturbation and reappears beyond this order. The leading
spin perturbation is unchanged by this conformal transformation, so comparison
with the Kerr leading mass and spin terms gives a candidate retained spin
length a₄=a/3. This is a weak-field coefficient match under this reduction;
it does not establish Kerr multipoles, a Kerr horizon or an extremality map.

## 6. An exact positive construction, including ES coordinates

Let gᴷ be a four-dimensional vacuum Kerr metric. The product

\[
G=g^K\oplus\delta_4
\]

is an eight-dimensional vacuum solution: its connection separates into the
connections of its factors, all mixed curvature components vanish, and
Ric(G)=Ric(gᴷ)⊕Ric(δ₄)=0. The ordinary product projection recovers Kerr exactly.

It can also use precisely the ES coordinate projection. Let R⊥ be obtained
from R by √5↦−√5, and let A be the invertible matrix with row blocks R,R⊥.
Set (Y,Z)=AX and define

\[
G_X=A^T\operatorname{diag}(g^K(RX),I_4)A.
\]

Because RA⁻¹=[I₄ | 0],

\[
\boxed{RG_X^{-1}R^T=(g^K(Y))^{-1}.}
\]

This is independent of Z and is an exact ES quotient. It is a coordinate
description of the product construction: Kerr has been supplied as an input.
Compactifying the internal factor gives horizon cross-section S²×T⁴; without
compactification it gives S²×ℝ⁴. The isolated 8D Myers–Perry horizon is S⁶.
The product also has different asymptotic structure. Therefore this construction
does not prove an ES projection of the original isolated cell into Kerr.

## 7. What these results change in the chapter connection

The promising route is now more specific:

1. Use the lattice/ES construction to define visible and internal variables.
2. Derive their measure, kinetic terms and couplings from the actual cell action.
3. Establish a regime in which the visible graviton has the Einstein tensor
   structure and the internal fields have a constant, stationary exterior state.
4. Solve that effective exterior with its boundary conditions and compare its
   curvature invariants and geodesics with the Queen's Kerr calculations.

The existing [192 action](sage/192_maxwell_phase_bianchi_closure.sage),
[194 completion](sage/194_perfect_square_maxwell_bianchi_completion.sage),
and [202 projection/clock test](sage/202_projection_gravity_clock_test.md) matter
here: the framework already has a covariant action and controlled field tests.
The earlier [Queen's derivation note](QUEENS_KERR_CELL_DERIVATION_2026-09-12.md)
also establishes Kerr within a specified rotating vacuum ansatz. The new
calculation does not erase those results. It identifies the conditions needed
to connect them to a reduction of the proposed parent.

There is a close structural analogue to Chapter 5's operator problem, illustrated
in receipt 202: eliminating coupled hidden components retains their effect in
the visible resolvent. Deleting them is generally not an autonomous quotient.
Here the same issue appears geometrically as fibre dependence and internal-field
stress. This analogy motivates a reduction with retained fields; it is not a
proof that Brandt variables equal spacetime metric components.

The present tests establish neither a collapse to a 2D sheet nor a relation
between Fano incidence and a spacetime quotient. Those constructions retain
the distinct meanings proved in the preceding notes.

## Verification and sources

[Exact script](sage/es_kerr_reduction_mechanisms_2026_09_12.sage) and
[JSON receipt](sage/_out/es_kerr_reduction_mechanisms_2026_09_12.json).
The receipt records its source hash. A Sage/SymPy coercion issue in the initial
integral check was resolved by keeping that block in Python's SymPy domain;
the final run uses exact expressions throughout.

Local receipt 196 and note 202 were read in full; the Chapter 4 §4.5.3–4.5.4
passage was checked directly. Primary external inputs are the Myers review
and Appendix E.3 of the Frolov–Krtouš–Kubizňák review linked above. Their
background metric formulas are inputs; the projection and integration tests
are the calculations displayed here.

Before deriving, the corpus search used `orthogonalProjection`, `rankOne`,
`Gram`, `Schur`, and integral/rpow terms across SpherePacking, Mathlib,
ClassicalRH, RiemannHypothesis and PrimeNumberTheoremAnd. The reusable
factored-Gram reduction is
`ClassicalRH/Confluence/GramWitness.lean` (read in full), with the orthogonal
projection infrastructure in `Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean`.
This uses their standard linear-algebra reductions; no claim is made that
the new gravitational argument is already formalized there.
