# Does the compressed packing become a sheet?

Date: 2026-09-08. Investigation of Tom Blackburn's proposed confined-matter → packing failure → sheet transition.

## Result and scope

There are three distinct, calculable events in the current geometry:

1. The shortest-distance contact graph changes at \(t=\varphi^{-1}\).
2. The continued central-spring operator loses shear stiffness at \(t=0\), although the spatial coordinates remain three-dimensional.
3. Continuing the **labels** to \(t=-1\) flattens the selected matter tetrahedron into an \(A_2\) sheet normal to \([111]\). The surrounding twelve-point cell still spans three dimensions.

These events are not interchangeable. They give concrete candidates for the packing and sheet parts of Tom's proposal, but the current pressure flow does not carry the system through them to a two-dimensional bulk spacetime.

The [Sage receipt](spacetime_endpoint_rank_and_shear_audit.sage) checks the geometry and principal symbols exactly, with a separate finite-wave numerical control. Its [machine-readable output](_out/spacetime_endpoint_rank_and_shear_audit.json) records the checks, assumptions and source hash. This is not a derived horizon, Einstein metric, or Turok boundary condition.

## 1. Begin with the existing tetrahedron, not an imposed flattening

Receipt 184 uses
\[
r_1=(1,t,0),\qquad r_2=(t,0,1),\qquad r_3=(0,1,t)
\]
with the cell centre as fourth vertex. Let \(R\) have these three vectors as columns. Its material-coordinate Gram matrix is
\[
H=R^TR=(1-t+t^2)I+t\,\mathbf1\mathbf1^T.
\]
The eigenvalues and determinant are
\[
(1+t)^2,\qquad 1-t+t^2,\qquad 1-t+t^2,
\qquad
\det H=(1+t^3)^2.
\]
On the original contraction interval \(0\le t\le1\), all are positive. In particular, \(H(0)=I\): the tetrahedron is neither singular nor planar at the octahedral endpoint. The full twelve-labelled-vertex family also has
\[
\sum_a v_av_a^T=4(1+t^2)I.
\]
The coincidence of twelve labels into six positions at zero is therefore not a loss of spatial rank. Merging duplicate labels changes weights, not this rank conclusion. **[Exact computation]**

## 2. A genuine golden contact switch, but not yet a packing theorem

The distinct squared pair distances in the full cell are
\[
4t^2,\quad4,\quad4(1+t^2),\quad2(1+t^2-t),\quad2(1+t^2+t).
\]
For \(0<t\le1\), the minimum is
\[
d_{\min}^2=\min\{4t^2,\;2(1+t^2-t)\}.
\]
Their crossover is exact:
\[
t^2+t-1=0
\quad\Longrightarrow\quad
t_c=\frac{\sqrt5-1}{2}=\varphi^{-1}.
\]
Above the crossover, the nearest-distance graph has 24 edges and is connected. At the crossover both distance classes tie, giving 30 edges. Below it, the strictly nearest-distance graph consists of six isolated pairs. The receipt checks these cases at \(t=3/4,t_c,1/2\) with exact algebraic arithmetic; the distance inequalities establish the corresponding intervals.

This is a real change of the local contact geometry, not a loss of spatial dimension. It does **not** prove failure of a global sphere packing: the receipt does not construct a global tiling, assign evolving exclusion radii or specify when longer-range bonds are removed. Replacing the hopping graph by the strictly nearest-distance graph would be an additional interaction rule. Nor is the central-spring operator used below that twelve-vertex contact graph: its bonds are the centre-to-neighbour vectors \(v_a\). **[Exact contact geometry; conditional physical interpretation]**

## 3. Volume can survive while a propagation sector becomes singular

Use the implemented dynamical matrix from Chapter 11's receipt 11, with the FCC neighbour vectors replaced by the continuously labelled jitterbug vectors:
\[
D(k,t)=\sum_a[1-\cos(k\cdot v_a)]\frac{v_av_a^T}{|v_a|^2}.
\]
This assumes equal central spring stiffness, unit inertial mass and no prestress or angular forces. It is a frozen local stencil; a globally compatible deformed lattice has not been supplied. The sum retains twelve labels, including their multiplicities at zero.

For \(k=\epsilon n\),
\[
D(\epsilon n,t)=\epsilon^2 A(n,t)+O(\epsilon^4),\qquad
A(n,t)=\frac{1}{2(1+t^2)}
\sum_a(n\cdot v_a)^2v_av_a^T.
\]
Along a coordinate axis, the longitudinal and transverse squared speeds are
\[
c_L^2=\frac{2(1+t^4)}{1+t^2},\qquad
c_{T,1}^2=c_{T,2}^2=\frac{2t^2}{1+t^2}.
\]
Thus
\[
A(e_x,0)=\operatorname{diag}(2,0,0),\qquad
\det A(e_x,t)=\frac{8t^4(1+t^4)}{(1+t^2)^3}.
\]
The two axis-transverse modes soften to zero even though \(\det H(0)=1\). **This supplies a precise sense in which an elastic propagation description can fail before the matter volume vanishes.** **[Exact conditional principal-symbol calculation]**

The strain calculation makes the distinction explicit. Write strain coordinates as
\((\epsilon_{xx},\epsilon_{yy},\epsilon_{zz},\epsilon_{yz},\epsilon_{xz},\epsilon_{xy})\).
The quadratic energy
\[
Q(\epsilon)=\frac{1}{2(1+t^2)}
\sum_a(v_a^T\epsilon v_a)^2
\]
has zero normal/shear cross block, shear block \(8t^2I/(1+t^2)\), and normal block
\[
\frac{2}{1+t^2}
\left[(1-t^2+t^4)I+t^2\mathbf1\mathbf1^T\right].
\]
The normal block stays positive because
\(1-t^2+t^4=(t^2-\tfrac12)^2+\tfrac34\).
For \(t>0\), the full strain form is positive definite; at zero its rank drops from six to three, losing the three pure-shear strains. Positive strain energy implies a positive acoustic form for every nonzero propagation direction and polarization. At zero this strong-ellipticity condition fails.

This is not complete loss of propagation. At zero,
\[
A(n,0)=2\,\operatorname{diag}(n_x^2,n_y^2,n_z^2).
\]
Along the thesis's distinguished unit \([111]\) direction, all three eigenvalues are \(2/3\), not zero. Indeed its transverse speed throughout the path is
\[
c_{T,[111]}^2=\frac{2(1+t^4)}{3(1+t^2)}>0.
\]
The endpoint has direction-dependent floppy modes, not one common rank-two spatial propagation metric. Calling the spring polarizations physical photons or gravitons would require the additional field identification, constraints and time normalization; those do not follow from mode counting.

## 4. A non-imposed \(A_2\) matter sheet does exist on the signed continuation

Continue these **same labelled coordinates** to \(t=-1\). Then
\[
r_1=(1,-1,0),\quad r_2=(-1,0,1),\quad r_3=(0,1,-1),
\qquad r_1+r_2+r_3=0.
\]
All lie in \(x+y+z=0\). The Gram spectrum is now \(0,3,3\): exactly one material direction is lost and two survive. Taking the three vectors and their negatives gives six norm-two vectors in that plane. Two independent generators have Gram matrix
\[
\begin{pmatrix}2&-1\\-1&2\end{pmatrix},
\]
the \(A_2\) root geometry. Thus the original tetrahedron has become a central point plus a triangle, with an associated six-root planar configuration. **[Exact computation; colour interpretation remains the thesis's identification]**

But the full unlabelled vertex sets satisfy
\[
\{v_a(-1)\}=\{v_a(1)\},\qquad
\sum_a v_a(-1)v_a(-1)^T=8I.
\]
The bulk has returned to a cuboctahedral point set, not become a sheet. Its central-spring shear stiffness has also returned to a nonzero value. The selected material subcomplex remembers the continuation of the labels; the unlabelled bulk does not.

Consequently, this is a **candidate matter-sheet continuation**, not yet a collapse of all three-dimensional space. To make it a spacetime phase boundary, the model must explain what happens to the surviving out-of-plane bulk degrees of freedom—decoupling, surgery, confinement or another explicit rule—and why this continuation of the labels is physically selected.

## 5. The present pressure dynamics cannot cross the endpoint

Receipt 184's constitutive law is
\[
\dot t=-M(t)g\lambda^2t^2.
\]
For constant \(M>0\), with \(t(0)=1\), the exact solution is
\[
t(\tau)=\frac{1}{1+Mg\lambda^2\tau}.
\]
It approaches zero only as \(\tau\to\infty\), and never reaches the signed branch. More generally, bounded positive mobility cannot make
\[
\Delta\tau=\int_0^1\frac{dt}{M(t)g\lambda^2t^2}
\]
finite. A discontinuous packing change, inertial dynamics, a singular mobility or another specified continuation would change that conclusion, but none is generated by this first-order pressure equation.

## 6. Controls against mistaking an operator choice for inevitable spacetime failure

An equal-rate scalar jump symbol on the same neighbour geometry,
\[
\varepsilon(k,t)=\frac1{12}\sum_a[1-\cos(k\cdot v_a)],
\]
has quadratic coefficient \((1+t^2)I/6\), which remains rank three at zero. Geometry alone therefore does not force a propagation singularity.

Likewise, adding a positive vector-Laplacian term
\[
\eta\sum_a[1-\cos(k\cdot v_a)]I,\qquad\eta>0,
\]
to the central-spring symbol retains the uniform-displacement zero mode at \(k=0\), but gives axis endpoint eigenvalues \(2+2\eta,2\eta,2\eta\). The lost shear modes are restored. This is a sensitivity control, not a claim that the thesis already derives this extra term. Prestress, noncentral couplings or bending stiffness must be justified or excluded before treating the shear singularity as physically compulsory.

## 7. What this establishes for the proposed transition

The contact change, the elastic shear singularity and the planar matter continuation are now explicit, distinct targets. The most specific unresolved step is a **dynamical contact/surgery rule connecting them and eliminating the out-of-plane bulk response**, rather than simply another scalar compression coefficient.

No loss of a Lorentzian spacetime metric, causal horizon or quantum-gravity completion is inferred here. A spatial sheet and a two-sheeted spacetime are also different constructions. The comparison with Turok needs an actual boundary action, admissible data and matching of fields; planar coordinates alone cannot establish it.

### Verification and provenance

The receipt builds directly on the labelled geometry of [receipt 184](184_tetrahedron_rides_jitterbug_compression.sage) and the implemented central-force symbol of [Chapter 11 receipt 11](../../11_qm_brandt_arithmetic/sage/11_gravitational_waves_phonons.sage), not that older script's stronger physical interpretation. Its numerical control compares the exact principal matrix with the full trigonometric symbol at five shape parameters and three propagation directions.

The completed run passes **43 checks: 42 exact algebra/geometry checks and one numerical small-wavevector control covering 15 comparisons**. The source hash in the saved output identifies the tested script.

A concurrent Chapter 4 addition introduces an independent flattening coordinate in receipt 185. The present audit concerns the original jitterbug coordinate and its signed continuation; its failure to reach a sheet under that pressure law does not exclude a separately specified two-coordinate or surgery model. No result from receipt 185 is counted among this audit's checks.

The prerequisite corpus search covered the vendored Sphere-Packing-Lean tree, Mathlib and the sibling ClassicalRH, RiemannHypothesis and PrimeNumberTheoremAnd namespaces using Gram, PosDef and rank terminology. The matrix reduction is the familiar Gram positivity represented by Mathlib's LinearAlgebra/Matrix/PosDef.lean, including Matrix.posSemidef_conjTranspose_mul_self. No new Lean theorem is claimed: the new parameter-dependent identities and contact-graph counts are Sage-checked and are flagged for a Lean port if used as formal thesis lemmas.
