> **Main-session verdict, 2026-09-07 06:20 (Tom: "they're not right — you can make a mess with notes and checking, especially with agents").**
> This is an agent-written audit note (2026-09-06 18:50) with two unnumbered scripts under `experiments/sage/`. Read whole and checked:
> the lattice facts are standard and correct (`Θ_Λ24 = E₄³ − 720Δ`; 480 roots of `E₈⊕E₈` and `D₁₆⁺`; Barnes–Wall's 4320 is the laminated
> branch), and the icosian enumeration is consistent with receipt 84. **What is not right is the note's verdicts, not its arithmetic.**
> (1) It calls receipt 84's sentence "the second shell moves outside the lattice" **false**. Receipt 84 counts star images landing back in
> the *root set* (`key(star(v)) in roots`: 120/240, the norm-1 shell in, the φ² shell out — `_out/84_seam_numerics.txt` line 36) and its
> print string says "lattice" where it means "root set"; the note's own receipt confirms every image stays in the E₈ lattice on the norm-4
> shell. One loose word in a print string is not a false receipt; the two computations agree. (2) Its "important formal-status
> correction" about `YMClosure/SpherePackingStubs.lean` restates what that file's own header says at line 22 ("identification-grade
> wrapper"); nothing was discovered. (3) "The 15 objects are not dimensions" corrects a claim no chapter makes. What survives as a real
> catch: Chapter 4's laminated-ladder table labels the Barnes–Wall rung (4320) "heterotic E₈×E₈ rung", and `E₈⊕E₈` has 480 roots, not
> 4320 — the label is a reading, marked [identification] there, and should not be read as a root count. The Gram-matrix discriminants
> `−7`, `−8` from the golden charge planes are a genuine small computation. **Status**: draft; no verdict in it is registered anywhere;
> not a source for chapters or the Turok write-up.

# Packing audit of the 8–16–24 cascade

Date: 2026-09-06

## Result

The packing hypothesis gives a real and useful bridge, but it also forces a
branch distinction that the current cascade prose sometimes suppresses.

- The **15 objects** at level 167 are supersingular elliptic curves (equivalently,
  basis states of the Brandt module). They are not dimensions.
- The **8, 16 and 24** are Euclidean lattice ranks and, separately in the
  Myers–Perry construction, spacetime dimensions. Equating those two uses at
  each rung is identification-grade.
- At rank 8, the chosen Euclidean lattice is $E_8$. This is the strongest
  rung: its lattice, density and theta series are independently controlled.
- At rank 16, the even-unimodular branch is $E_8\oplus E_8$ or
  $D_{16}^{+}$. Both have theta series $E_4^2$ and therefore 480 norm-2
  vectors. The number 4320 belongs to the laminated/Barnes–Wall packing
  branch, not to the minimal shell of either even unimodular rank-16 lattice.
- At rank 24, $E_8^3$ and the Leech lattice are different branches. Their
  exact relation is
  \[
  \Theta_{\Lambda_{24}}=\Theta_{E_8^3}-720\Delta
  =E_4^3-720\Delta.
  \]
  Thus $E_8^3$ has 720 roots while Leech has none; the cusp correction removes
  the root shell and changes the next coefficient from 179280 to 196560.

This means “assume an $E_8$-form packing” cannot mean that the same root
packing is simply stacked unchanged through all three rungs. It can mean that
$E_8$ supplies the rank-8 seed, the golden operator selects the
$E_8\oplus E_8$ branch at rank 16, and a genuine cusp transition changes
$E_8^3$ into the rootless Leech branch at rank 24. The last arrow is not a
lattice inclusion or a golden fold; it is an exact modular-form difference.

## Exact checks

The new Sage receipt
`experiments/sage/packing_cascade_theta_bridge.sage` performs 19 exact checks
over rational truncated power series. It verifies

\[
\begin{array}{c|c|c}
\text{rank} & \text{theta series} & [q^1]\Theta \\
\hline
8 & E_4 & 240\\
16 & E_4^2 & 480\\
24,\ E_8^3 & E_4^3 & 720\\
24,\ \Lambda_{24} & E_4^3-720\Delta & 0
\end{array}
\]

and $[q^2]\Theta_{\Lambda_{24}}=196560$. It also verifies

\[
\dim S_8(SL_2(\mathbb Z))=0,\qquad
\dim S_{12}(SL_2(\mathbb Z))=1.
\]

Independently of the theta calculation, direct coordinate enumeration gives
240 distinct $E_8$ roots, 480 roots in $E_8\oplus E_8$, and 480 roots of
type $D_{16}$. Thus the rank-16 correction does not depend on a modular-form
dimension formula.

The existing receipts 72 and 73 were rerun on 2026-09-06 and add a separate
exact/computational selector. For the standard Coxeter constructions they find

- $E_8$: $M=C^6+C^{-6}$ satisfies $M^2+M-I=0$, with a rank-4 golden
  eigenspace and constant projected norm product $4/5$;
- $E_8\oplus E_8$: the direct-sum operator has the same polynomial, rank-8
  eigenspace and product $4/5$;
- $D_{16}^{+}$: the analogous Coxeter operator has minimal polynomial
  $(x-2)(x^2+x-1)$, and none of the 70 tested rank-8 unions of Coxeter
  eigenplanes has constant projected norm product.

The negative statement is scoped to those Coxeter-eigenplane splittings. It is
not a theorem that $D_{16}^{+}$ admits no other golden structure.

There is also a coordinate correction to receipt 73's prose. The matrix
$M=C^6+C^{-6}$ is not integral in the ambient half-integral coordinate basis
used by that script. It is integral and unimodular in the displayed $E_8$
simple-root basis: its determinant is 1 and characteristic polynomial is
$(x^2+x-1)^4$. This is the correct sense in which it preserves the $E_8$
lattice. Directly summing two copies gives the rank-16 $E_8^2$ continuation.

## What is actually proved in the formal corpus

This audit stands on the following files, read directly:

- `16_riemann_hypothesis/lean_rh_final/SpherePacking/Dim8/E8/Basic.lean`
  defines the rank-8 lattice, proves the explicit basis is unimodular and that
  the lattice is even.
- `16_riemann_hypothesis/lean_rh_final/SpherePacking/Dim8/E8/Packing.lean`
  constructs the packing and proves its density is $\pi^4/384$.
- `16_riemann_hypothesis/lean_rh_final/ClassicalRH/LeechThetaE4Cubed.lean`
  proves pointwise that
  $\Theta_{\Lambda_{24}}=E_4^3-720\Delta$.
- `16_riemann_hypothesis/lean_rh_final/ClassicalRH/Confluence/NiemeierBackbone.lean`
  imports the rank-24 rootless machinery, including the forced coefficient
  196560 and spanning by the minimal shell.

There is an important formal-status correction. The ch15 file
`YMClosure/SpherePackingStubs.lean` does not formalize optimality: its theorems
named `viazovska_d8_optimal` and `ckmrv_d24_optimal` prove only that the displayed
densities are positive, and its framework-to-lattice identifications are
defined as `True`. Published sphere-packing optimality remains theorem-grade by
citation, but those particular framework wrappers do not prove the deployment
claim.

## CM/BPS and Hartnoll bridge

The exact common structure is the icosian realization of $E_8$, not a shared
dimension. In the FKN realization used by receipt 84, the eight simple roots
are icosians over $\mathbb Q(\sqrt5)$; reflection closure gives 240 roots split
as 120 of quaternion norm 1 and 120 of norm $\varphi^2$. The rational
$E_8$ inner product is extracted from

\[
a\bar b+b\bar a=x+\varphi y,\qquad (a,b)_\varphi=x.
\]

This is the concrete packing link to Hartnoll's proposed quaternionic rung:
the seven-dimensional pure-gravity billiard has configuration domain
$H^5/PSL_2(\mathbb I)$, with $\mathbb I$ the icosian ring, while the same
ring realizes the $E_8$ golden fold. The dimensions refer to different
objects: seven-dimensional spacetime, a five-dimensional hyperbolic billiard,
and a rank-8 Euclidean lattice.

A corrected exact enumeration in `experiments/sage/icosian_cm_chemical_bridge.sage`
sharpens this considerably. Using the nontrivial field homomorphism
$\sqrt5\mapsto-\sqrt5$ explicitly, the FKN star is an integral involutive
automorphism of the $E_8$ additive lattice. It sends all 240 roots into that
lattice, but it is not an isometry of the $E_8$ form: 120 remain on norm 2 and
120 move to norm 4. The older receipt 84 sentence saying that the second shell
moves “outside the lattice” is therefore false; it moves outside the 240-root
set while remaining in the lattice.

The same enumeration finds 60 icosians $\alpha$ with
$\operatorname{Trd}(\alpha)=\varphi-1$ and
$\operatorname{Nrd}(\alpha)=2$, and 60 with trace $-\varphi$. For an element
in the first set, the rank-2 $E_8$ Gram matrix generated by $1,\alpha$ is

\[
\begin{pmatrix}2&-1\\-1&4\end{pmatrix},
\]

of determinant 7, while its star image has Gram matrix

\[
\begin{pmatrix}2&0\\0&4\end{pmatrix},
\]

of determinant 8. Thus the fold produces the quadratic-form discriminants
$-7$ and $-8$ exactly. This is a computation-grade bridge from the icosian
$E_8$ packing to two of the CM discriminants already present among the
supersingular cells. It is stronger than a matching count, but it does not by
itself embed the $D=-7$ CM field into the quartic Satake field.

For CM/BPS attractors, an $E_8$ shell can serve as a candidate discrete charge
lattice only after a charge map is supplied. CM discriminant, BPS central
charge and the supergravity symplectic/quartic invariant do not follow from a
Euclidean norm by themselves. The strongest immediate test is to realize the
golden Satake element as an actual icosian $\alpha$ with

\[
\operatorname{Trd}(\alpha)=a,\quad
\operatorname{Nrd}(\alpha)=2,\quad a^2+a-1=0.
\]

Such an element would lie on the $E_8$ norm-4 shell under the FKN form and
would satisfy the quartic

\[
x^4+x^3+3x^2+2x+4=0.
\]

The enumeration supplies these elements and hence gives an exact
CM-quartic/icosian/packing bridge. It remains identification-grade as a BPS
charge until its supergravity charge
pairing and entropy invariant are matched. Also, because 2 is inert in
$\mathbb Q(\sqrt5)$, its prime ideal has norm 4; this must not be equated with
the rational Brandt $q=2$ correspondence, whose graph valency is 3.

## Tiers

- **Theorem-grade:** the classical lattice classification facts cited above;
  $E_8$ packing density; the Leech theta identity; the theta coefficients;
  the icosian construction as cited from FKN.
- **Computation-grade:** the 19 exact Sage checks; the 70-splitting rank-16
  scan; the exact Coxeter matrices and their minimal polynomials.
- **Identification-grade:** Euclidean lattice rank equals the Myers–Perry
  spacetime rung; the cusp transition is physical condensation; the 15 curves
  are the $1+2+4+8$ fold labels; an icosian shell is the BPS charge lattice;
  Hartnoll's quaternionic billiard is the dynamical completion of this
  packing.

The main correction to carry into later work is simple: rank 16 has two
different packing stories (even-unimodular with 480 contacts, laminated/Barnes–
Wall with 4320), and rank 24 has two different $E_8$-related stories
($E_8^3$ with 720 roots, Leech with none). The cascade needs explicit maps
between these branches before packing can be used as the BPS dynamics.
