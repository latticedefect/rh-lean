# An exact E8 mirror inside the H4 fold

19 September 2026. The physical question and Kerr-cell interpretation are Tom
Blackburn's. The calculations in this note were developed with AI assistance.
They test a mathematical bridge and do not independently validate the proposed
black-hole substrate.

## Result

The existing E8-to-H4 fold already contains four noncentral, root-preserving
involutions. Each is a reflection on **both** golden invariant four-planes.
The first two generate an order-five rotation on a canonical active two-plane
in each four-plane. Thus an exact E8 mirror representation compatible with
the fold exists. The two active rotations have golden-conjugate spectra.

An isotropic Euclidean mirror-distance penalty has golden-conjugate sector
costs in the ratio phi squared. This is a conditional energy choice: an exact
E8 Weyl transporter can make the same pair's intertwining defect zero. The
lattice therefore specifies compatible mirror geometry but does not select
the transporter, inertia, physical coupling, or Kerr angular rate.
The thesis's Hartnoll--Yang orbit, chemical-potential and Heegner carrier
is separate; §6 checks the exact points of contact and nonidentification.

[Sage source](sage/214_e8_h4_involution_mirror.sage) and
[machine receipt](sage/_out/214_e8_h4_involution_mirror.json) record 39 exact
checks over Q(sqrt(5)), including the action on all 240 roots.
The [direct icosian test](sage/215_e8_mirror_on_icosian_hartnoll.sage)
adds 54 exact checks on the existing golden trace classes and five
right-unit classes; its result is in §7.

## 1. The parent lattice involutions

Use the Bourbaki simple roots and the four commuting pairs already established
in [Turok notebook 04](../notes/Turok%20Correspondance/notebooks/04_coxeter_fold_e8_h4_e10.sage):

\[
\rho_1=s_2s_5,\qquad \rho_2=s_4s_6,\qquad
\rho_3=s_3s_7,\qquad \rho_4=s_1s_8.
\]

Within each pair the simple roots are orthogonal, so the reflections commute.
Consequently every \(\rho_i^2=I_8\). Direct enumeration confirms that each
\(\rho_i\) permutes the complete set of 240 E8 roots. For \(\rho_1\), 60
roots are fixed, 4 are mapped to their negatives, and the 180 nonfixed roots
form 90 two-cycles. The metric here is the positive Euclidean E8 metric.

Set \(C_f=\rho_1\rho_2\rho_3\rho_4\). Its characteristic polynomial is
\(\Phi_{30}\), and it has order 30. Over \(K=\mathbb Q(\sqrt5)\), write
\(\varphi=(1+\sqrt5)/2\) and

\[
q_+(x)=x^4-\varphi^{-1}(x^3+x^2+x)+1,\qquad
q_-(x)=x^4+\varphi(x^3+x^2+x)+1.
\]

Then \(\Phi_{30}=q_+q_-\) and \(V_\pm=\ker q_\pm(C_f)\) are orthogonal
four-planes. Each \(\rho_i\) preserves each plane. On each plane it has
parity dimensions \((\dim V^{+},\dim V^{-})=(3,1)\): precisely one mirror-normal
line and three fixed directions. This is stronger than identifying two
four-dimensional spaces by their dimensions; the same explicit E8 lattice
automorphisms act as mirrors on the actual folded sectors.

The result also reaches the projection plane displayed in Chapter 4. The
existing witness \(w=s_{\beta_1}s_{\beta_2}s_{\beta_3}\), with
\(\beta_1=(1,0,0,0,0,1,0,0)\),
\(\beta_2=(0,0,0,0,0,1,1,0)\), and
\(\beta_3=(0,0,0,0,0,-1,1,0)\), maps \(V_-\) to
\(\operatorname{row}(R_\parallel)\) in the notebook's row convention.
Conjugating gives \(J_{\rm display}=w^{-1}\rho_1w\). The receipt checks that
this remains a root-preserving involution and has parity dimensions
\((3,1)\) on that very row plane. This transports an actual operator,
not merely its spectrum, to the thesis projection coordinates.

## 2. The chosen mirror pair's active plane and finite motion

Inside either golden block, take the span of the negative eigenlines of
\(\rho_1\) and \(\rho_2\). The receipt verifies that this span has dimension
two and is preserved by both mirrors. Their product \(Q=\rho_1\rho_2\) has
order five. On the active plane in \(V_+\) and \(V_-\), respectively, its
characteristic polynomials are

\[
x^2-(\varphi-1)x+1,\qquad x^2+\varphi x+1.
\]

These are rotations through 72 and 144 degrees, up to orientation. The five
conjugates \(J_k=Q^k\rho_1Q^{-k}\), \(k=0,\ldots,4\), are distinct exact E8
involutions. They supply a finite sequence of internal mirror orientations.
The second generator is \(\rho_2=Q^2\rho_1Q^{-2}\).

The involution also gives a precise parity census. On the eight-dimensional
ambient space, \(\rho_1\) has six positive and two negative eigenvectors,
so \(\det\rho_1=+1\). It reverses orientation separately on each golden
four-plane, where the signature is \((3,1)\); the two reversals cancel in
eight dimensions. Its 60 fixed roots form a rank-six \(D_6\) root system,
and the four roots mapped to their negatives form \(A_1\oplus A_1\).
The receipt identifies \(D_6\) by the six simple roots' Gram graph, rather
than only by its root count. A scalar field with one independent value per
root would have 150 even and 90 odd linear combinations under the induced
root permutation. Those are dimensions of a **root-label field space**,
not counts of particles or independent eight-dimensional directions. They
are not the orbit variables used in the thesis's Hartnoll--Yang and Heegner
construction, described in §6 below.
If a future action on that field space is invariant under this exact
involution, the [existing nonlinear parity theorem](FORMAL_INVOLUTION_TO_KERR_CHAIN_2026-09-12.md)
sets its first derivative in every odd direction to zero at a fixed state.
That is a conditional linear selection rule; it permits paired odd
excitations and does not by itself give a physical mass or stability bound.

There is no preferred direction of circulation in this finite construction:
\(\rho_1Q\rho_1=Q^{-1}\). The product \(Q\) fixes a four-dimensional
subspace, so it does not select a unique physical [111] axis. A future-pointing
clock or a three-spin assignment would require additional dynamics and a
specified field map. The golden angle follows already from the order-five
dihedral subgroup; the E8 calculation establishes its compatible embedding
in the full root lattice rather than making fivefold geometry unique to E8.

This construction shares the algebraic idea that two involutions compose to
a rotation with [the axial clock receipt](AXIAL_INVOLUTION_CLOCK_2026-09-12.md).
Its active planes are H4 representation planes. No map from either plane to
the physical [111] spin axis has been established. The central antipode
\(-I_8\) is a negative control: \(Q^k(-I_8)Q^{-k}=-I_8\), so it cannot carry
this moving-mirror orbit.

## 3. What the geometry says about an energy

Let \(P_\pm\) be the orthogonal projectors onto \(V_\pm\). With the **chosen**
Euclidean Frobenius norm, the difference between the two adjacent H4
generators satisfies

\[
\|\rho_1-\rho_2\|_F^2=10,
\qquad
\|P_+(\rho_1-\rho_2)P_+\|_F^2=5-\sqrt5,
\qquad
\|P_-(\rho_1-\rho_2)P_-\|_F^2=5+\sqrt5.
\]

Their larger-to-smaller ratio is \(\varphi^2\). If a frozen identity link is
given the trial energy

\[
E_{12}^{I}=\frac{\kappa}{8}\|\rho_2-\rho_1\|_F^2
=\frac{5\kappa}{4},\qquad \kappa>0,
\]

The calculation can be read directly from the order-five product:
\((\rho_1-\rho_2)^T(\rho_1-\rho_2)=2I-Q-Q^{-1}\). The traces of \(Q\)
on \(V_+\) and \(V_-\) are \(2+\varphi^{-1}\) and \(2-\varphi\), which give
the two displayed block distances.

Its two block contributions are \(\kappa(5\mp\sqrt5)/8\). The ratio is an
exact property of this isotropic norm and fold. It is not a predicted physical
energy ratio: a different kinetic metric or unequal block weights changes
it, and \(\kappa\) is not fixed by E8.

There is a decisive link control. The exact E8 automorphism \(T=Q^2\)
satisfies \(\rho_2T=T\rho_1\). Hence the covariant defect
\(\|\rho_2T-T\rho_1\|_F^2\) is zero. A freely adjustable transporter can
erase the mismatch energy. This reproduces the link-selection issue found in
[the triangular-cell receipt](sage/203_inplane_involution_checkerboard.md):
an interaction or boundary constraint must determine the allowed link.
Nothing in the involution equation \(J^2=I\) supplies a physical rate or
positive inertia.

## 4. Continuous evolution and the Kerr obligation

The exact E8 lattice automorphism group is finite. Any continuous path
\(t\mapsto J(t)\) **inside that group** is therefore constant. The five
\(J_k\) are legitimate discrete steps. A continuously rotating mirror such
as \(M(\theta)=R_\theta M_0R_\theta^{-1}\) can instead be a field on the
cells, with E8 determining reference orientations or permitted couplings;
generic intermediate \(\theta\) is not an exact automorphism of the lattice.
The distinction gives a definite choice for the next model, rather than a
frequency derived by algebra alone.

There is a direct metric control. [Myers's even-dimensional metric,
Eq. (11)](https://arxiv.org/html/1111.1903v1) contains a nonzero coefficient
times

\[
\left(dt+\sum_{i=1}^3 a_i\mu_i^2d\phi_i\right)^2.
\]

At fixed nonzero spins, reversing just one azimuth \(\phi_1\mapsto-\phi_1\)
changes the \(dt\,d\phi_1\) coefficient and is not an isometry on a generic
patch. Reversing time and all three azimuths together preserves this square.
Reversing \(a_1\) **and** \(\phi_1\) together also leaves the metric form
unchanged: the other coefficients depend on \(a_1^2\). Myers's ADM mass is
proportional to the metric parameter \(\mu\), so the two isolated spin-sign
orientations have equal mass. Their *relative* orientation can still matter
once an interaction or boundary frame is supplied. The receipt verifies the
three algebraic transformations. By contrast, the half-turn
\(\phi_1\mapsto\phi_1+\pi\) is an
ordinary azimuthal isometry; it acts as \(-I_2\) on that physical spin plane
and stays unchanged under in-plane conjugation. Matching the two negative
eigenvalues of \(\rho_1\) to that plane would give a static half-turn, not the
moving two-dimensional reflection of receipt 203. The H4 block mirrors are
therefore an exact **candidate internal representation**, not an identified
isometry of the rotating cell.

The E8 root lattice is eight-dimensional and Euclidean. An eight-dimensional
Myers-Perry spacetime is Lorentzian and has seven spatial directions. A
physical identification therefore requires an explicit map from the folded
E8 state to a metric or matter perturbation of a specified Myers-Perry
solution. One must calculate how that perturbation changes its three spin
charges, what action gives its kinetic and link terms, and how the evolution
parameter relates to proper time. The existing
[formal involution-to-Kerr chain](FORMAL_INVOLUTION_TO_KERR_CHAIN_2026-09-12.md)
states the further equivariance and continuum obligations. None is discharged
by this finite root calculation.

## 5. Prior-paper comparison

The newest relevant file in `Refs/_inbox` by modification time is
[Fring and Smith, *PT invariant complex E8 root spaces*](../Refs/_inbox/1010.2218v1.pdf),
an arXiv paper dated 11 October 2010. Its §§2–3 factor Weyl elements into
commuting-reflection products \(\tilde\sigma_-\tilde\sigma_+\), each an
involution. Equations (2.5)–(2.6) then impose an **antilinear** complex
deformation. Their concrete order-eight construction has a reduced
64-root complex space and is proposed for Calogero and Toda models. This is
direct precedent for involuting E8 through Weyl factors. The calculation
here retains the real 240-root lattice and tests the H4 fold and a cell-link
defect. Neither calculation supplies a Myers-Perry field map. We make no
novelty claim for the group-theoretic mirror itself.

## 6. The existing Hartnoll orbit, chemical-potential and Heegner carrier

The physical and arithmetic carrier relevant to Tom's proposal is already
developed elsewhere in the thesis. [Chapter 5 §5.5.5](../05_brandt_hamiltonian/chapter.md)
and [the September derivation audit](../DERIVATION_FROM_HARTNOLL_PRIMON_2026-09-07.md)
distinguish two determinants. For the level-167 directed Brandt flip graph,
the prime directed-orbit identity is

\[
\frac1{\det(I-uB_2(167))}
=\prod_{[C]\,\mathrm{primitive\ directed}}(1-u^{|C|})^{-1}.
\]

The saved orbit receipt [170](../11_qm_brandt_arithmetic/sage/170_euler_product_over_prime_flip_orbits.sage)
counts \(4,23,10,57,56,294,348,\ldots\) prime directed flip-orbits
at lengths \(1,\ldots,7\). The **quadratic** Hecke pencil
\(\det(I-tB+2t^2I)\) instead factors into charged-pair local Euler
polynomials. The later Chapter 5 precision note corrects an older
identification of that pencil with a non-backtracking orbit product:
its required undirected Bass prefactor is unavailable for the directed
level-167 multigraph. This distinction is load-bearing here.

The existing [icosian E8--CM--Hartnoll bridge](../E8_CM_BPS_HARTNOLL_BRIDGE_2026-09-06.md)
already constructs an integral E8 element \(\alpha\) of **reduced** norm
two (E8 lattice squared norm four) and trace \(a=\varphi^{-1}\) with

\[
\operatorname{Nrd}(1-t\alpha)=1-at+2t^2.
\]

Its two real embeddings give the golden Hecke traces
\(a_+=\varphi^{-1}\) and \(a_-=-\varphi\). At the place two these define
\(a_\sigma=2\sqrt2\cos\theta_\sigma\), the two charged-pair phases in
Hartnoll--Yang's local-factor language. [Receipt 137](../notes/Turok%20Correspondance/notebooks/137_chemical_potentials_and_heights.sage)
computes the phases at both real places. Hartnoll--Yang use their
\(\theta_p\) as imaginary chemical-potential data for a charged oscillator
pair; the thesis applies the same local polynomial to its **weight-two**
Hecke states. Their original billiard states are **weight-zero** Maaß
forms, so the agreement is an exact local-factor construction and a
physical comparison, not equality of the two state spaces.

[The Turok letter's §9](../notes/Turok%20Correspondance/8_letter_to_send.md)
then uses quadratic characters and Heegner points. At unramified \(q\),
\(\chi_D(q)=-1\) sends \(a_q\mapsto-a_q\), equivalently
\(\theta_q\mapsto\pi-\theta_q\). The split/inert condition at 167
separates discriminants eligible for Heegner heights from those reducing
to supersingular cells. Gross--Zagier and the saved calculations give
height ratios \(\varphi^{\pm2}\) at selected discriminants. That
\(\varphi^2\) belongs to the twisted-central-value height comparison;
the \(\varphi^2\) mirror-distance ratio of §3 is a separate exact identity.

The mirror's action on the icosian carrier is computed in §7. The
present receipt includes a small exact obstruction: the Galois exchange of
the golden traces is

\[
a_+=\varphi^{-1}\longmapsto a_-=-\varphi=-1-a_+,
\]

whereas a quadratic twist at an unramified prime with
\(\chi_D(q)=-1\) gives \(a_+\mapsto-a_+\).
These operations are different. The icosian bridge's FKN star operation
also differs from our Weyl mirror: the star preserves the additive E8
lattice but moves half of its norm-two roots to norm-four vectors;
\(\rho_1\) is an isometry that permutes all 240 norm-two roots. The
existing [chemical-source review](../CHEMICAL_POTENTIAL_FRAMEWORK_REVIEW_2026-09-06.md)
additionally proves that literal sources confined to the special CM
vertices have zero coupling to the golden projector. Any proposed mirror
action on Heegner heights or Hartnoll phases therefore needs an explicit
nonlocal source or inter-space intertwiner; matching order two and golden
numbers does not supply one.

There is also a fixed-graph obstruction. If the E8 mirror descended merely
to a permutation \(P\) of the level-167 graph preserving its adjacency,
then \(PB=BP\). It could relabel primitive directed orbits, but
\(\operatorname{tr}B^k\), their counts, and the characteristic polynomial
would stay unchanged. Since \(a_+\ne a_-\), such a commuting permutation
cannot exchange the two golden Hecke eigenlines or implement a nontrivial
chemical-potential twist on the same operator. A genuine action on those
variables must instead specify a semilinear place exchange, a character
insertion, or a map between the corresponding twisted Hecke systems.

## 7. Direct action on the existing icosian golden orbits

[Receipt 215](sage/215_e8_mirror_on_icosian_hartnoll.sage) transports the
four Bourbaki-paired mirrors into the FKN icosian simple-root basis by the
unique exact Cartan-graph isomorphism. It independently rebuilds all 240
E8 roots, the 2,160 squared-norm-four vectors, the 600 vectors of reduced
norm two, and the two 60-element golden trace/norm classes. This tests
the actual carrier constructed in the earlier icosian bridge, rather than
a field assigned independently to 240 root labels.

The first three paired mirrors are \(F=\mathbb Q(\sqrt5)\)-linear
**quaternion anti-automorphisms**: they fix 1, reverse the order of
multiplication, and preserve reduced trace and norm. They therefore
permute every vector in each 60-element golden class while leaving its
local Euler factor and Hartnoll chemical-potential phase unchanged.
Their product \(Q=\rho_1\rho_2\) is a quaternion automorphism of order
five. The five right-unit classes among the 600 reduced-norm-two
vectors are permuted in one five-cycle. At **each** golden real place,
the 60 trace-selected elements split into twelve \(Q\)-orbits of length
five; every such orbit contains exactly one element from each right-unit
class. This is an exact structural connection between the H4 mirror
pair and the icosian five-class arithmetic.

Its physical scope is specific. These are icosian element orbits, not the
prime directed cycles of \(B_2(167)\), and the five-class inert-prime-two
base change has local valency five rather than the original rational
Brandt graph's valency three. Since \(Q\) fixes reduced trace and norm,
it fixes \(a_\pm\), \(\theta_\pm\), and their local charged-pair factors.
Thus the fivefold orbit is an internal degeneracy at a fixed chemical
potential; it is not yet an energy or a Heegner-height step.

The fourth mirror behaves differently. It preserves the E8 squared norm
and reduced norm of the golden 60 but distributes their reduced traces
over eight values. Only five images retain \(a_+\); none acquires
\(a_-\), and only the original \(a_+\) among those eight traces belongs
to the fixed level-167 Brandt spectrum. It therefore does not implement
a complete Galois place exchange or quadratic-twist phase operation on
the same Hecke module. The [JSON receipt](sage/_out/215_e8_mirror_on_icosian_hartnoll.json)
records the exact orbit permutation and trace distribution.

The finite continuation over the thesis's golden levels and their
\(q\le P\) shell teeth is recorded in the
[P,Q shell sweep](E8_GOLDEN_PQ_SHELL_SWEEP_2026-09-19.md).

## Reproduce

From the repository root:

```sh
DOT_SAGE=/private/tmp/e8_h4_sage sage -python thesis_final/04_substrate/sage/214_e8_h4_involution_mirror.sage
DOT_SAGE=/private/tmp/e8_h4_sage sage -python thesis_final/04_substrate/sage/215_e8_mirror_on_icosian_hartnoll.sage
```

Both scripts assert their exact identities and write hashes of controlling
sources to their JSON receipts. The existing fold notebook, Chapter 4,
and triangular-cell model are unchanged by these tests.
