# Rigorous Sage tests of chemical-potential sources

**175 checks passed using fresh Brandt matrices, exact rational arithmetic, symbolic source parameters, and certified intervals.** This tests the joint-source ensemble specified in the earlier review and goes further by classifying every vertex source and every existing non-loop edge source at level 167. The physical ensemble choice remains identification-grade; the finite identities and counterexamples below are exact computational results with the algebraic implications stated explicitly.

**Relation to gravity:** no Ricci flow is run here. The chemical-potential ensemble supplies the response calculations. The edge Hamiltonian deformations are additional specified probes; their parameter t is a static source strength, not flow time. Deriving those deformations from a chemical-potential action, or recovering the framework's Ricci evolution from that action, remains a separate task.

The subsequent [Ricci/chemical-potential calculation](</Users/tbids/Projects/New Physics/thesis_final/CHEMICAL_POTENTIAL_RICCI_RELATIONSHIP_2026-09-06.md>) runs the actual flow and derives its step-equilibration principle and phase evolution. It also establishes that the symmetric Ricci update preserves the golden sector, a constraint that the individually specified edge probes below need not satisfy.

[Executable Sage suite](</Users/tbids/Projects/New Physics/thesis_final/experiments/sage/chemical_sources_rigorous.sage>) · [Exact and interval results](</Users/tbids/Projects/New Physics/thesis_final/experiments/sage/_out/chemical_sources_rigorous.json>) · [Run log](</Users/tbids/Projects/New Physics/thesis_final/experiments/sage/_out/chemical_sources_rigorous.log>) · [Complete edge table](</Users/tbids/Projects/New Physics/thesis_final/experiments/sage/_out/chemical_sources_rigorous_edges.csv>).

**What was tested**

The operator calculation covers levels **167, 197, 263, 349**, with **173, 181, 383** as controls, and Hecke primes **2, 3, 5, 7**. At each level it uses both the full module and the cuspidal projector, at fugacities 0, 1/100, and 1/10. These are diagnostic source values; no measured coupling, mass, mixing angle, or particle digit is an input.

For the defined ensemble

\[
\mathcal Z_P(\mathbf u)=\frac1{\operatorname{Tr}P}
\operatorname{Tr}\left[P\prod_q(I-u_qT_q+q u_q^2I)^{-1}\right],
\]

the suite computes the **entire 4×4 Hessian**, including the diagonal terms missing from a bare covariance formula. An independent calculation expands the defining inverses as formal source series, multiplies the series, expands log Z, and extracts mixed derivatives by polarization. The two calculations agree exactly in rational arithmetic in all 42 level/source/sector cases.

It also verifies the positive convergence domain directly: every local denominator is strictly diagonally dominant with positive diagonal, and the common positive monodromy pairing symmetrizes it. Every one of the 15 nonempty principal minors of each 4×4 score-covariance matrix is nonnegative. That positivity concerns the score covariance; the full Hessian contains additional local second derivatives and should not be identified with that covariance alone.

**1. The proposed equal cross responses fail exactly**

The original raw trace identity survives:

\[
\operatorname{Tr}(T_2T_7)=\operatorname{Tr}(T_3T_5)=22.
\]

For this ensemble, connected responses at zero fugacity are

\[
\chi_{qr}=\frac{\operatorname{Tr}(PT_qT_r)}{h_P}
-\frac{\operatorname{Tr}(PT_q)\operatorname{Tr}(PT_r)}{h_P^2}.
\]

| Exact result at level 167 | Full module | Cuspidal module |
|---|---:|---:|
| chi(2,7)−chi(3,5) | −8/225 | −1/98 |
| chi(2,3) | 4/25 | −57/98 |

Thus equality of the raw traces does not force equality of the connected responses. The photon changes the sign of the EM/strong response. These are exact counterexamples to those extensions **within the stated ensemble**, not counterexamples to the original trace identities or a universal conclusion about every possible physical ensemble.

The mixture retains the same eigenform across primes. Multiplying independent gases over all forms instead gives an additive log partition function and zero cross-prime source derivatives. Choosing which construction represents the physical system remains necessary.

**2. Arithmetic angles were independently checked against oscillator sums with certified tails**

The suite constructs the joint eigenvalues algebraically: it solves Tq=fq(B2) over the rationals, verifies those matrix identities, and evaluates the polynomials on isolated real algebraic roots of the characteristic polynomial. It checks a²<4q on every selected cuspidal eigenvalue. No floating-point sorting is used to pair eigenvalues across primes.

For beta=1,2, the quantities cos theta=a/(2sqrt q), sin theta=sqrt(1−cos² theta), and r=q^(−beta) are enclosed using Sage's real and complex interval fields. The angle convention is theta in [0,pi]. The closed Euler-factor derivatives are compared with an independent finite sum over the two charged oscillators.

For x=r exp(i theta), write A_M=sum from k=0 to M of x^k and N_M=sum k x^k. The local partition function and first phase derivative are |A|² and 2 Re(i N conjugate(A)). The omitted tails satisfy

\[
T_0=\frac{r^{M+1}}{1-r},\qquad
T_1=\frac{r^{M+1}[(M+1)-Mr]}{(1-r)^2}.
\]

The error bounds inserted into the interval calculation are

\[
E_Z\le\frac{2T_0}{1-r}+T_0^2,\qquad
E_{Z'}\le2\left[\frac{T_1}{1-r}+\frac{rT_0}{(1-r)^2}+T_0T_1\right].
\]

These follow by expanding the products and bounding the finite sums by 1/(1−r) and r/(1−r)². The enlarged local intervals are propagated through all products, sums, and divisions defining the mixed Hessian. The partition denominator remains bounded away from zero at these evaluation points.

Both runs pass: **160 bits with M=140**, and **256 bits with M=220**. At 256 bits the largest final oscillator-Hessian interval width is less than **1.13×10^−63**. In particular, at beta=1 the intervals certify

\[
\chi^{\eta}_{2,7}=-0.007333000292036469\ldots<0,
\qquad
\chi^{\eta}_{3,5}=+0.003497305637420433\ldots>0.
\]

These are enclosures with truncation and rounding accounted for, rather than agreement between two displayed decimal approximations. They are source-convention-dependent responses of the specified mixture, not measured force couplings.

**3. Corner sources have a complete finite-dimensional obstruction**

The golden projector Pg was constructed in two independent ways: a Bezout polynomial in B, and the metric-orthogonal projector onto ker(B²+B−I). They agree exactly. The metric is D^(−1), with BD=DB^T.

Sage scans all 15 vertices. Only **4, 6, 7, 8** have nonzero golden support. A vector at any of these four vertices generates a 15-dimensional Krylov space under repeated application of B. Every other vertex generates a 13-dimensional space.

For the three special cells {0,11,12}, the combined space

\[
\operatorname{span}\{B^k e_v:0\le k\le14,\ v\in\{0,11,12\}\}
\]

has rank exactly 13 and is annihilated by Pg. Cayley–Hamilton closes the statement for all k, not just the tested range. The exact polynomial representations of the four Hecke operators show why adding those propagators does not help.

All nine matrix units supported inside this three-cell block satisfy Pg Eij=Eij Pg=0. Therefore **any source confined to that block, with arbitrary coefficients, leaves the golden block invariant and unchanged**. Multiplication on either side by any polynomial in the commuting Hecke operators preserves this obstruction. The finite checks establish the premises; linearity, commutation, and Cayley–Hamilton give the all-coefficient and all-power statements.

This is stronger than testing a few source strengths. It rules out a complete class of literal corner-local implementations. The modular-character rows already in Chapter 6 are not automatically these vertex operators.

**4. Existing edge sources supply a constructive alternative**

For an existing edge (i,j), let v=e_i−e_j and define

\[
L_{ij}=Dvv^T,\qquad H_t=3I-B+tL_{ij},\qquad B_t=B-tL_{ij}.
\]

These are explicit reversible edge deformations. Exact arithmetic verifies

\[
L_{ij}P_\gamma=P_\gamma L_{ij}=0,\qquad
D^{-1}L_{ij}=vv^T\succeq0.
\]

Thus the photon is unchanged and positive t adds a positive semidefinite term to the Laplacian in the correct metric. The undeformed Laplacian is already positive: it is the sum of these edge forms with nonnegative coefficients B_ij/D_ii. This is a Hamiltonian deformation, rather than merely an imaginary chemical potential for a conserved charge. It need not retain the Hecke relations or Deligne bounds of the original arithmetic operator.

The scan is exhaustive over the graph's **19 undirected non-loop edges**:

| Source class | Number | Exact behavior |
|---|---:|---|
| Golden-blind edges | 10 | Annihilate the golden sector. |
| Edge (7,8) | 1 | Changes the golden block only; preserves the photon and wild block. |
| Golden/wild mixing edges | 8 | Couple the two sectors while preserving the photon. |

The eight mixing edges are **(3,4), (3,6), (4,5), (4,8), (5,6), (6,7), (7,13), (8,13)**. At the fixed diagnostic strength t=1/10, each makes the Krylov space generated from the time corner e0 have rank **15**. The other eleven edge sources leave that rank at 13. The full source table is saved; these ranks are exact rational computations.

The symmetry cost is explicit. The sheet-swap operator U=I−2Pg is verified to be an involutive permutation with trace 11. Every one of the eight mixing edges has [U,Lij] nonzero. The other eleven commute with U. More generally, a source commuting with U cannot mix its odd golden space with its even wild space. A physical use of these mixing sources must explain that grading change; it is not licensed merely by a numerical match.

**5. One exact source family preserves the entire complementary spectrum**

For edge (7,8), Sage verifies the polynomial identity with an indeterminate t:

\[
\boxed{\det(xI-B_t)=(x-3)Q_{12}(x)\,[x^2+(1+2t)x-1].}
\]

The two golden eigenvalues are therefore

\[
\lambda_\pm(t)=\frac{-(1+2t)\pm\sqrt{(1+2t)^2+4}}2.
\]

Their product remains −1, while the photon and all twelve wild eigenvalues stay fixed. This is an exact, controllable way to deform the golden pair on an edge already singled out by the framework. It does not create corner-to-golden access: the sector remains isolated from the corner-generated space. The mixing edges above address that separate requirement.

The general rank-one determinant law was checked symbolically for (0,1), (2,11), and (7,8). The underlying reduction is the existing matrix determinant lemma in Mathlib's [SchurComplement.lean](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/.lake/packages/mathlib/Mathlib/LinearAlgebra/Matrix/SchurComplement.lean:419>), found after searching SpherePacking, Mathlib, ClassicalRH, RiemannHypothesis, and PrimeNumberTheoremAnd. No additional Lean certification is claimed.

**Interpretation and remaining target**

The finite source mechanisms are now explicit: conserved Hecke/phase sources change ensemble weights; corner-local sources remain blind to the golden sector; a particular reversible edge changes only the golden spectrum; eight other edge sources permit corner access by changing the sheet-swap grading. These distinctions constrain how a chemical-potential model can be applied across Chapters 4–10.

A derivation of the particle RHS values or physical mixing angles still requires a rule selecting the physical source, its strength, and its representation. The tests provide exact mechanisms and obstructions for that rule. They do not infer it by choosing the deformation that best fits the known particle numbers.

Run from the project root:

```sh
DOT_SAGE=/private/tmp/newphysics-chemical-sage sage thesis_final/experiments/sage/chemical_sources_rigorous.sage
```
