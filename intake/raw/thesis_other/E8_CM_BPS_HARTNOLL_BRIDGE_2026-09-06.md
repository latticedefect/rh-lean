# E₈ packing, CM attractors and Hartnoll phases: tested connections

2026-09-06. This follows the chemical-potential/Ricci investigation and the user's correction: **15 counts supersingular elliptic curves at 167; the packing ranks are 8, 16 and 24.** Three Sol agents independently investigated and ran Sage tests on the packing cascade, CM/BPS potentials, and quaternionic base change. The coordinating computation explicitly enumerated the icosian E₈ shells and constructed integral lattice operators.

**Result:** the connection is stronger than a correspondence of numbers. The golden local Euler polynomial has an explicit realization by multiplication in the icosian E₈ lattice. Its full quartic CM integer ring embeds there. The rational E₈ charge forms associated with its two golden conjugates have discriminants −7 and −8, which reduce to two already identified supersingular cells. Separately, the level-167 quaternion algebra becomes the icosian ambient algebra after extension to ℚ(√5). These are exact arithmetic connections. Identifying their dynamics with a supergravity attractor or Hartnoll's Wheeler–DeWitt states remains a physical identification.

## 1. An explicit golden element inside E₈

Use the quaternion algebra \(H=(-1,-1)_F\), where
\(F=\mathbb Q(\sqrt5)\), \(\varphi=(1+\sqrt5)/2\), and \(a=\varphi-1\).
In the FKN icosian realization, take

\[
\boxed{\alpha=\frac{a+i-\varphi j-2k}{2}.}
\]

In the eight simple roots displayed in FKN (5.69), its **integer coordinates** are

\[
(1,0,0,0,1,1,0,0).
\]

Sage verifies exactly

\[
\operatorname{Trd}(\alpha)=a,\qquad
\operatorname{Nrd}(\alpha)=2,\qquad
\alpha^2-a\alpha+2=0,\qquad a^2+a-1=0.
\]

Thus its reduced norm gives the already established golden local factor:

\[
\operatorname{Nrd}(1-u\alpha)=1-au+2u^2.
\]

**[Computation-grade, exact, with the norm identity theorem-grade.]** The script does not infer membership from that polynomial. It constructs the E₈ Gram matrix, checks integrality and closure of the icosian lattice, generates all 240 roots by reflections, and generates all 2,160 norm-four vectors as sums of orthogonal roots. An independent quadratic-form enumeration checks both shell counts. Exactly **60** norm-four elements have the required reduced trace and norm. They form one conjugacy orbit under the 120 norm-one units. The other golden trace \(-\varphi\) also occurs 60 times.

### The actual rank-eight operator

Let \(L_\alpha\) be left multiplication by \(\alpha\), and \(S\) multiplication by \(a\), expressed in the E₈ lattice basis. All entries are integers. With row-coordinate matrices and Gram matrix \(C\), Sage verifies

\[
L_\alpha C L_\alpha^t=2C,\quad
L_\alpha+L_{\bar\alpha}=S,\quad
L_\alpha L_{\bar\alpha}=2I,\quad
S^2+S-I=0.
\]

Consequently

\[
\chi_S(x)=(x^2+x-1)^4,
\qquad
\chi_{L_\alpha}(x)=(x^4+x^3+3x^2+2x+4)^2.
\]

Multiplication by \(\alpha\) is a similarity of the E₈ packing with length factor \(\sqrt2\). Its image has index 16 and Smith invariants
\((1,1,1,1,2,2,2,2)\). This is a concrete lattice operator realizing the golden spectral arithmetic; its multiplicities follow from the rank-eight quaternion representation. It is not a claim that these eight lattice coordinates are the fifteen curve classes.

### The CM field is quartic

\[
K=\mathbb Q(\alpha),\qquad
f_\alpha(x)=x^4+x^3+3x^2+2x+4.
\]

Sage verifies irreducibility, signature \((0,2)\), the CM property, and field discriminant
\(1025=5^2\cdot41\). More strongly,

\[
\mathcal O_K=\mathbb Z[\varphi,\alpha]
\]

has integral basis \(1,\varphi,\alpha,\varphi\alpha\): its trace-Gram determinant equals 1025. The power basis \(\mathbb Z[\alpha]\) has index two. Hence the explicit icosian realization embeds the **full CM integer ring**, not just a root of a polynomial. This is an optimal CM-order embedding into the containing integral order. **[Computation-grade, exact algebraic certificate.]**

The quartic polynomial and norm identity \(N_{F/\mathbb Q}(7+a)=41\) were already present in Chapter 5 §5.3.9 and RH Sage receipt 68. The additional result here is the explicit integral icosian realization, shell enumeration, full integer-ring embedding, and lattice multiplication operators.

## 2. The same elements give the −7 and −8 CM charge forms

FKN's E₈ bilinear form takes the rational coefficient in

\[
v\bar w+w\bar v=x+\varphi y,\qquad (v,w)_{E_8}=x.
\]

For the actual vectors \((1,\alpha)\), its Gram matrix is

\[
G_7=\begin{pmatrix}2&-1\\-1&4\end{pmatrix},\qquad \det G_7=7.
\]

Apply FKN's involution \(*\), using the **nontrivial field automorphism** \(\sqrt5\mapsto-\sqrt5\). The pair \((1,\alpha^*)\) has

\[
G_8=\begin{pmatrix}2&0\\0&4\end{pmatrix},\qquad \det G_8=8.
\]

These are the positive charge forms with signed CM discriminants \(-7\) and \(-8\). Their CM elliptic curves have

\[
j_{-7}=-3375\equiv132\pmod{167},\qquad
j_{-8}=8000\equiv151\pmod{167}.
\]

Both reductions are supersingular, checked directly over \(\mathbb F_{167^2}\). In the existing exact-map Ricci receipts, the −7 cell is shed and the −8 cell survives. **[Exact arithmetic here; computation-grade comparison with the saved flow.]**

This supplies a specific bridge from the golden icosian element to two CM cells. It does **not** embed the imaginary quadratic fields into the quartic CM field: the passage to \(G_7,G_8\) uses a projection of the norm form, not a field homomorphism. Nor does it turn either local CM vertex projector into the golden spectral projector; the earlier zero-coupling result for those projectors remains intact.

The first shells also organize the other corners. For a fixed E₈ root \(p\), exact enumeration gives:

| Norm of the second vector | Negative Gram discriminants | Counts for fixed \(p\) |
|---:|---|---|
| 2 | −3, −4 | 112, 126 |
| 4 | −4, −7, −8 | 252, 1152, 756 |

Dependent pairs are omitted. The first shell supplies the two enhanced-automorphism CM corners; the next supplies the −7/−8 distinction. These are representation counts, not black-hole degeneracies after a duality quotient.

**A correction to old notebook 84:** \(*\) preserves the full additive E₈ lattice, but not its metric. All 240 root images remain lattice vectors: 120 stay at squared norm two and 120 move to squared norm four. “Outside the lattice” should read “outside the 240-root set.” The new receipt explicitly computes the integral involution matrix. Sage's complex `.conjugate()` on a real number field must not be substituted for its nontrivial Galois automorphism.

## 3. Why the level-167 quaternion algebra reaches the icosians

Let \(B=B_{167,\infty}\). Since 167 is inert in \(F=\mathbb Q(\sqrt5)\), extending scalars doubles its finite local Brauer invariant and makes it zero. Both real places remain ramified. Therefore

\[
\boxed{B_{167,\infty}\otimes_{\mathbb Q}F\cong(-1,-1)_F.}
\]

**[Theorem-grade by local-invariant classification; exact Sage verification.]** This identifies the ambient algebra behind the fifteen classes with the icosian algebra after a specified scalar extension.

The integral level is not erased. The scalar-extended rational maximal order has reduced discriminant ideal \((167)\); the icosian maximal order has unit discriminant. Under containment in a maximal order, the forced index ideal is \((167)\), of absolute norm \(167^2=27889\). The receipt verifies the order bases, their multiplication closure and trace discriminants. An explicit containment/conjugacy to the selected icosian order is not supplied by the discriminant calculation alone.

There is a local normalization change too. Since 2 is inert, \(N_F((2))=4\); the corresponding local tree has five neighbors. Independently, our icosian enumeration finds **600 norm-two elements split into five right-unit orbits of 120**. Each orbit contains twelve of the sixty golden elements. This verifies the finite ideal-counting structure that can replace ambiguous ordering of quaternionic prime factors.

For cyclic base change, the Satake roots are squared. If the rational local coefficient is \(a\), then

\[
A_{(2)}=a^2-4=-3-a,\qquad A_{(2)}^2+5A_{(2)}+5=0.
\]

With \(a/\sqrt2=2\cos\theta\),

\[
\frac{A_{(2)}}2=2\cos(2\theta).
\]

The angle doubles, modulo the phase/sign convention, while \(\mathbb Q(\alpha^2)=\mathbb Q(\alpha)\). This distinguishes the original three-valent Brandt local factor from its five-valent base-change setting. An individual quaternion's reduced trace is not automatically an eigenvalue of the latter Hecke operator.

## 4. The chemical potential and the BPS potential really share a phase coordinate

Hartnoll–Yang factor the normalized Euler polynomial into two oscillator factors with phases \(e^{\pm i\theta}\). At inverse temperature \(\beta\), the corresponding convention is \(\mu_\pm=\pm i\theta/\beta\). For our explicitly realized local factor, each real place of \(F\) gives

\[
\alpha_\sigma=\frac{a_\sigma+i\sqrt{8-a_\sigma^2}}2
=\sqrt2e^{i\theta_\sigma}.
\]

Thus the lattice operator realizes precisely the algebraic phases used in that local-factor construction. The field/order identities are exact; two independent 200-bit evaluations verify the phase identity. It does not establish equality of the weight-two Brandt eigenform and a weight-zero billiard Maaß state. [Hartnoll–Yang](https://arxiv.org/abs/2502.02661).

For a fixed positive binary charge form, the agent derived and tested the upper-half-plane potential

\[
V(x,y)=\frac{x^2+y^2-Ax+q}{y},\qquad
\dot z=-\operatorname{grad}_{\mathbb H}V.
\]

Its critical point is \((A+i\sqrt{4q-A^2})/2\), the CM point when the charge coefficients are integral. Its Hessian is positive, and

\[
x\dot x+y\dot y=-y(x^2+y^2-q).
\]

Therefore the circle \(|z|^2=q\) is invariant. On that circle,

\[
\boxed{\dot\theta=\lambda-A,\qquad
\dot\lambda=-\sqrt{4q-\lambda^2}(\lambda-A),\quad
\lambda=2\sqrt q\cos\theta.}
\]

**[Theorem-grade algebra for this specified potential.]** This is a direct relationship between an attractor potential and the chemical-potential phase. Five integral CM examples have exact positive-Hessian checks. Three numerical integrations from different initial moduli converge to the predicted attractor, with potential nonincrease checked to \(10^{-12}\).

It also gives a falsifiable Ricci test. The saved negative golden eigenvalue initially decreases from \(-\varphi\), but at flow time 30 reaches \(-1.313778748\), above its starting value. The sampled turnaround, corroborated by the prior step-size comparison, is incompatible with this autonomous **fixed-charge, single-phase** law under positive time rescaling. It is not a certified ODE enclosure and does not rule out a coupled-moduli attractor model. It rules against identifying the two flows simply because they have attractors.

Moore's CM/BPS theorem applies to specified supersymmetric compactifications and primitive charge data. An extremal rotating eight-dimensional Myers–Perry cell is not made supersymmetric by an entropy match. In particular, matching its entropy at \(J=5\) gives \(D=-20\), whose CM reductions are ordinary at 167. This is consistent with the write-up's existing split Heegner sector, rather than a new supersingular cell. [Moore](https://arxiv.org/abs/hep-th/9807087).

## 5. How the 8/16/24 packing assumption enters

The independent packing agent reran the existing golden-fold tests and checked the lattice branches:

| Packing rank | Verified construction | What carries forward |
|---:|---|---|
| 8 | E₈; 240 roots | Integral golden multiplication and the explicit CM embedding above |
| 16 | E₈⊕E₈; 480 roots | Two copies of the golden lattice operator |
| 24 | E₈³ versus Leech | Different lattices, related by \(\Theta_{\rm Leech}=E_4^3-720\Delta\) |

**[Theorem-grade lattice identities with exact finite checks.]** The 4,320 contact count belongs to the Barnes–Wall/laminated rank-16 branch, not E₈⊕E₈ or D₁₆⁺. At rank 24, E₈³ has 720 roots and Leech has none; the cusp correction changes the next coefficient from 179280 to 196560. This theta identity is not itself a deformation or an inclusion of lattices.

For the existing Coxeter construction, the golden operator is integral and unimodular in the E₈ lattice basis; it survives on E₈⊕E₈. The tested D₁₆ construction has an extra eigenvalue 2. This supports the chosen E₈ stacking construction, without proving that no alternative golden action can exist on D₁₆⁺.

## 6. What this contributes to Hartnoll and Turok

De Clerck–Hartnoll–Yang identify quaternionic seven-dimensional billiards as a further target and noncommutative factorization as a difficulty. The tested contributions here are the ambient-algebra base change, explicit integral CM elements, their lattice operators, and the five ideal classes in the norm-two shell. These provide concrete arithmetic input for a candidate Hecke construction. [Their discussion](https://arxiv.org/html/2507.08788v1#S6).

The FKN icosian realization supplies the relation to E₈, but its projected inner product does not automatically carry their quaternionic Weyl-matrix theorem over to E₈; they explicitly warn about this in §5.9. Nor does the seven-dimensional gravity billiard identify its spacetime dimension with the rank-eight Euclidean packing. [FKN](https://arxiv.org/abs/0805.3018).

For the Turok write-up, the new statement is narrower and more concrete than “the cells are attractors”: **the golden Euler element inside the assumed E₈ packing produces, through the specified rational norm projection, the −7 and −8 CM charge planes already distinguished by the level-167 flow.** The two enhanced CM corners occur in the first root shell. These relations make the charge-to-cell proposal testable rather than leaving it at a class-number resemblance.

**[Identification-grade research direction.]** A complete physical bridge still needs the level-167 order correspondence to act on the chosen packing/charge data, and a transfer to the actual billiard wavefunctions. The arithmetic and dynamical tests above locate those requirements; they do not derive Turok's boundary condition or nonlinear gravity from packing optimality.

## Receipts and reproducibility

- [Coordinating Sage script](</Users/tbids/Projects/New Physics/thesis_final/experiments/sage/icosian_cm_chemical_bridge.sage>): **46 checks passed**, comprising 44 exact algebraic/enumerative checks and two 200-bit phase checks. [JSON, with witness coordinates and matrices](</Users/tbids/Projects/New Physics/thesis_final/experiments/sage/_out/icosian_cm_chemical_bridge.json>).
- [Packing agent's 19-check script](</Users/tbids/Projects/New Physics/thesis_final/experiments/sage/packing_cascade_theta_bridge.sage>) and [analysis](</Users/tbids/Projects/New Physics/thesis_final/notes/packing_cascade_bridge_2026-09-06.md>); canonical receipts 72/73 also rerun.
- [CM/BPS symbolic and numerical script](</Users/tbids/Projects/New Physics/thesis_final/experiments/sage/cm_bps_attractor_potential_2026_09_06.sage>) and [source/model audit](</Users/tbids/Projects/New Physics/thesis_final/notes/cm_bps_source_bridge_2026-09-06.md>).
- [Quaternion base-change/order script](</Users/tbids/Projects/New Physics/thesis_final/notes/Turok Correspondance/notebooks/136_icosian_basechange_167.sage>): **81 exact assertions passed**, and [source/transfer audit](</Users/tbids/Projects/New Physics/thesis_final/notes/hartnoll_turok_packing_bridge_2026-09-06.md>).

All new computations use SageMath 10.7. The Ricci comparison reuses the earlier every-step-curvature trajectories rather than the superseded 50-step approximation. No new Lean certificate or complete physical theory is claimed.

The initial corpus search swept SpherePacking, its vendored Mathlib, ClassicalRH, RiemannHypothesis, and PrimeNumberTheoremAnd under lattice, quadratic-form, CM, icosian, and discriminant names. This computation stands on `SpherePacking/Dim8/E8/Basic.lean` (read in full: the actual even unimodular lattice), `ClassicalRH/Confluence/DegreeForm.lean` (read in full: the local norm polynomial), canonical Sage 84 (read in full: FKN coordinates), and the existing CM, cascade and local-factor sections named above. The three agent notes record their additional source audits.
