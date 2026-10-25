# Hartnoll–Turok–packing bridge: the missing operator

**Date:** 2026-09-06  
**Scope:** Hartnoll–Yang's prime chemical potentials; De Clerck–Hartnoll–Yang's quaternionic next rung; Feingold–Kleinschmidt–Nicolai's icosian realization; the CM/BPS and `8 → 16 → 24` material in the Turok write-up.  
**Conclusion:** there is a genuine common arithmetic mechanism, and scalar extension makes it unexpectedly concrete: the definite quaternion algebra behind `B₂(167)` becomes the Hamilton quaternion algebra over `ℚ(√5)`, the ambient algebra of the icosians. The missing object is then a **quaternionic/icosian Hecke correspondence acting on charge-lattice or ideal classes**, with a theta lift to modular data. Kneser neighbor operators are its positive-definite lattice shadow. Constructing this operator, and showing that it acts on the odd weight-zero Maaß spectrum of the seven-dimensional billiard, is the decisive physical test.

## 1. Corpus basis and source audit

The required corpus search used the mathematical terms

`E8`, `icosian`, `sphere pack`, `kissing`, `theta series`, `Brandt`, `Maass`, `CM`, `BPS`, `attractor`, `quaternion`, `octonion`, `Leech`, `Barnes-Wall`, `dimension 8`, `dimension 16`, and `dimension 24`

across all five required trees: `SpherePacking/`, the vendored Mathlib location, `ClassicalRH/` (including `Confluence/`), `RiemannHypothesis/`, and `PrimeNumberTheoremAnd/`. (There is no `lean_rh_final/Mathlib/` directory in this checkout; the imports use the package Mathlib.) The present reduction stands on:

- `SpherePacking/Dim8/E8/Basic.lean`: the coordinate and matrix definitions of `E8`, integrality, evenness, unimodularity of the displayed basis, and packing density `π⁴/384`.
- `SpherePacking/Dim8/E8/Packing.lean` and `SpherePacking/Dim8/UpperBound.lean`: the `E8` packing and the dimension-eight upper bound.
- `SpherePacking/Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/Aux.lean` and its Leech construction files: the 24-dimensional shell-to-Leech isometry route and the shell cardinality `196560`.
- `ClassicalRH/BrandtData.lean` and `ClassicalRH/HeckeComposition.lean`: the 15 right-ideal classes at discriminant 167, the explicit `B₂(167)`, and its Hecke multiplication checks.
- `ClassicalRH/KestenMcKay.lean`: the finite regular-graph spectral measure used elsewhere in the project.

The local primary-source transcriptions were read in `Refs/papers/hartnoll2025.md` and `Refs/papers/clerck2025.md`; the relevant existing synthesis was read in §§4c and 5b of `notes/Turok Correspondance/4_writeup_for_turok.md`. Primary web records were checked for [Hartnoll–Yang, arXiv:2502.02661](https://arxiv.org/abs/2502.02661), [De Clerck–Hartnoll–Yang, arXiv:2507.08788](https://arxiv.org/abs/2507.08788), [Feingold–Kleinschmidt–Nicolai, arXiv:0805.3018](https://arxiv.org/abs/0805.3018), and [Moore, *Arithmetic and Attractors*, hep-th/9807087](https://arxiv.org/abs/hep-th/9807087).

## 2. Hartnoll's chemical potentials are Hecke spectral coordinates

For a normalized weight-zero Hecke–Maaß eigenform on the four-dimensional BKL modular billiard, write the prime Hecke eigenvalue as

\[
c_p=2\cos\theta_p.
\]

The local Euler factor is

\[
L_p(s)=\frac{1}{1-c_p p^{-s}+p^{-2s}}
=\frac{1}{(1-e^{i\theta_p}p^{-s})(1-e^{-i\theta_p}p^{-s})}.
\]

It is therefore the partition function of two charged bosonic oscillators of energy `log p`, inverse temperature `s`, and imaginary chemical potentials

\[
\mu_{p,\pm}=\pm\frac{i\theta_p}{s}.
\]

This matters for the proposed bridge: the chemical potentials are not assigned by a packing radius, a root inner product, or a Ricci weight. They are the Satake/Hecke spectral parameters of a chosen automorphic eigenstate. **[Theorem-grade, within Hartnoll–Yang's construction.]**

In the Gaussian and Eisenstein five-dimensional cases the same pattern is indexed by prime elements of `ℤ[i]` or `ℤ[ω]`; rotations add an angular quantum number, and the critical line moves to `Re(s)=1`. De Clerck–Hartnoll–Yang explicitly identify the quaternionic seven-dimensional billiard as the next step and identify noncommutative factorisation as the obstruction. **[Theorem-grade for their constructed `H³` cases; stated research programme for `H⁵`.]**

Hartnoll–Yang's outstanding physical question is larger than factorisation: what microscopic operator produces the prime phases and the zero spectrum, and how are the independent BKL points coupled away from the singular limit? Their many-body CQM is the tensor product of decoupled pointwise states at the UV fixed point; Einstein evolution away from that limit must introduce interactions. Their paper does not supply that interaction Hamiltonian. **[Source statement.]**

## 3. What the icosians genuinely supply

Feingold–Kleinschmidt–Nicolai identify even hyperbolic Weyl groups with generalized modular groups over the normed division algebras. For the rank-six `A₄^{++}` case relevant to pure gravity in seven spacetime dimensions, the arithmetic is quaternionic and uses the icosian ring over

\[
F=\mathbb Q(\sqrt5).
\]

Their construction contains the involution `*` induced by the nontrivial Galois map

\[
\sqrt5\longmapsto-\sqrt5,
\qquad \tau=\frac{1+\sqrt5}{2}\longleftrightarrow
\sigma=\frac{1-\sqrt5}{2},
\]

as an outer automorphism in the matrix realization. Their icosian description of `E₈` uses a `ℚ`-valued bilinear form extracted from the `F`-valued quaternionic norm. In the coordinates already verified by the project's notebook 84, the 240 roots split into 120 elements of quaternion norm `1` and 120 of norm `τ²`. **[Theorem-grade for the FKN construction; computation-grade for the project's explicit enumeration.]**

This is a real bridge to the packing layer:

\[
\text{icosian order over }\mathbb Z[\tau]
\xrightarrow{\text{restriction of scalars / twisted form}}
E_8\subset\mathbb R^8.
\]

It supplies the correct golden field, Galois involution, integral quaternionic order, and the `E₈` charge lattice on precisely the billiard rung De Clerck–Hartnoll–Yang say should come next. It does **not** yet supply odd Maaß forms on `H⁵`, their Hecke eigenvalues, an Euler product, or primon-gas chemical potentials. FKN themselves say their generalized modular groups suggest an extended theory of modular forms; they construct the group/Weyl action, not the required quantum spectral theory. **[Identification-grade bridge; explicit non-identification.]**

### 3.1 Exact base change from the level-167 algebra to the icosian algebra

There is a stronger theorem-grade connection than the shared quaternionic language. Let

\[
B=B_{167,\infty}/\mathbb Q
\]

be the definite quaternion algebra ramified at `167` and the real place, and put `F=ℚ(√5)`. For a place `w|v`, scalar extension multiplies the local Brauer invariant by the local degree:

\[
\operatorname{inv}_w(B\otimes_{\mathbb Q}F)
=[F_w:\mathbb Q_v]\operatorname{inv}_v(B)\pmod1.
\]

The local splitting criterion for a division quaternion algebra is equivalently that an even-degree local extension kills its invariant; see Voight's *Quaternion algebras*, Proposition 13.4.4, summarized on the [Springer chapter page](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_13).

Since `(5/167)=-1`, the prime 167 is inert in `F`, so its local degree is two and

\[
\operatorname{inv}_{(167)}(B_F)=2\cdot\frac12=0\pmod1.
\]

Each of the two real places has local degree one, hence remains ramified. Therefore

\[
\operatorname{Ram}(B_F)=\{\infty_1,\infty_2\}.
\]

The Hamilton algebra `(-1,-1)_F`, in which the icosian maximal order lives, has exactly the same ramification set. Classification of quaternion algebras over number fields therefore gives

\[
\boxed{B_{167,\infty}\otimes_{\mathbb Q}\mathbb Q(\sqrt5)
\;\cong\;(-1,-1)_{\mathbb Q(\sqrt5)}.}
\]

Sage verifies this directly using the presentation `B=(-1,-167)_ℚ`: finite ramification `[167]` before base change, no finite ramification and both real places after base change, identical ramification for `(-1,-1)_F`, and `is_isomorphic=True`. **[Theorem-grade, with exact computation check.]**

This is the genuine algebraic bridge between the level-167 Brandt construction and the icosian/`E₈` rung. Its exact limitation is at the level of orders and automorphic representations: an isomorphism of ambient quaternion algebras does not prove that the scalar extension of the particular maximal/Eichler order used for `B₂(167)` is conjugate to the icosian order, nor does it turn its weight-two representation into a weight-zero `H⁵` Maaß representation. Those are now sharply posed order/transfer questions rather than a vague analogy.

The order calculation makes the first limitation exact. A maximal order in the rational presentation `(-1,-167)_ℚ` has basis

\[
\left\{\frac{1+j}{2},\frac{i+k}{2},j,k\right\}.
\]

After extending this basis over `O_F`, its reduced-trace Gram determinant and determinant ideal are

\[
\det\bigl(\operatorname{trd}(e_re_s)\bigr)=-167^2,
\qquad \mathfrak d_{\mathrm{Gram}}=(167)^2.
\]

Therefore its reduced discriminant ideal is `(167)`, even though the ambient algebra is unramified at every finite place. By contrast, for the explicit icosian `O_F`-basis

\[
1,\quad i,\quad \frac{1+i+j+k}{2},\quad
\frac{-1+(\phi-1)i-\phi j}{2},
\]

the trace-Gram determinant is

\[
-\frac{3+\sqrt5}{2}=-\phi^2,
\]

a unit, so its determinant ideal and reduced discriminant ideal are both trivial. **[Exact computation.]** Hence the prime `167` has not vanished: it has moved from the ramification set of the algebra to the nonmaximality of the scalar-extended order. If that order is placed inside a maximal order, the discriminant-index identity forces

\[
[\mathcal M:\mathcal O_{167}\otimes O_F]=(167),
\qquad N_{F/\mathbb Q}(167)=167^2=27889.
\]

This is precisely the shape expected of level `(167)` in the split local algebra. The determinant and index do not alone prove that the local order is Eichler, or that a containing global maximal order is the particular displayed icosian order. An explicit local conjugacy/intersection-of-two-maximal-orders calculation is still required before using the term “Eichler order of level `(167)`” as a theorem. **[Theorem-grade discriminant/index statement; Eichler classification open.]**

The same base change gives a precise local Hecke prediction at `2`. The prime `2` is inert in `F`, so `N(2)=4`; the unramified local tree has valency

\[
N(2)+1=5,
\]

instead of the rational `T₂` valency `2+1=3`. If `a=a_2` is a weight-two rational Hecke eigenvalue and `αβ=2`, cyclic base change at the inert prime replaces Frobenius by its square:

\[
A_{(2)}=\alpha^2+\beta^2=a^2-4.
\]

On the golden factor `a²+a-1=0`, this is

\[
A_{(2)}=-3-a,
\qquad A_{(2)}^2+5A_{(2)}+5=0.
\]

After unitary normalization, if

\[
\frac a{\sqrt2}=2\cos\theta,
\]

then

\[
\frac{A_{(2)}}{2}=2\cos(2\theta).
\]

Thus the base-changed local chemical-potential angle is the doubled original Satake angle. This is an exact Hecke/base-change statement, not a claim that the original weight-two eigenform is a billiard Maaß form. The test and output are in `notes/Turok Correspondance/notebooks/136_icosian_basechange_167.sage` and `_out/136_icosian_basechange_167.txt`. **[Theorem-grade formula; computation-grade receipt.]**

There is no loss of the local spectral field when the angle is doubled. Let `α` satisfy

\[
\alpha^2-a\alpha+2=0,\qquad a^2+a-1=0,
\]

and put `β=α²`. Exact elimination gives

\[
\operatorname{minpoly}_{\mathbb Q}(\alpha)
=X^4+X^3+3X^2+2X+4,
\]

\[
\operatorname{minpoly}_{\mathbb Q}(\beta)
=X^4+5X^3+13X^2+20X+16.
\]

Moreover

\[
a=-3-\beta-\frac4\beta,
\qquad
\alpha=\frac{\beta+2}{a}.
\]

Thus `ℚ(α)=ℚ(α²)` in this golden orbit: the inert base change squares Frobenius and doubles the phase but preserves the quartic Satake field. Receipt 136 now contains 81 fail-loud exact assertions: ramification and algebra isomorphism; inert-prime norms and valencies; rational maximal-order discriminant; closure, trace integrality, and norm integrality for both displayed order bases; both trace-Gram determinant ideals; irreducibility and exact resultants for the two quartics; and the inverse identities inside the quartic number field. Its terminal line is `CHECKS PASSED: 81 / 81`. **[Theorem-grade by the displayed inverse formulas; exact Sage assertion check.]**

## 4. The CM/BPS charge arithmetic and its exact contact with a packing lattice

For the standard `N=4` arithmetic-attractor example, an electric-magnetic charge pair `(p,q)` has binary quadratic form/Gram data

\[
G(p,q)=
\begin{pmatrix}
p^2&p\!\cdot\! q\\
p\!\cdot\! q&q^2
\end{pmatrix},
\qquad
\Delta=(p\!\cdot\!q)^2-p^2q^2=-\det G<0,
\]

with attractor modulus, up to conventions and duality,

\[
\tau_*(p,q)=\frac{p\!\cdot\!q+i\sqrt{-\Delta}}{p^2},
\qquad
S_{\mathrm{BH}}=\pi\sqrt{-\Delta}.
\]

Primitive positive binary quadratic forms of discriminant `Δ` give CM classes, and U-duality-inequivalent configurations at fixed discriminant are counted by a class number in Moore's `N=4` setting. **[Theorem-grade in that compactification, not for an arbitrary `E₈` assignment.]**

Now impose the proposed packing hypothesis

\[
p,q\in E_8.
\]

Then evenness and integrality force

\[
p^2,q^2\in2\mathbb Z,\qquad p\!\cdot\!q\in\mathbb Z,\qquad
-\Delta=\det G\in\mathbb Z_{\ge0}.
\]

Thus an `E₈` packing does give a concrete arithmetic source of CM discriminants: every oriented rank-two charge plane has an integral Gram determinant, and negative discriminant is the same positivity condition as linear independence in the Euclidean charge lattice. The packing shell counts how many charge vectors realize the diagonal norms, while the mixed inner product fixes the attractor discriminant. **[Theorem-grade conditional statement: it follows immediately once the physical charges really lie in `E₈`; the physical assignment is identification-grade.]**

This is the strongest positive connection found. It is still not Hartnoll's `θ_p`. A Gram determinant labels a CM/BPS sector; a Hecke eigenvalue labels an automorphic eigenstate at a finite place. An operator is needed to turn the former representation data into the latter spectral data.

## 5. The missing operator: neighbor/ideal Hecke correspondence plus theta lift

One candidate positive-definite operator is the Kneser neighbor operator. On the finite set `Gen(L)` of isometry classes in the genus of an even unimodular lattice, its counting convention is

\[
(T_\ell f)([L])
=\sum_{L'\,:\,L'\text{ is an }\ell\text{-neighbor of }L} f([L']),
\]

where individual neighboring lattices are counted with multiplicity, even when they belong to the same isometry class. Automorphism weights belong in the accompanying mass pairing; they must not be inserted into this counting formula arbitrarily. Theta lifting suggests an intertwining problem with modular Hecke operators, schematically

\[
\Theta(T_\ell f)=\mathcal H_\ell\Theta(f).
\]

The target operator \(\mathcal H_\ell\), its scalar terms and normalization must be derived for the chosen lattice rank and theta lift; it is not identified here with the ordinary classical \(T_\ell\). No neighbor matrix or theta-intertwining identity was computed in this investigation. The proposed mathematical shape is:

\[
\boxed{
\text{packing/charge classes}
\xrightarrow{\ T_\ell\ }
\text{Hecke eigensystems}
\xrightarrow{\ c_\ell=2\cos\theta_\ell\ }
\text{imaginary chemical potentials}
}
\]

For the icosian billiard, the deeper version should be formulated without choosing a noncommuting factorization into quaternion elements. One should sum over one-sided ideals or double cosets of a fixed reduced norm:

\[
T_{\mathfrak p}
\sim
\Gamma\backslash
\{g\in M_2(\mathbb I):\operatorname{nrd}(g)=\mathfrak p\}
/\Gamma,
\qquad \Gamma=PSL_2(\mathbb I),
\]

or the corrected adelic version for the relevant algebraic group. Ideal factorisation and reduced norm are the replacement for an ordering of quaternionic prime elements. The target is a commuting, self-adjoint unramified Hecke algebra acting jointly with the `H⁵` Laplacian. **[Identification-grade proposal. The displayed double-coset formula is schematic until the exact group, local compact subgroup, and non-associative/projective conventions are fixed.]**

This explains exactly what `B₂(167)` contributes and what it does not. A Brandt matrix is already the ideal-class implementation of noncommutative quaternion arithmetic, so it is a valid finite model of the *method*. But `B₂(167)` acts on 15 right-ideal classes of the definite quaternion algebra ramified at `{167,∞}` and transfers, via Jacquet–Langlands, to weight-two forms on `Γ₀(167)`. Hartnoll's states are weight-zero Maaß forms, and the proposed seven-dimensional states would live on an `H⁵` quotient. There is no theorem identifying these spectra. **[Theorem-grade distinction.]**

In particular, a weight-two Brandt eigenform must not be presented as a weight-zero Maaß eigenfunction. A theta/Jacquet–Langlands or other functorial transfer would have to be specified, including archimedean representation type; the existing `B₂(167)` does not provide it.

## 6. Why dimensions 8, 16, and 24 matter—and why 15 does not belong to that count

The clean ladder is the classification of positive-definite even unimodular lattices:

| Euclidean dimension | relevant lattice-class set | immediate Hecke/neighbor consequence |
|---:|---|---|
| `8` | one class, `E₈` | the genus-level neighbor module is one-dimensional; every unrefined `T_ℓ` is scalar |
| `16` | two classes, `E₈⊕E₈` and `D₁₆⁺` | first nontrivial finite mixing problem, although their ordinary genus-one theta series coincide |
| `24` | 24 Niemeier classes, including rootless Leech | a genuinely rich neighbor module; theta refinement is needed to retain all class information |

**[Theorem-grade standard classification.]** The dimension-eight scalarity is crucial: `E₈` optimality and its 240 roots cannot by themselves generate Hartnoll's nontrivial family of prime phases. One must add a marking (charge plane, icosian ideal/orientation, level structure, or a higher-degree theta series), or move to a genus with multiple lattice classes.

The number **15** at level 167 is a different finite set:

\[
15=\#\{\text{supersingular elliptic-curve / right-ideal classes at }167\}.
\]

It is the dimension of the Brandt permutation module at that discriminant. It is not a Euclidean packing dimension, not the number of `E₈` roots or shells, and not a member of the `8,16,24` even-unimodular classification. Any link between the 15 classes and packing geometry must be supplied by an explicit correspondence, not by the shared word “quaternionic.” **[Theorem-grade distinction.]**

## 7. Relation to the Ricci flow

The existing exact flow is a KL-proximal reweighting of the fixed `B₂(p)` graph. It preserves the golden involution in the tested setting and drives some vertices to relative death. Hartnoll's `θ_p` are phases of Hecke eigenvalues at primes; the flow variables are positive edge weights at one level. These are different coordinates and different evolutions.

There is nevertheless a useful, falsifiable way for the flow to enter the bridge. Let `T_ℓ` be the proposed neighbor/ideal Hecke operators and let `R_t` be the nonlinear Ricci update. Test whether the flow preserves the simultaneous Hecke decomposition, in the minimal sense

\[
R_t(T_\ell w)=T_\ell R_t(w)
\]

on a suitably linearized tangent space at a fixed point, or whether the derivative satisfies

\[
[D R_{w_*},T_\ell]=0.
\]

If it does, Ricci evolution can select or damp automorphic sectors without destroying the prime chemical-potential labels. If it does not, the flow is not the microscopic operator Hartnoll needs; at most it is a separate dynamics on a finite arithmetic quotient. **[Identification-grade proposed test.]**

This respects the already established result that the exact KL step is not Hartnoll's spatial RG and does not minimize one fixed global free energy.

## 8. The decisive computation

The shortest serious test has four stages.

1. **Build the finite Hecke shadow.** Construct normalized `ℓ`-neighbor matrices on marked `E₈`, the two 16-dimensional classes, and the 24 Niemeier classes. For `E₈`, a marking is mandatory; otherwise the matrix is `1×1` and contains no nontrivial chemical-potential data.
2. **Insert BPS charge planes.** For bounded primitive pairs `(p,q)` compute `-Δ=det G(p,q)`, quotient by lattice automorphisms, and form the discriminant-weighted theta vector
   \[
   \Theta_D([L])=\#\{(p,q)\in L^2/\operatorname{Aut}(L):\det G(p,q)=D\}.
   \]
   Check whether the span of the `Θ_D` is invariant under every neighbor matrix and decompose it into joint eigenvectors.
3. **Compare local factors, not raw counts.** For each joint eigensystem normalize eigenvalues to Satake parameters `c_ℓ=α_ℓ+α_ℓ^{-1}`. Verify the Hecke recursions and Euler factors before calling `θ_ℓ=arg α_ℓ` a chemical potential. Compare these eigensystems with CM/class-number data. Do not compare the count 240, the number 15, or a Gram determinant directly with `θ_ℓ`.
4. **Lift to the actual billiard.** Define the unramified double-coset algebra for `PSL₂(𝕀)` (more precisely, the correct algebraic group over `ℚ(√5)`), compute at least one odd joint Laplace–Hecke eigenfunction on `H⁵/Γ`, and show that its local eigenvalues agree with one of the charge-lattice eigensystems. Only then does
   \[
   L_\ell(s)=\bigl(1-c_\ell N\mathfrak p^{-s}+N\mathfrak p^{-2s}\bigr)^{-1}
   \]
   define Hartnoll-type oscillator chemical potentials on the icosian/`E₈` rung.

A positive result at stages 1–3 establishes an arithmetic theta bridge between packing charges and Hecke data. Stage 4 is what upgrades it to the physical seven-dimensional BKL/CQM bridge. Failure of joint Hecke invariance in stage 2, or failure of the local eigenvalues to match in stage 4, kills the proposed identification cleanly.

## 9. Status ledger

- **Genuine theorem-grade common structure:** icosians over `ℚ(√5)` realize the relevant generalized modular/Weyl group and an `E₈` lattice; `E₈` charge pairs have integral Gram discriminants; CM attractors are governed by binary quadratic forms/class groups in Moore's specified compactifications; Hecke eigenvalues determine Hartnoll's prime chemical potentials.
- **Genuine identification-grade bridge:** the missing quaternionic prime data should be encoded by ideal/double-coset Hecke correspondences, whose positive-definite shadow is the Kneser neighbor operator and whose theta series encode charge representations.
- **Not established:** that the framework's particles are BPS charges in `E₈`; that the weight-two level-167 Brandt spectrum transfers to odd weight-zero Maaß forms; that the Ricci flow generates or transports the chemical potentials; that the 15 supersingular classes are a packing dimension; or that an `H⁵/PSL₂(𝕀)` primon gas has been constructed.
- **Physical payoff if the test succeeds:** the same operator would answer Hartnoll's “where do the chemical potentials come from?” by deriving them from prime-index moves among quantized BPS charge lattices, while FKN supplies the seven-dimensional billiard symmetry and the `E₈` packing supplies the integral charge geometry. That is a substantive microscopic candidate, rather than a numerical coincidence.
