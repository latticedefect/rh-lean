# The Riemann Hypothesis as Vacuum Stability: the Confluence on B₂(167)

**Tom Blackburn**

*Version 2, originally 2026-07-01; sequential manuscript review 2026-09-26. Supersedes, as presentation, "Classical RH from Wick Rotation and Ricci
Flow on Supersingular Isogeny Graphs" (v1, retained as a historical source; its claims must be read against the corrections below). Every claim below carries a tier: **[theorem]** (composition of
published results), **[computation]** (SageMath-verified to stated precision; scripts and JSON
receipts in `sage/` and `sage/_out/`), **[identification]** (defensible structural reading), or
**[cite]**. Registered negatives are retained in the text.*

**Notation and register.** Throughout, p is the level (usually p = 167), q the Hecke index
(usually q = 2), H(p) the number of supersingular j-invariants mod p, and φ = (1+√5)/2. Four
small integers recur and are used as names: σ₁ = 4, n_c = 3, b = 7, Z_A = 12 (in the source
framework these are, respectively, the FCC in-shell coordination, the color count, the
frustration count, and the FCC kissing number; no physical meaning is needed to read the
mathematics — they are the integers 4, 3, 7, 12). Physical language (photon, vacuum, crystal)
appears only in passages explicitly marked *Interpretation*; every load-bearing statement is
phrased mathematically and tier-marked. All computations cited as "script N" are SageMath files
in `sage/` with JSON receipts in `sage/_out/`, runnable end-to-end.

---

## Abstract

We investigate the relation between the Riemann Hypothesis and the finite
Brandt/Hecke operator $B_2(167)$. Its reciprocal-Eichler metric gives exact
self-adjointness; its Ward mode, golden factor, quaternionic norm shells,
scaled lattice duality and cuspidal Ramanujan bound are concrete mathematical
structures. The recorded computations test these structures jointly, but do
not identify finite graph positivity with Weil positivity for every window.

The manuscript keeps two proposed global connections: a correctly defined
weighted spectral realization of the zeta zeros, and the finite-prime Weil
minimizer programme. Their domain and approximation hypotheses remain substantive.
The current RHClose work additionally supplies exact Pólya-energy identities,
classical de Bruijn theorems, finite metric transports and conditional
prime-energy convergence. Its global consumer still requires the same window
coefficient map to realize both the energy and covariance limits. RH is not
proved by this manuscript or those conditional statements.

The physical vacuum interpretation connects these constructions to Chapters
4–12. It does not turn the finite gap into interacting continuum Yang–Mills,
or the Ward photon into a photon rest-frame clock. Section 9 records the
current source boundary and the newer work that the July presentation lacked.

---

## 1. Introduction

### 1.1 The question, and what kind of statement RH is

The Riemann Hypothesis asserts that all nontrivial zeros of

$$\zeta(s) = \sum_{n\ge1} n^{-s} = \prod_{p} (1-p^{-s})^{-1},\qquad\Re s>1.$$

lie on the line Re(s) = 1/2. This paper operates on the prime side, not the zero side, and its
organizing principle is a fact about the *kind* of statement RH is. Rodgers and Tao proved
(2021) that the de Bruijn–Newman constant satisfies Λ ≥ 0: the zeros, if on the line, sit at the
exact boundary of leaving it — **RH, if true, is barely true**. This motivates seeking identities that preserve the limiting sign. It does not
exclude proofs using estimates with controlled errors or vanishing bounds. The
architecture below combines exact structures with explicit unresolved transport
and analytic hypotheses. *[cite: Rodgers–Tao 2021; the methodological reading is ours]*

### 1.2 The confluence thesis

RH is treated here as a **confluence, not a chain**. A proposed common realization would connect six conditions:

1. self-adjointness (real spectrum);
2. positivity (the spectrum inside the Ramanujan shell);
3. the Born rule (probabilities = squared amplitudes; conservation);
4. zeros trapped on the critical circle;
5. functional-equation symmetry (the circle is the *critical* one);
6. unitarity of the S-matrix.

The proposed connection is the substantive question. The finite constructions put several of these properties on related operators.
The conjugation, sign and Fricke involutions act on different spaces and cannot
be equated without intertwiners. Section 4 records the actual identities and
computational checks; their coexistence does not imply the global zeta claim.

### 1.3 The operator

For a prime p, the Brandt matrix B₂(p) is the H(p) × H(p) matrix whose (i,j) entry counts the
degree-2 isogenies between the i-th and j-th supersingular elliptic curves over 𝔽̄_p (Brandt
1943; Eichler 1955; Pizer 1980). It is the Hecke operator T₂ on weight-2 forms for Γ₀(p),
realized on the quaternion side (Jacquet–Langlands). At the framework level p = 167 there are
H(167) = 15 supersingular curves; the characteristic polynomial factors over ℚ as

$$(T-3)\,(T^2+T-1)\,Q_{12}(T),$$

with the Eisenstein (photon) eigenvalue 3 = q+1, the golden pair {1/φ, −φ} (roots of T²+T−1 —
the defining identity φ² = φ + 1 of the golden ratio, in conjugate form), and an irreducible
degree-12 orbit. **[computation; the factorization is exact over ℤ]**

Two exact structures on B₂(167) carry the whole paper:

- **The Eichler mass relation.** With D = diag(w₁,…,w₁₅), wᵢ = |Aut(Eᵢ)|/2 ∈ {1,2,3} (the CM
  weights sit at the curves with j = 1728 and j = 0), one has **B₂·D = D·B₂ᵀ exactly** — verified
  to 0.0 at every level tested (§5). Equivalently S = D^{−1/2}B₂D^{1/2} is symmetric; the spectrum
  is real *identically*, with no estimate anywhere. *[theorem (Eichler); computation for the
  exactness at each level]*
- **The Ward identity.** Every row sums to q+1 = 3: each curve has exactly three 2-isogenies.
  The photon eigenvalue is protected by a conservation law, not a bound: under 160/160 random
  walk-conserving perturbations the photon stayed 3 to 1.7×10⁻¹³ while the Ramanujan band broke
  in 156/160. *[computation]*

### 1.4 Reader's map

§2 presents the operator as packing data (the arithmetic face). §3 relates the local critical circle to the degree form. §4 states the
packing/arithmetic comparison and its finite checks. §5 records the level census. §6
presents the framework-native method — quasi-Hermiticity with positive metric — and the measured
hop-Gram correspondence with the Berry–Keating endpoint. §7 states the gap once, with its
mechanism. §8 reports the transfer measurements (the Weil-form instrument, the pinning data, and
one registered negative). §9 is the honest residue. §10 places RH and the Yang–Mills mass gap as
two sectors of one geometry.

---

## 2. The operator is packing data

### 2.1 Brandt entries are theta shell counts

Let I₁,…,I₁₅ be right-ideal class representatives of a maximal order in the quaternion algebra
B_{167,∞} (ramified exactly at {167, ∞}), and let L_{ij} = I_i·Ī_j be the rank-4 Hom-lattices
with the reduced-norm form, normalized by N(I_i)N(I_j). Then, with r_{ij}(n) the number of
lattice vectors of normalized norm n:

$$B_n(167)_{ij} \;=\; \frac{r_{ij}(n)}{2\,w_j}\qquad\text{exactly, } 225/225 \text{ entries at each } n \in \{2,3,5,7,11,13\}.$$

The n = 1 shells are the unit groups: r_{ii}(1) = 2wᵢ, r_{ij}(1) = 0 for i ≠ j. Row sums equal
σ₁(n) (n coprime to p, as all indices used here are). **The operator whose spectrum carries the confluence is a table of sphere-shell counts of
quaternionic lattices.** *[computation — script 68, 20/20; the normalization identity is
Brandt–Eichler classical]*

### 2.2 Self-adjointness is generated by the conjugation involution

Because x ↦ x̄ is a norm-preserving bijection L_{ij} → L_{ji}, the shell counts satisfy
r_{ij}(n) = r_{ji}(n), which *forces* the Eichler relation B_n·D = D·B_nᵀ. Condition 1 follows from this norm-preserving conjugation. Its relation to
the separate rescaled-dual Fricke operation in §4 requires the lattice map. *[theorem; computation for all n tested]*

### 2.3 The positivity is Born/Rosati, and it enters at the place ∞

The reduced norm satisfies x·x̄ = Nrd(x)·1 and Trd(x·x̄) = 2Nrd(x) (verified symbolically for a
generic element); the Gram of Nrd is positive definite on all 225 lattices (all leading principal
minors > 0, exactly over ℚ; minimum leading minor 256). The algebra is **definite because it is
ramified at ∞**: the positivity that powers the arithmetic side enters at the archimedean — the
physical — place. Weil's own proof of |a| ≤ 2√q runs through exactly this involution-twisted
positivity (the Rosati form ⟨x, x†⟩ > 0; at supersingular points the Rosati involution *is*
quaternion conjugation). And deg(ψ) = ψ∘ψ̂ — an isogeny composed with its dual — is the Born
round trip: |amplitude|² as arithmetic. Conditions 2 and 3 of the confluence were never separate
on the arithmetic side. *[theorem for the identities and for Weil's mechanism; computation for
the 225 Grams; identification for the Rosati ≡ OS-3 dictionary entry]*

### 2.4 Common determinant and the packing bound on the operator's lattices

All 225 Hom-lattices have the same recorded Gram determinant, det(Gram) = p²/16;
equivalently every Hom-lattice has covolume p/4 = p/σ₁. Scaling each lattice to minimal norm 2
and doubling to rank 8, Viazovska's bound ρ = (2/min)⁴·det ≥ 1 holds on all 225 — the magic
function's conclusion touching the Brandt lattices directly — with its minimum ρ = 167²/2¹² ≈ 6.81
localizing exactly at the pairs involving the deepest CM vertex (j = 0), where the first-contact
isogeny degree is maximal (min = 8 = rank E₈) and the first-contact kissing is 12 = Z_A. The
lattices do **not** saturate the bound. Equal determinants alone do not prove membership in one quadratic genus; that requires the local lattice data. The content is *where* the extremal direction points: at
the Eisenstein/CM sector — the same three vertices the Ricci-flow surgery of v1 sheds. Total
shell counts are framework integers: Σr_{ij}(1) = 36 and Σr_{ij}(2) = 98 = 2·7². *[computation —
script 69, 8/8]*

---

## 3. The critical circle and the degree form

### 3.1 Theorem 3.1 and its structural identity

**Theorem 3.1** (v1; Vieta + Deligne). *For a good Hecke prime $q\ne p$ and every real cuspidal eigenvalue λ of
B_q(p) with |λ| ≤ 2√q, both roots of the Ihara local factor P(u) = 1 − λu + qu² lie on
|u| = 1/√q.* Proof: the product of the roots is 1/q (Vieta); the discriminant λ² − 4q ≤ 0
(Ramanujan/Deligne) makes them complex conjugates. ∎ Verified numerically at 2258 primes; at
p = 167 all 14 cuspidal root-moduli equal 1/√2 to 2.2×10⁻¹⁶. *[theorem; computation]*

**The structural identity.** The exact resultant identity

$$\operatorname{Res}_T\!\big(T^2 - aT + q,\; m - nT\big) \;=\; m^2 - amn + qn^2$$

For elliptic-curve Frobenius with trace $a$, this is the degree form
$\deg(m-n\phi_F)$. For a general real Hecke eigenvalue the same quadratic
algebra applies, but the eigenvalue is not thereby an elliptic-curve integer
trace. Deligne supplies its spectral bound. The degree-form comparison is: disc = a² − 4q ≤ 0 ⟺
|a| ≤ 2√q ⟺ both roots of P on the circle. **The local-circle statement is equivalent to nonpositivity of the discriminant.**
The degree form is positive definite when $a^2<4q$, and lies on the PSD boundary
only at equality. Theorem 3.1 and the quadratic algebra in Hasse's bound share this computation, and the Born rule (deg = ψψ̂ ≥ 0) is what Cauchy–Schwarz is applied to.
*[theorem — one-line algebra composing published proofs]*

At p = 167 the golden pair obeys an exact refinement in ℚ(√5): disc = λ² − 8 = −(7 + λ), so the
integer 7 occurs in both deficits, with Norm(7 + λ) = 41. The two actual discriminants are $(-13\pm\sqrt5)/2$, not a common discriminant $-7$. The
near-extremal eigenvalues (|λ| → 2√2) have nontrivial grid minima {0.36, 0.45, 0.57, 0.59} < 1 —
the form's minima track the Ramanujan edge. *[computation — script 68]*

### 3.2 The boundary is hard: the golden fold

The Elser–Sloane projection produces two four-dimensional golden shells.
Separately, the scalar rescaling $u\mapsto u/\varphi$ takes a local critical
circle strictly inside itself. Identifying that scalar operation with the
lattice projection needs an operator map; it is not a consequence of the shell radii alone. Inside, every factor is
nonvanishing (Theorem 3.1); the interior is zero-free and the circle is a hard boundary. At
p = 167 the Ihara determinant minima at the three radii r_c/φ, r_c, φr_c are 0.283, 6.3×10⁻⁴,
2.0×10⁵ on the sampled angular grid. The true minimum on the full critical
circle is zero because the local factors vanish there; a positive sampled
minimum is not a uniform lower bound. The roots of the cusp determinant are
poles of its reciprocal zeta function, a convention kept distinct here. The boundary-only property
holds at 1221 primes (v1), extended to 2258. *[theorem (Vieta+Deligne) + computation; the
fold-as-boundary reading: identification grounded in the icosian-ring identification (v1 §5.2a)]*

**The boundary as an integer index (the topological face).** By the argument principle, the
winding number of the Ihara factor P(u) = qu² − λu + 1 around the circle |u| = q^{−σ} counts the
enclosed zeros: it equals 2 for σ < ½ and 0 for σ > ½, jumping **exactly at σ = ½** — verified
for all fourteen cuspidal eigenvalues of B₂(167) at q = 2 — and the palindromy of §3.1 is the
winding duality ν(σ) + ν(1−σ) = 2, with the contour statement made only for $\sigma\ne1/2$, since the critical contour passes through roots. The zeros are edge states pinned to a
topological phase boundary, and an integer cannot jump halfway: the zero-margin principle of
§1.1, realized as topology. The Eisenstein factors contribute their own winding walls at σ = 0
and σ = 1 — the critical strip's anatomy as three integer jumps. *[theorem via the argument
principle + computation — script 84; the SSH/bulk-edge form of this face appears in the author's
January notes, Part IV]*

---

## 4. The finite packing–arithmetic comparison

### 4.1 The statement

The proposed keystone is the identification

$$\hat g \ge 0 \;(\text{Viazovska's magic function})\;\;\equiv\;\;|a_q| \le 2\sqrt q\;(\text{Ramanujan/Deligne}),$$

The two statements concern different functions and operators. The displayed
equivalence is a proposed dictionary, not a proved logical equivalence.
Poisson summation and the finite theta identities below supply specific
connections; a transport of the relevant positivity forms is still required.

### 4.2 The packing face carries the framework's integers

Viazovska's construction decomposes into a +1 Fourier eigenfunction a (level 1, built from
φ₋₄ = E₄²/Δ, φ₋₂ = E₄(E₂E₄−E₆)/Δ, φ₀ = (E₂E₄−E₆)²/Δ) and a −1 eigenfunction b (level 2, built
from the ψ-functions in the theta forms). Verified exactly as q-expansions:

- the Sym² identity φ₋₄·φ₀ = φ₋₂² (the a-function is a symmetric square — and the operator's
  orbit-a is separately a genuine 2-dimensional rational factor with a
  3-dimensional symmetric square; an intertwiner identifying these two
  symmetric-square constructions has not been supplied here);
- the S-transform coefficients of φ₀ are (12, 36) = (Z_A, n_c·Z_A) (solved numerically to 10⁻¹⁴;
  the 12 is the weight of Δ — the E₂ quasimodular anomaly, verified);
- ψ_I = q⁻¹ + **144** − 5120q^{1/2} + 70524q − … exactly (144 = Z_A² = F₁₂), with polynomial
  coefficient set {5, 5, 2} — the pentagonal {2, 5 = S} (both generalized pentagonal numbers,
  the Euler-partition exponents);
- E₄ = Θ_{E₈} (11 terms) — the leading magic term φ₋₄ = Θ_{E₈⊕E₈}/η²⁴ is the heterotic partition
  function;
- the packing functions have Fourier signs ±1, while the operator has **computed** inertia (8, 7): the fifteen
  eigenvalues of S = D^{−1/2}B₂D^{1/2} split (n₊, n₋) = (8, 7), with the golden pair {1/φ, −φ}
  literally among them. These facts do not identify the Fourier eigenspaces with the finite sign eigenspaces.

*[computation — scripts 60/64/65/67, 11/11 · 21/21 · 18/18; cite — Viazovska 2017, formalized in
Lean (SpherePacking, sorry-free)]*

### 4.3 The arithmetic face, and the weld

§2–3 established the arithmetic face: the same operator is shell counts of definite quaternionic
lattices, with self-adjointness from conjugation and a positive norm pairing.
The Rosati, Fricke and proposed Wick operations require their own spaces and
maps. The following concrete connection is the rescaled-dual Fricke pairing: with π the Fricke permutation (W₁₆₇ = B₁₆₇(167), an exact permutation
involution with trace 11 and eigen-signature (13,2)). Here $W_p$ names the
Brandt class permutation $U_p$; the classical weight-two Atkin–Lehner action
on the cuspidal modular-form realization uses $-U_p$. With this convention,

$$\left(L_{ij}^{*},\ \text{Gram }\frac p4G_{ij}^{-1}\right)
\cong L_{\pi(i),j}.$$

Here the notation denotes the **rescaled dual**: vector lengths are multiplied
by $\sqrt p/2$ relative to the ordinary Euclidean dual. Receipt 70 tests
$(p/4)G_{ij}^{-1}$, not $G_{ij}^{-1}$, in all 225 pairs.

This is the one-sided twist by the two-sided ideal of norm p, as the ideal theory predicts (the two-sided
and identity partner maps fail at exactly the 16 pairs touching the swapped classes). Poisson
summation on these lattices holds at machine precision (rel. err. 1.2×10⁻¹⁵ with exact rep-list
thetas). The resulting theta transformation includes its rank-four weight and scale.
It does not directly identify the weight-two Fricke centre $s\mapsto2-s$
with the Riemann zeta centre $s\mapsto1-s$; their normalizations and global
functions must first be matched. *[computation — script 70, 10/10]*

### 4.4 What is established here

The theta-shell identity and the rescaled-dual Fricke pairing are finite,
source-specific results. The packing bound and Deligne's theorem are genuine
external theorems. Their joint numerical verification does not prove that
their positivity forms are identical, nor that either supplies the global
Weil inequality. The remaining mathematical maps cannot be replaced by a
formalization-only task.

### 4.5 The certificate

A single self-contained SageMath run (script 73; 29/29 checks; no reads from prior outputs)
verifies **simultaneously** on B₂(167): (A) the conjugation symmetry and Eichler relation, exact,
with the charpoly factorization and the golden pair as literal eigenvalues; (B) the Ramanujan
shell, the computed Krein (8,7), J = sgn(S) with J² = I, tr J = 1, [S,J] = 0, and the gluing
|S| = S·J ⪰ 0 (a positive matrix by construction; minimum eigenvalue +0.068); (C) the packing
face's q-series identities (Sym², the (12, 36) S-transform, ψ_I's 144, E₄ = Θ_{E₈}); (D) the
arithmetic face (theta matches at four Hecke indices, PD Grams, the degree-form resultant, all 14
cuspidal roots on the circle); (E) the Fricke facts, the one-sided dual twist, Poisson at
7×10⁻¹⁶, and the θ₂(−1/τ) = √(−iτ)θ₄(τ) sector swap; (F) boundary-only at the three radii and
the two decompositions of 15 from one eigendata (1+14 photon/matter and 8+7 Krein); (G) the
same finite tests inline at p ∈ {43, 61}. A chosen sign matrix makes $S\operatorname{sgn}(S)=|S|$ positive; this is not by itself OS time-reflection positivity.
At 167, the sign involution has multiplicities $(8,7)$ while Fricke has $(13,2)$, so they cannot be the same operator or similar involutions. *[computation — script 73, 29/29]*

---

## 5. Level-universality: the tower

The historical level census checks the following properties across 70 primes 23 ≤ p ≤ 397 (script 72;
per-prime JSON receipts; all identities exact unless noted):

1. **Common recorded determinant at each level:** det(Gram) = p²/16 for all H(p)² Hom-lattices; covolume p/4 = p/σ₁.
2. **The rescaled dual matches a Fricke partner**, with Gram $(p/4)G_{ij}^{-1}$ — the one-sided
   twist — holds at the representation-number level at all 70 primes (the two-sided and identity
   maps match only where the Fricke permutation is trivial).
3. **The Fricke trace is the imaginary-quadratic class number**, in three residue branches,
   70/70 with no exceptions:
   trace W_p = h(−p) for p ≡ 7 (mod 8); = 2h(−p) for p ≡ 3 (mod 8); = h(−4p)/2 for p ≡ 1 (mod 4).
   (Classical Eichler–Deuring in shape; recovered here from the data.) At p = 167:
   trace W₁₆₇ = h(−167) = 11.
4. **The stationary measure:** Σᵢ B₂(i,j)/wᵢ = σ₁(2)/w_j exactly at every level (the left
   eigenvector is 1/w), with the Eichler mass Σ 1/wᵢ = (p−1)/12.
5. **The CM correction thins:** the fraction of classes with wᵢ > 1 tends to zero as the class number grows (not necessarily monotonically)
   (e.g. 0.667 at p = 23 to 0.133 at p = 167) — the mass-weighting tends to the identity in
   density while the lattice/Gram structure persists.

One structural reading tested and **refuted at tower scale** and retained: the localization of
the packing-bound minimum at CM pairs (§2.4) holds at 41 of 54 CM levels but has 13
counterexamples (p = 101, 107, 113, 127, 151, …) — a majority pattern, not a law.
*[computation — script 72; the registered negative is part of the record]*

*Interpretation.* The tower is the scaffold a continuum limit rides on: a limit inherits a specified identity only after the spaces, maps, topology
and convergence of its terms are supplied.

---

## 6. The native method: quasi-Hermiticity with positive metric

### 6.1 The domain problem, and where it is absent

The spectral programme needs a Hilbert space, operator domain and a map from
zeta zeros to nonzero eigenvectors. The symmetric dilation generator
$-i(x\partial_x+1/2)$ on $L^2(\mathbb R_+,dx)$ is unitarily equivalent,
under $x=e^t$, to $-i\partial_t$ on $L^2(\mathbb R,dt)$; it is essentially
self-adjoint on the corresponding compactly supported smooth core. The old
blanket deficiency-index claim $(1,1)$ for this dilation operator was wrong.

The [BBM operator](https://arxiv.org/abs/1608.03679) is a different, dressed
operator involving a shift inverse and Hurwitz-zeta formal eigenfunctions.
Its metric and domain analysis remain substantive. Finite matrix
self-adjointness does not resolve that infinite-dimensional problem.

On the finite object the defect is **absent**: B₂(p) is a bounded operator, exactly
self-adjoint in the Eichler metric (deficiency indices (0,0)), at every level. The arithmetic
supplies what the continuum lacks — a canonical positive pairing. *[computation — script 35]*

### 6.2 The same equation at both ends

BBM's operator is pseudo-Hermitian: η̂Ĥ = Δ̂†(x̂p̂+p̂x̂)Δ̂ with metric η̂ = Δ̂†Δ̂ ⪰ 0 — metric ×
operator = a Gram-conjugated symmetric object. The Eichler relation is the same equation:
$G B_2=B_2^T G$ with $G=D^{-1}>0$; equivalently $B_2D$ is symmetric. In general $DB_2$ is not symmetric. The finite metric is positive definite. The BBM candidate $\Delta^\dagger\Delta$
is only positive semidefinite until its kernel and completion/domain have been
handled; it does not yet give an equivalent Hilbert norm at the continuum endpoint. The correspondence is measured (script 78, 11/11):

- on the BBM lattice: η = Δ†Δ has eigenvalues 4sin²(πk/N) exactly; kernel of dimension 1 (the
  constant mode); the half-line boundary ψ(0) = 0 removes it; the pseudo-Hermiticity relation
  holds with relative residual 0.0;
- on the tower: the Eichler relation holds to 0.0 at every level; L = 3I − B₂ (the weighted graph
  Laplacian, whose quadratic form $GL$ is a Gram) has kernel of dimension exactly 1 at every level, with spectral
  gap ≥ (√2−1)² (the Deligne floor);
- the two infrared quadratic forms meet: the FCC dispersion Hessian is 8·I (isotropic;
  coefficient 4 = σ₁ per |k|²) against the lattice's coefficient 1 per axis — ratio σ₁;
- the kernel bookkeeping matches: the one-dimensional kernel at every level (the Eisenstein
  direction) corresponds under ψ(0) = 0 to the removal of ζ's pole.

*Interpretation.* The Ward mode is the conserved propagation sector. The
colour-generated odd [111] clock in Chapter 8 is a different mode. Photons
have zero proper time; massive matter carries the proper-time phase. The
proposed relation between subtracting an Eisenstein pole and a BBM boundary
condition still requires the domain map.

### 6.3 Dilation invariance and the separate membership problem

**Proposition (invariance).** *Let E(f)(u) = u^{1/2}Σ_{n≥1} f(nu), and let V ⊂ L²(ℝ₊, dx/x) be
the closed span of the E-map range over a dilation-stable class for which the sums converge and $E(f)\in L^2(\mathbb R_+,du/u)$. Then V is
invariant under the full continuous dilation group, and the restricted flow is a strongly
continuous unitary group on V.*

*Proof.* The identity E(f(λ·))(u) = λ^{−1/2}·E(f)(λu) holds for **every** λ > 0: both sides
equal u^{1/2}Σ_n f(nλu) up to the same factor — exact algebra on that convergent domain
(witnessed numerically at 2×10⁻²⁶; script 79). Hence U_λE(f) = λ^{1/2}E(f(λ·)) ∈ range(E) for
all λ; V is invariant under the group and under adjoints (U_λ* = U_{1/λ}), i.e. reducing; and
the restriction of a strongly continuous unitary group to a reducing closed subspace is a
strongly continuous unitary group. ∎ This proves invariance for the specified range. For generic test functions
$E(f)(u)\sim u^{-1/2}\int f$ near zero, so the $L^2$ hypothesis needs
cancellation or subtraction; it is not automatic. *[theorem —
elementary; the arithmetic reading: the prime dilations alone generate a dense subgroup
(log-primes are ℚ-linearly independent), so the sector's arithmetic symmetries already force the
full invariance]*

**The classical formula does not establish Hilbert-space membership.** For
$\Re z>1$ and $\Re(x+1)>0$,
$$\Gamma(z)\zeta(z,x+1)=\int_0^\infty
 t^{z-1}\frac{e^{-(x+1)t}}{1-e^{-t}}\,dt,\qquad
\frac{e^{-(x+1)t}}{1-e^{-t}}=\sum_{n\ge1}e^{-(x+n)t}.$$
These are the standard [Hurwitz integral's conditions](https://dlmf.nist.gov/25.11.E25).
At $\Re z=1/2$ the unsubtracted integral is not convergent at zero. Analytic
continuation of the function does not show that the formal eigenfunction
belongs to the chosen $L^2$ space or dressed operator domain. Neither
Stone–von Neumann uniqueness nor a finite Gaussian-basis projection supplies
that membership. The recorded projections remain finite numerical probes.

### 6.4 The conditional spectral route and its domain obligations

A sufficient route would construct a Hilbert space with positive pairing,
a self-adjoint operator $A$ on a specified dense domain, and for every
nontrivial zeta zero $z$ a **nonzero domain vector** $\psi_z$ satisfying
$$A\psi_z=i(2z-1)\psi_z.$$
Self-adjointness would then make the eigenvalue real and force $\Re z=1/2$.
The finite Eichler matrices prove neither the existence nor the domain
properties of this $A$ and these vectors.

The exact Hurwitz difference identity
$\zeta(z,x)-\zeta(z,x+1)=x^{-z}$ is useful, as is the formal boundary value
$\psi_z(0)=-\zeta(z)$. However, the sampled tail norm
$\sum_{n\ge1}n^{-2\sigma}$ converges only for $\sigma>1/2$ and diverges
logarithmically at equality. It is not a full continuum domain calculation;
in particular it omits behaviour at the other endpoint and the shift
operator's inverse and adjoint domains. Testing the two formal parameters
$z=0,1$ does not classify the deficiency spaces of an unspecified closed
operator. The prior claim that both defect directions had been eliminated
is withdrawn.

The transport problem therefore includes membership, nonzero vectors,
closure, boundary conditions and compatibility of the metric and dressing.
It is a meaningful sufficient target, not a theorem waiting only for a
finite index computation. The modern Pólya/complete-wave formulation of the
remaining comparison is given in §9.

*Interpretation.* Anomaly cancellation and the proposed vacuum content can
motivate a physical model of this transport. Matching integer field counts
does not prove its analytic domain or spectral properties.

---

## 7. The gap, stated once — and its mechanism

**The gap.** The local Ramanujan bound confines the finite cusp-factor roots.
The global problem remains Weil positivity for every admissible window,
or an equivalent statement such as the sharp Pólya gap. Finite numerical
near-flatness and symmetry do not determine that sign.

Functional-equation symmetry pairs an off-line zero with its reflected
partners; it does not exclude such a quartet. Thus an off-line zero is not
itself a failure of the functional equation. Similarly, an operator square
is nonnegative in its own pairing, but a map identifying it with the Weil
form must be proved.

Useful exact pieces remain: weighted graph Dirichlet forms, the finite Ward
identity, Euler's reflection formula and the golden algebra. Finite graph
entropy dissipation is also available for its stated generator. It is not
Perelman's geometric W-entropy, and the updated graph flow in Chapter 4
converges to a fixed point rather than the historical breathing cycle.
The same-source global comparison, with all normalizations retained, is
the unresolved content connecting these pieces to RH.

---

## 8. The transfer, measured (and one registered negative)

### 8.1 A validated instrument

We construct the truncated Weil quadratic form QW_x on test functions supported in
[x^{−1/2}, x^{1/2}] (Dirichlet sine basis; pole term 2M₀M₁; prime term −2ΣΛ(n)n^{−1/2}·corr(log n);
archimedean term (1/2π)∫|ĝ|²[Re ψ₀(1/4+iτ/2) − log π]dτ) and compare it numerically with a truncated sum over known critical-line zeros:
that sum agrees with the prime side on the tested random vectors to 3×10⁻⁴, improved to 1.8×10⁻⁶ after a
quadrature correction. This is a finite consistency test, not an unconditional
zero-side formula omitting any possible off-line zeros or a certified infinite tail. *[computation — scripts 74/75]*

With the validated instrument: the transform of Riemann's k-function (k = u^{1/2}Σh(nu), h the
Hermite h₀/h₄ combination with ∫h = 0) restricted to [x^{−1/2}, x^{1/2}] has zeros at
γ₁,…,γ₅ = 14.1347, 21.0220, 25.0109, 30.4249, 32.9351 to ~10⁻⁵ at every x ∈ {13,…,167}, the
matching cutoff sitting exactly where |Ξ| ~ e^{−πτ/4} meets double precision. The restricted k is
even to 1.0000 and lies in the near-radical of the computed form (Weil energy at the noise floor;
principal angle to the near-radical subspace 0.000–0.002). *[computation — script 74, 6/6]*

### 8.2 The parity structure, and the registered negative

In the recentered logarithmic interval the reflection is $w\mapsto-w$
(equivalently $u\mapsto1/u$ for the multiplicative interval
$[x^{-1/2},x^{1/2}]$). It commutes with the form (cross-parity elements ~10⁻¹⁴), and the
pole term splits by parity exactly: M₁ = +M₀ on even test functions and M₁ = −M₀ on odd, so the
ζ-pole contributes +2M₀² to the even sector and −2M₀² to the odd. **A predicted consequence
failed and is retained:** the odd sector is *not* uniformly gapped at double precision — both
parities reach the noise floor by band-limiting below γ₁ (the truncated known-zero comparison samples at τ ≥ γ₁ ≈ 14.13; odd functions evade the pole penalty via M₀ ≈ 0). The parity selection
is an exponentially-small-scale phenomenon. *[computation — script 75; the refuted prediction is
kept as part of the record]*

### 8.3 The pinning, measured at high precision

At dps-30 with closed-form pole/prime matrix elements (script 76): at x = 5 (prime powers
2, 3, 4, 5 only) the even minuscule ladder lies strictly below the odd rung-by-rung above the
instrument floor (ratios ×61, ×70), the even minimum is simple (ε₁/ε₀ ≈ 2×10³), the constrained
minimizer is even (parity +0.999) with Weil energy +1.2×10⁻¹¹ > 0, and its Mellin zeros sit at
γ₁ to 3.1×10⁻⁶ and γ₂ to 2.7×10⁻⁵ — the phenomenon of Connes' "letter" reproduced from the computed finite-basis
minimizer with four prime powers, together with a parity measurement the letter does not
contain. At x = 13 the bottom eigenvalues lie below the 10⁻⁹ archimedean-tail floor: bounds
only; the verdict there awaits the tail machinery. Across x ∈ {3, 4, 5, 6, 8, 10, 13} the merged
even/odd ladders alternate parity at every resolved rung — a measured parity-interlacing pattern at 7/7
levels — with ground margins 262 → 5.8; the single apparent exception (x = 4, resolved pattern
starting odd) is the even ground rung falling *below the floor*, so that case is unresolved by the recorded precision.
*[computation — scripts 76/77]*

These are historical numerical observations. Interlacing for the prolate
operator does not automatically transfer to the Weil operator; the proposed
perturbation comparison needs a proved bound. Connes' Fact 6.4 concerns the
explicit $k_\lambda$ family; §6.6 additionally requires simplicity/evenness of
the Weil minimizer and sufficiently good approximation to it.
[Connes, §§6.5–6.6](https://arxiv.org/html/2602.04022v1#S6.SS6)

Chapter 14's separate high-precision normalization audit repairs a duplicated
archimedean constant in receipts 008/009 and resolves their finite parity gap.
It does not certify every earlier Chapter 16 instrument; the receipts above
remain dated numerical evidence, not global pinning theorems.

---

## 9. Honest residue

### 9.1 What the finite construction establishes

The retained results include the weighted Eichler symmetry, Ward mode,
exact golden factor, norm-shell counts and positive norm Grams; the
rescaled-dual Fricke relation is checked at the stated finite instances.
The local-circle theorem is conditional on its Ramanujan hypothesis,
classically supplied at good Hecke primes. The packing q-series identities
and finite inertia are separate exact or computational statements.
None equates the packing Fourier eigenspaces, Brandt sign spaces and
Fricke eigenspaces.

The dilation-invariance proposition is valid on its specified convergent
$L^2$ test class. Hurwitz analytic continuation does not complete its
membership or domain step. The older `bbm_eigenvalue_real` axiom records
the missing eigenvalue-reality claim, rather than proving it.

### 9.2 Current RHClose connections and their exact remaining inputs

The full current [proof path](lean_rh_final/RHClose/PROOF-PATH.md) and the
current source declarations distinguish much more work than the July
“one statement plus formal wiring” description:

- The Pólya weighted identity and the equivalence of the sharp $1/8$ gap
  with RH are established reductions. They do not prove the sharp gap.
- `BudgetInitialStrip` contains proved versions of de Bruijn's Theorems
  26 and 27. `LambdaWeld` connects the classical and approximation-class
  constants and gives $\mathrm{RH}\iff\Lambda\le0$. These are genuine
  analytic results, with the sign at zero still open.
- The total shell matrices, all-index Eichler symmetry and positive-index
  divisibility are constructed. Explicit E8/Brandt golden-plane maps and
  all-index transport under a supplied compatible tower are also present.
  The newer `lean_flt_base/FLTBase/SSCarrier.lean` supplies source definitions
  for an FLT supersingular tower and metric. This manuscript review does not
  certify a fresh build or their integration across the two Lean projects.
- `TwistedVFixedPairLimit` proves that a normalized-rank/Ward bound,
  fixed-pair arithmetic convergence and the existing rapid Pólya tails
  imply the full moving prime-energy limit, including photon clipping.
  Thus that tail passage should not be listed as wholly missing. The
  fixed-pair arithmetic premise and the same-window horizon/covariance
  identification still have to be supplied.
- `RicciPhotonProjection` identifies the finite Laplacian kernel with the
  canonical photon projector **under the stated cusp Ramanujan bound**.
  This is an operator result, not a global Pólya comparison.

One concrete arithmetic defect matters: `BrandtEichlerTrace.levelHurwitz`
omits conductor-divisible local terms. Its unrestricted `EichlerTraceTower`
formula gives $65/3$ for $(p,N)=(5,19)$ and $121/3$ for $(7,37)$, whereas
the rank-one Ward traces are 20 and 38. It is not an all-index formula for
the genuine carrier. Conditional consequences of that property remain
logically valid, but a correct arithmetic supplier must use the
conductor-sensitive formula or another valid fixed-pair argument.

The current complete-wave consumer is particularly explicit. In
`ClippedGlobalClose.ClippedCompleteWaveLimits`, a **single linear window
coefficient map** must satisfy, along the same cofinal tower,
$$\operatorname{Tr}(F_k+R_k)^2\longrightarrow\tfrac14\operatorname{Var}_\Phi(f),
\qquad
\operatorname{Tr}(F_k^2+R_k^2)\longrightarrow E_\Phi(f),$$
after each orientation's photon has been removed in the correct metric.
The finite identity
$$\operatorname{Tr}(F_k^2+R_k^2)-\tfrac12\operatorname{Tr}(F_k+R_k)^2
=\tfrac12\operatorname{Tr}(F_k-R_k)^2\ge0$$
would then give $E_\Phi(f)\ge\operatorname{Var}_\Phi(f)/8$. The source
proves this conditional implication and names both limits as inputs. The
positive prime-energy construction does not also establish those two
same-map limits. This is where the current global claim remains open.

### 9.3 The ζ(5) formalization: a useful separate result

The user-supplied [mo271/Zeta5 repository](https://github.com/mo271/Zeta5)
proves a statement about the actual Mathlib `riemannZeta 5`. At the reviewed
commit its Comparator CI passes with only `propext`, `Classical.choice` and
`Quot.sound` permitted. The inspected chain combines a positive Gram
determinant, integer-polynomial normalization and a small-value estimate;
it concludes irrationality. The [source review](ZETA5_SOURCE_REVIEW_2026-09-26.md)
records the commit, exact files and independent-rebuild boundary.

Its determinant is a polynomial in the **candidate special value** $X$.
The raw Pólya Hankel characteristic polynomial instead uses the **spectral
variable** $z$ of a positive matrix. These are different constructions.
`HankelConvergenceObstruction.no_hankel_convergence` still rules out scalar
normalization of that raw nonnegative-spectrum characteristic polynomial
toward $\Xi$; it says nothing against the ζ(5) irrationality proof. Reusing
the latter's estimates for RH would require a specified form and transfer,
not the shared word “Hankel.” Chapter 9 now records Tom Blackburn's exact
coefficient reading $-215/24=-(2n_e+1)/(2Z_A)=-(214+1)/24$, alongside
Chapter 7's $215=5(Z_B^2+b)$. Irrationality does not derive the physical
selection of that coefficient.

**Verification scope.** This is a full manuscript/proof-path read with
source-type checks and selected finite computations. Earlier Lean receipts
are identified as such; no new full Lean build or RH proof is claimed.

---

## 10. RH and Yang–Mills from one geometry

Chapters 9 and 15 establish a finite cuspidal graph gap with Deligne floor
$(\sqrt q-1)^2$ at good prime index $q$, and a specified strong-sector
resolvent fixed point. Constructing an interacting four-dimensional SU(3)
measure and identifying its physical Hamiltonian gap remain additional
problems. A lower bound survives a limit only when the relevant operators,
spaces, scale and convergence are defined; arithmetic level growth alone
is not that physical limit.

The RH programme uses related finite arithmetic structures but needs the
same-window global comparison stated in §9. Neither Clay problem follows
from the other finite construction. Their proposed common geometry is a
research interpretation with exact finite ingredients and explicit missing
maps.

*Interpretation.* The extremal-cell picture connects packing, propagation
and arithmetic modes. The Ward mode supplies conserved propagation, while
matter proper time and the colour-generated clock require the separate
Chapter 8 construction. The finite cusp gap and the reality of all zeta
resonances remain distinct mathematical targets. Chapters 4–12 should use
these later ideas only at the status established by their actual sources.

---

## References

- H. Brandt, *Zur Zahlentheorie der Quaternionen*, Jber. Deutsch. Math.-Verein. 53 (1943).
- M. Eichler, *Zur Zahlentheorie der Quaternionen-Algebren*, J. reine angew. Math. 195 (1955).
- A. Pizer, *An algorithm for computing modular forms on Γ₀(N)*, J. Algebra 64 (1980); *Ramanujan
  graphs and Hecke operators*, Bull. AMS 23 (1990).
- P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS 43 (1974).
- M. Deuring, *Die Typen der Multiplikatorenringe elliptischer Funktionenkörper*, Abh. Hamburg 14 (1941).
- Y. Ihara (1966); K. Hashimoto (1989); H. Bass (1992) — the Ihara zeta function.
- A. Weil, *Sur les "formules explicites" de la théorie des nombres premiers* (1952); *Variétés
  abéliennes et courbes algébriques* (1948) — the Rosati positivity; *Sur certains groupes
  d'opérateurs unitaires*, Acta Math. 111 (1964) — the metaplectic/theta sector.
- A. Hurwitz, *Einige Eigenschaften der Dirichlet'schen Functionen F(s) = Σ(D/n)·n^{−s}*,
  Z. Math. Phys. 27 (1882) — the integral representation of ζ(z, a) (the membership formula).
- M. H. Stone (1930); J. von Neumann, *Die Eindeutigkeit der Schrödingerschen Operatoren*,
  Math. Ann. 104 (1931) — uniqueness of the Heisenberg representation.
- M. Viazovska, *The sphere packing problem in dimension 8*, Ann. of Math. 185 (2017); CKMRV,
  dimension 24 (2017). Lean formalization: the SpherePacking library (sorry-free), vendored.
- V. Elser, N. J. A. Sloane, *A highly symmetric four-dimensional quasicrystal*, J. Phys. A 20 (1987).
- C. M. Bender, D. C. Brody, M. P. Müller, *Hamiltonian for the zeros of the Riemann zeta
  function*, Phys. Rev. Lett. 118 (2017); arXiv:1608.03679 (2016).
- A. Connes, *The Riemann Hypothesis: Past, Present and a Letter Through Time* (Feb 2026) — Fact
  6.4, Theorem 6.1, §§5–7; A. Connes, C. Consani, H. Moscovici — the prolate operator papers.
- D. Slepian, H. O. Pollak, *Prolate spheroidal wave functions I*, Bell Syst. Tech. J. 40 (1961).
- B. Rodgers, T. Tao, *The de Bruijn–Newman constant is non-negative*, Forum Math. Pi (2021).
- M. R. Murty, K. Sinha, *Effective equidistribution of eigenvalues of Hecke operators*,
  J. Number Theory 129 (2009).
- K. Ono, H. Saad, *Some Eichler–Selberg trace formulas*, Hardy–Ramanujan J. (2023).
- L. Boyle, K. Finn, N. Turok, *CPT-symmetric universe*, PRL 121 (2018); L. Boyle, N. Turok,
  V. Vaibhav, arXiv:2509.09346 (2025) — the anomaly-cancellation content (12, 48, 36).
- F. Tamburini (2025); S. Hartnoll (2025) — independent arrivals at the xp/spectral-triple operator.
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* I/II — Stone's theorem,
  strong-resolvent convergence, Trotter–Kato.
- J. H. Conway, D. A. Smith, *On Quaternions and Octonions* (2003) — the icosian ring ≅ E₈.
- Full v1 reference list retained in the repository copy of v1.

*Repository: all scripts (45–86), receipts (`_out/*.json`), the working ledger (`proof.md`), the
results announcement (`ANNOUNCEMENT.md`), and the dependency maps (`rh_core`,
`rh_dependency_graph`) accompany this paper.*
