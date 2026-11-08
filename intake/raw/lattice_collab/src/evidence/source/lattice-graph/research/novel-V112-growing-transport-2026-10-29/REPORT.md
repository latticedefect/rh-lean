# V112 — the desert clock's sources, symmetry sectors, and growing carrier

2026-10-29. Continued the owner's discovery program locally, with no web
survey. This run produces an exact geometric source for prime interaction,
a complete linear-height angular spectrum, and a constructive all-prime
carrier with quantified scalar extraction cost. The desert gate remains
open. “New” here means newly established in this project, not a claim about
worldwide priority.

## 1. Prime interaction has a nonzero signed subdimension source

On the unit sphere in the four complex embeddings put

    U_j=|z_j|²,  ΣU_j=1,  Q=256∏U_j,  φ=−log Q/8.

The actual field-norm clock is g_t=e^(itφ). Let ν_j be probability measure
on the great S5 given by z_j=0, and μ spherical probability measure. Then

    Δφ=6μ−(3/2)Σ_j ν_j.                                    (1)

This is an exact distributional identity. The proof applies tubular Green
to each logarithm separately, so the lower-dimensional intersections
introduce no additional charges. The regular part and the four singular
parts have total mass zero.

Let P_p be the probability average over every norm-p octavian lift and
C_pq=[P_p,P_q]. Define

    W_pq=C_pq φ,   D_pq=C_pq(Σ_jν_j).

The operators commute with Δ and kill constants under the commutator.
Consequently

    ΔW_pq=−(3/2)D_pq,    ∫W_pq=0,    D_pq(S7)=0.             (2)

**D_23 is nonzero.** V111's independently reproduced exact logarithmic
derivative has prime5 valuation30. Since F′(0)=iW_23(y) at the arithmetic
witness, W_23 is nonzero. A zero source would make it a mean-zero harmonic
distribution on the sphere, hence zero, a contradiction.

Thus the arithmetic pair interaction is a nonzero signed measure on a
finite union of rotated great S5s. Every angular moment below32 vanishes,
by V110's universal low-degree commutation theorem. Its potential retains
a logarithmic singularity and is not in H1: a surviving S5 coefficient
gives a transverse squared-gradient integral proportional to ∫dr/r.

This is a concrete object in the subdimensions, with an arithmetic
nonvanishing certificate. Its first nonzero angular degree is at least32;
we have not proved it is exactly32 for this source. The measure is signed,
and (2) supplies no scalar prime-sum inequality by itself.

Proof and conventions: `SOURCE_MEASURE.md`; independent review:
`operators/REVIEW-spectrum-source.md`.

## 2. The actual height clock has a complete angular distribution

V111 proved that retaining clock mass requires angular degree proportional
to height. V112 determines the complete limiting law and proves sufficiency.
For spherical harmonic projectors Π_k,

    Σ_k ||Π_k g_t||² δ_(k/t)  →  law(ρ),
    ρ=(1/4)√(Σ_j1/U_j−16),  U~Dirichlet(1,1,1,1).          (3)

In particular,

    lim_(t→∞)||Π_(≤Ct)g_t||² = F(C)=Pr(ρ≤C).

The CDF is continuous and strictly increasing from0 to1. Every fixed
retained-mass fraction therefore has a finite, positive, linear-in-height
cutoff. An explicit conservative bound is

    F(C) ≥ (C²/(1+C²))³.

For example C>5.2893 eventually retains at least90% of the mass. This is a
sufficient constant, not the exact90% quantile and not a finite-height
error estimate. The exact endpoint laws are

    F(C)~(π/2)C³ near0,    1−F(C)~3/(4C²) at infinity.      (4)

The second moment diverges. Correspondingly g_t is not in H1 for nonzero
t. The proof of (3) uses smooth cutoffs away from the singular sets, exact
Laplacian conjugation and compact moment determination, then removes the
cutoffs uniformly in L2. It never assumes a false global operator-domain
identity for g_t.

There is also an exact phase-gradient flow. For its parameter u,

    U_j(u)=1/4+e^(2u)(U_j(0)−1/4).                         (5)

The parameter u is distinct from clock height t. At norm1 it scales the
three field-modulus imbalances b,c,d by e^(2u), the quarter-branch losses
by e^(4u), and the signed junction C=36bcd by e^(6u). Thus the phase flow
preserves the cubic orientation, the vanishing masks and the ratios of
nonzero quarter losses until it reaches a coordinate boundary.

Full paper proof and exact symbolic checks: `spectrum/SPECTRUM.md`.

## 3. Triality gives an exact symmetry rule at every angular degree

The 240 unit left rotations generate the finite group G=W(E8)^+ of even
root-reflection products. This follows from the Moufang word identity and
the reflection formula D_u=L_uR_u=r_u r_1. A chamber argument supplies the
root-lattice isometry identification; no finite-group enumeration or
character classification is used.

On the projective quotient Gbar=G/{±I}, sending each generator L_u to
L_u^−1 in the same word order defines an involutive automorphism τ. The
central quotient is essential: an exact seven-unit word, followed by−1,
has triality triple(I,−I,−I), disproving the unprojectivized version.

For the genuine action ρ(g)f=f∘g^−1, every spherical shell sum T_n obeys

    ρ(g)T_n=T_nρ(τg).                                     (6)

Thus a shell connects only τ-paired representation types. Every even
product of shells, including every commutator, is G-equivariant. These
identities hold in all angular degrees. The unit-shell E=T_1 has central
square E². On its nonzero support, sign(E) removes the twist, leaving
ordinary equivariant operators on growing multiplicity spaces.

The finite-group invariant projector P_G commutes with every shell and
is the operator-norm limit of(E/240)^r, uniformly over angular degree.
The proof gives an explicit, very crude finite diameter-based rate. This
does not bound the growing multiplicity operators or establish a useful
prime-sum bound.

Proof and original-table certificates: `operators/OPERATORS.md`.

## 4. The symmetry projection retains the real clock and its angular scale

Let H={g∈Gbar:Q∘g=Q}. This is a finite, precisely defined phase stabilizer;
we have not enumerated it. Then

    ||P_G g_t||² → a=|H|/|Gbar| >0.                        (7)

Unequal phase translates have nonconstant real-analytic phase difference.
Their cross inner products tend to zero by absolute continuity of the
phase-difference distribution and the Riemann–Lebesgue lemma. Equal phase
translates give exactly the stabilizer contribution in (7).

The stronger joint statement is that the angular measure of P_G g_t tends
to a times the law in (3). After normalization, the invariant clock has
the same limiting angular distribution as the original clock. Thus the
all-degree invariant sector retains positive mass and still requires
linear angular resolution. The finite symmetry projection and a fixed
angular cutoff have different effects.

More generally, the sector for any irreducible character χ has limiting
mass

    b_χ=dim(V_χ)·dim(V_χ^H)/[Gbar:H],

and its angular measure tends to b_χ times the same law(ρ). The sector
weights sum to1. Finite symmetry and scaled angular degree therefore have
an asymptotic product distribution. This locates the actual clock in
the representation sectors connected by the shell rule(6), without a
character-table computation or an assumption of prime independence.
If b_χ=0, that sector is identically absent at every height because the
clock is exactly H-invariant. Geometrically, H consists of the elements
of Gbar permuting the four complex coordinate planes: unique factorization
of Q into four rank-two real quadratic forms proves this description.

This links the actual height-dependent state to the exact shell symmetry.
It gives no convergence rate and does not show that the prime commutator
is nonzero on that retained invariant component. Proof:
`spectrum/INVARIANT_SPECTRUM.md` and `operators/OPERATORS.md`.

## 5. A constructive all-prime carrier, with the scalar cost exposed

For primes p≤X define the square-root-normalized spherical operator

    B_p f(y)=r_p^(-1/2)Σ_(x∈S_p)f((x/√p)⋆y),
    r_p=240(p³+1).

For even K≥144X³ use the even angular band32..K. Its reproducing kernel is

    R_K(u,v)=C_K^4(⟨u,v⟩)−C_30^4(⟨u,v⟩),
    d=dim W_K=binom(K+7,7)−binom(37,7).

Arithmetic polarization separates distinct projective lift directions by
sin²θ≥1/(4X²). A direct Gegenbauer integral estimate makes the full
arithmetic kernel Gram matrix differ from identity by norm<1/10. Its
entries are exact rationals; the construction chooses no prime lifts.

For the unit kernel state e centered at1,

    (9/5)Σ_p|c_p|² ≤ ||Σ_p c_p B_p e||² ≤ (11/5)Σ_p|c_p|² (8)

for every complex coefficient vector. In particular this gives square-root
size for the vector sum at every prime-clock phase c_p=w_p p^(−it).
All antipodal lifts retain their original multiplicity. This estimate
uses separation and kernel localization; nonassociativity is not required
for this particular construction.

Every finite target response vector a can also be recovered exactly:

    (B_p g_a)(1)=a_p  for every p≤X.

If H_K is the shell-packet Gram matrix, the minimum-norm solution satisfies

    ||g_a||²=a*H_K^−1 a/(2d),
    (5/11)||a||² ≤ ||evaluation_1||²||g_a||² ≤ (5/9)||a||². (9)

The prime shell operators are therefore linearly independent on this
growing band. The fixed-H32 common-reader obstruction is overcome.
Every complete-shell packet is G-invariant, so the output family B_p e
and the minimal reader g_a already lie in the invariant sector. The seed
can be replaced by its invariant projection without changing any B_p e.
Thus this construction connects directly to the symmetry sector whose
actual clock mass survives in(7).
However, a_p=1 costs order√π(X) under this canonical scalar reader.
Increasing K shrinks the state norm and increases the evaluation norm by
matching factors. Vector cancellation alone does not remove that cost.
The lower bound is for this explicit reader scheme, not every possible
reader or natural height-dependent state.

The invariant refinement also exposes its constant. Let β=||P_G e||².
The unit-root inner-product counts give

    β=[1+56R_K(1/2)/d+63R_K(0)/d]/120 → 1/120.

Here R_K(s)=C_K^4(s)−C_30^4(s). For this centered state,
P_G e=(T_1/240)e exactly. Restricting evaluation to the invariant band
changes the reader's squared cost from a*H_K^−1a/2 to βa*H_K^−1a/2.
This improves the fixed constant, while retaining the√π(X) growth for
a_p=1. It does not supply a height-dependent saving.

Within any fixed desert scale X≤(log t)^A, the required144X³ is eventually
much smaller than t. Thus the finite prime data can be resolved well within
the angular range required by the actual clock. The constructed state is
not identified with the field clock. The missing relation is a controlled
scalar extraction tied to that natural height state.

Full proof: `readout/NOTE.md`. Independent review:
`spectrum/REVIEW-readout.md`.

## Validation and the next precise obligation

The four bounded exact scripts pass. The unit audit re-reads the original
Lean multiplication table, checks all240 units and1,920 Moufang matrix
instances, computes the middle nucleus by exact rank, and certifies the
projective obstruction. No large group search or height sweep was used.

`GeometryCertificates.lean` and `certificate_bundle.lean` contain14 scoped
algebraic declarations. Lean4.28 checks them with no errors, warnings,
sorry, new axioms or raised limits. They certify rational phase identities,
flow scaling, charge balance, twisted-commutator algebra and frame constants.
The analytic spectral, distributional, representation and frame theorems
remain separately identified, independently reviewed paper proofs.

The useful next obligation is now concrete: obtain a one-height scalar
comparison from the actual clock's surviving symmetry sectors or signed
source, retaining ordinary prime weights without the canonical√π(X)
extraction cost. We have an exact source, the correct growing angular scale,
an all-degree symmetry rule, and a controlled vector carrier. We do not
yet have the inequality that converts them into the desert gate.
