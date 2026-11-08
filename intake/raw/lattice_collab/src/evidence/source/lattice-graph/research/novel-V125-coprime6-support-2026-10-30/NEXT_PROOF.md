# Next arithmetic link: profile integrality forces scalar-part integrality

Status: **open**, with exact external evidence. V125 now supplies the
all-lattice denominator bridge and the actual integer-scalar-part pairing.
Do not repeat their proofs, V124's29million-path scan, or the rejected
2-adic-only/input1-only shortcuts.

## Smallest missing link

Let x∈S₂, z∈S₃ in the original physical octavian lattice. For either order,
let F be the degree-eight profile after its two normalized left rotations.
Prove the sufficient arithmetic implication

    (∀ v∈O, ∃ k∈ℤ, 9 F(v)=k) ⇒ (∃ p∈ℤ, (x⋆z)_0=p).       (P)

The right side is the **octavian scalar coordinate0**, not the real part at
a complex embedding of K. A stronger finite-input version is sufficient:
replace the premise by its eight instances v=physicalVec(octB j). V124's
complete external cached scan supports that stronger version, but supplies
no Lean canonical-shell completeness proof.

Alternatively prove the direct needed version: for every n≥1 coprime6,
each actual equality between either mixed source sphere profile and an
ordered(n,n) return profile implies integer scalar part. V125
`mixed_profiles_coprime6_integral` already supplies the left side of(P).
Do not hide(P) as an unproved premise of a completed support theorem.

## Route from (P) to the original target

For integer p, V125 `IntegralSandwichDomain m p` consists of actual norm2
and norm-m pairs with scalar part p. The proved `sandwichShellEquiv` sends

    (x,z) ↦ (conj(x), p*x−conj(z)),

preserves p and shell membership, and interchanges the two orders while
preserving the entire normalized transformation. `signedSandwichEquiv`
reverses signs and `signedSandwichMap_test_cancel` proves pair cancellation.

After(P), prove the literal full finite-sum target for each actual(n,n)
profile G, n≥1 and coprime6:

    Σ_(x∈S₂,z∈S₃) ([Q∘R_z∘R_x=G] − [Q∘R_x∘R_z=G]) = 0.   (T)

Exclude paths outside the integer-scalar domain by(P), and reindex those
inside it using the proved involution. Handle the finite union over p without
assuming a new infinite sum. Match the literal V114 calibration definition
and its source/return normalization to conclude a_n=0. Probability and
square-root shell factors are distinct but share the zero raw numerator.

## Discovery inputs to reuse

- V124 `coprime6-certificate.json` records all576 passing cached paths and
 144balanced full matrices, independently checked. Preserve both signs and
 factor labels even after pairing; interior insertion can distinguish them.
- V125 `discovery/structure.py/json` gives the explicit288mate bijection,
 recomputed full matrices, and eight orthogonal norm2 axes (16antipodes).
 Positive survivors are16×18; negative factors use48norm3 lifts.
- The frame C=X W B/144 has determinant1 and its columns lie in standardE8.
 This suggests norm-shell classification via integer/half-integer coordinate
 patterns. It is an external algebraic observation requiring Lean suppliers
 if used. Do not assume a cached list exhausts the canonical shell.
- The two shortcuts are disproved externally: 114688 odd-trace paths pass
 only the2-adic basis test;368odd-trace norm6 vectors pass only the input1
 integrality test. Both denominator primes and adequate input information
 must remain until a stronger argument justifies a reduction.
- The user fusion identity is already `Generations.fusion_real/fusion` in
 Lock24, with saved verified scope. Its commutative field product is distinct
 from ⋆; any use toward(P) needs an explicit proved connection.

First inspect the full original scalar/norm polynomials and the saved frame
for a finite congruence argument or a structural reason for(P). Prefer an
actual-coordinate theorem over importing29million unchecked cases. A finite
certificate is acceptable only with kernel-checked coverage of the intended
shells, no custom axioms/native shortcuts/raised limits. Keep default Lean
infrastructure available; do not replace discovery by a literature survey.

## Scope and release

(T) would constrain this fixed reader for prime powers with base≥5. It does
not prove the signed gate bound or exclude other sources/retained histories/
growing carriers. Preserve actual height, every prime power, original weights,
taper and exact cutoffs. Uniform transfer, signed control and RH implication
remain distinct. Use a fresh bounded agent, independent review and reproducible
release; update the minimal dependency graph and coordinator before yielding.
