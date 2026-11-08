# V110 — subdimensions, signed junctions, and desert transport

2026-10-29. This session follows the owner's instruction to discover from the
project's objects, with no web survey. It constructs new objects and identities
for this research ledger; it makes no claim of worldwide priority. The desert
gate remains open. Original experiments and the `branch/` input corpus are
unchanged.

The main advance is that the half and eighth levels now have an explicit
internal structure: **three quarter-level branches, an integer signed junction
missed by all three branches, and a first angular degree at which full-shell
prime transport is noncommutative.** Exact reassociation also transfers the
small input primes into a larger field-norm prime. Quantitative frequency gaps
put a cost on resolving these objects at height t.

## 1. The three quarter-level branches and their missing coordinate

Use the existing octavian lattice O=P₃⁻¹ in K=Q(i,√2,√3). Ordinary field
conjugation and octonion conjugation are different maps. For w≠0 write

    n=N_oct(w),   z=w·conjugate_K(w)=n+b√2+c√3+d√6.

The explicit lattice basis gives n∈Z, 2b∈Z, 3c∈Z, 6d∈Z. Its four positive
place moduli have mean n. Define

    B₂=n²−2b²,    B₃=n²−3c²,    B₆=n²−6d².

Pairing the four place moduli in each of the three ways proves

    √n ≥ B_D^(1/4) ≥ N_K(w)^(1/8),     D=2,3,6.

These are norms of half-traces to the three real quadratic subfields. Top
equality means the retained coefficient is zero; bottom equality means the
other two coefficients are zero. All eight masks of the three top equalities
occur already among the cached energy-free norm-2 by norm-3 products.

The three B's determine the squares of b,c,d, but leave a signed coordinate:

    C(w)=36bcd ∈ Z.

It is invariant under the field's Galois group. Set
S=2b²+3c²+6d² and P=6b²c²+12b²d²+18c²d². Then

    N_K(w)=n⁴−2n²S+S²−4P+(4n/3)C(w).

Thus fixed (n,B₂,B₃,B₆) permits at most two field norms, distinguished by
the sign of C. Both occur in O. Two norm-3 octavians have respectively

    z₋=3+½√2+⅓√3−½√6,      N_K(w₋)=241/9, C(w₋)=−3,
    z₊=3−½√2+⅓√3−½√6,      N_K(w₊)=457/9, C(w₊)=+3,

while both have (B₂,B₃,B₆)=(17/2,26/3,15/2). The primes 241 and 457
therefore give different eighth-level clocks with identical quarter-level
clocks. Full lattice coordinates and membership certificates are in
`dimensions/ROOT_JUNCTION.md` and `TransportCertificates.lean`.

The scaled field norm J(w)=9N_K(w) is an integer. Opposite orientations in
one quarter fiber satisfy

    J(w)−J(w′)=24n C(w).

Hence the quarter data determine J modulo 24n. In the example,
457−241=216=24·3·3 and both are 25 modulo72. J is the scaled norm, not
necessarily its numerator in lowest terms. C is a lift-level invariant;
no descent to the old prime null-point classes is asserted.

## 2. The signed junction survives the full shell

For S_n={w∈O:N_oct(w)=n}, the following identities hold on paper:

    Σ_{w∈S_n} C(w)=96 n³ σ₃(n),
    Σ_{w∈S_n} N_K(w)=(256/21)(6n⁴σ₃(n)+τ(n)).

Here τ(n) is the coefficient of q^n in Δ=q∏(1−q^m)^24. The proof uses
harmonic decomposition, the E8 theta identity, and harmonic theta modularity
already used in the project. The degree-6 cubic statistic has no surviving
nonconstant harmonic shell average; the degree-8 field norm has precisely
one, in weight12. The unit shell fixes its coefficient to256/21.

This is an exact magnitude-weighted signed statistic, not a claim that
positive signs outnumber negative signs. It addresses the all-lifts issue:
the junction is visible without choosing representatives. The identities
are independently reviewed and checked exactly on every cached full shell
n=1,2,3,5 (240,2160,6720,30240 lifts). See `SHELL_MOMENTS.md` and
`dimensions/MOMENT_REVIEW.md`. Their general modular inputs have not been
formalized by the new Lean bundle. Positive-power moments alone do not bound
the oscillatory desert clock.

## 3. The fourth field-norm moment is the first interacting moment

For the unnormalized full-shell operators

    (T_m f)(y)=Σ_{x∈S_m} f(x⋆y),

we found the first angular degree at which noncommutativity is visible:

    [T_m,T_n]f=0 for every polynomial f of degree<32,
    [T₂,T₃](N_K⁴)≠0.

In particular N_K, N_K², N_K³ cannot detect this interaction, but N_K⁴
does. This is a theorem about field-norm powers; it is not the fourth
moment of the eighth-root radius itself.

Two ingredients prove the lower-degree statement. First, Moufang gives
U_u T_m U_u=T_m for each norm-one unit u, where U_u f(y)=f(u⋆y).
Summing over units and their inverses proves [T₁,T_m]=0 on all functions.
Second, the harmonic theta coefficients of angular degree k have weight
4+k. Below weight36, the first two Fourier coefficients determine the cusp
form. Thus all shell operators on these harmonic spaces lie in the span
of the central T₁ and T₂, and commute. Harmonic decomposition extends this
to all polynomials of degree below32; radial factors contribute symmetric
powers of mn to the two orderings.

Degree32 actually occurs. At the norm-5 octavian

    y=(−6,−9,−8,3,12,−3,6,−1)/12

in the usual eight-coordinate basis, the exact certificate is

    12³² [T₂,T₃](N_K⁴)(y) ≡39444 (mod65537).

A complete exact integer accumulation further gives

    [T₂,T₃](N_K⁴)(y)=−75862591303738982400000.

A homogeneous harmonic witness separately gives residue17098. Each
ordering includes every one of2160·6720=14515200 pairs; there is no
sampling or floating reduction. Both the harmonic and field-norm-power
modular certificates were independently reproduced directly from the
original Lean multiplication table, including shell membership, cardinality
and overflow checks. The exact integer agrees with the independent residue.
After probability normalization and bounding the observable by1, the
fourth-moment difference at this point is about−1.21413·10⁻⁸. Nonzero does
not mean a useful transport amplitude has already been established.

The first interaction has a particularly simple arithmetic law. Put

    b_n=[q^n](Δ²E₄³),     c_n=[q^n](Δ³),
    κ(m,n)=b_m c_n−c_m b_n.

Then on degree32 polynomials,

    [T_m,T_n]f=κ(m,n)[T₂,T₃]f.

Every pair therefore couples through one common nonzero operator, with a
signed integer coefficient. For example κ(2,3)=1, κ(2,5)=2484,
κ(3,5)=−7442432 and κ(5,7)=4549713371136. This is defined by entire
shells and has no representative ambiguity. It is an antisymmetric
coupling, not a permutation sign or an asserted reciprocity character.
It also obeys the exact four-label constraint

    κ(a,b)κ(c,d)−κ(a,c)κ(b,d)+κ(a,d)κ(b,c)=0.

The decomposition follows from the weight36 basis ΔE₄⁶, Δ²E₄³, Δ³;
the central coefficient leaves only two noncentral operators. The first
three coefficients fix B=T₂−1416T₁ and C=T₃−672T₂+108900T₁. See
`clock-transport/ANGULAR.md` and `dimensions/ANGULAR_REVIEW.md`.
The cutoff proof uses standard harmonic-theta inputs already present in
the project, not a web search or a newly claimed Lean formalization.
`AngularKernel.lean` formalizes the kernel's alternating, reconstruction
and four-label identities and the displayed integer evaluations.

This pinpoints an observable that sees the full-shell interaction. It
still needs a noncentral connection to height and an amplitude estimate;
merely multiplying each T_p by p^(−it) leaves the old scalar-clock issue.

## 4. Reassociation genuinely changes the prime content

The energy-free inputs

    x=(2√3+i√6)/3,    y=1+i√2,    z=1+2i

have octonion norms2,3,5. Their two parenthesizations have the same octonion
norm30 but different field norms:

    L=(x⋆y)⋆z=(−2+i)√6,                   N_K(L)=30⁴,
    R=x⋆(y⋆z)=(2/3)√6+i((8/3)√3+√6),    N_K(R)=2⁴·97².

At the radius-clock level the reassociation links the half clocks of3 and5
to the quarter clock of97 after cancelling the common2. Its field-divisor
change is 2[97]−4[3]−4[5]. This detects association where permutation parity
could not.

More generally keep the full rational prime-valuation vector

    A(w)=4 div(N_oct(w))−div(N_K(w)),
    T(x,y)=A(x⋆y)−A(x)−A(y).

The associativity defect of T is exactly div(N_K(R))−div(N_K(L)); its
logarithm divided by4 in this example is ½log(97/225). This is a lift-level
transfer law. Closed paths of reassociations telescope, so it is not claimed
to be nontrivial topological holonomy or a three-prime residue symbol.

There is also a universal selection rule:

    9N_K(w)=r²d,    d squarefree,    p|d ⇒ p≡1 (mod24).

It follows from ideal integrality and residue degrees in Q(ζ₂₄), including
the ramified primes2,3. Only completely split primes enter the primitive
eighth-root part. In the complete cached energy-free (3,5) fiber, 10112 of
18432 products have d>1. One output is N_K(w)=361561/9, occurring128 times;
361561 is prime. The denominator matters: the valid reach bound is
9N_K(w)≤9n⁴. Proofs and exact witnesses are in `norm-transfer/NOTE.md`.

## 5. A height-dependent resolution scale inside the desert

Define the radius defect

    δ(w)=½log n−⅛log N_K(w) ≥0.

The coefficient lattice and the three quarter inequalities imply

    δ(w)>0 ⇒ δ(w)≥1/(24n²).

The exponent2 is sharp: w_k=k+√2+i(k−1−√2) has
n_k=2k²−2k+5, z_k=n_k+2√2, and δ(w_k)∼2/n_k².
Opposite nonzero orientations at the same quarter data have frequency
separation at least1/(3n³).

For a probability-weighted family with n≤M, triangular filtering over
[t−H,t+H] projects the relative clock onto its zero-energy component with
error at most2304M⁴/H², uniformly in the center t. The corresponding
two-orientation filter has error at most36M⁶/H². At M≤(log t)^B and
H=t^α, 0<α<1, these errors tend to zero explicitly. These are controlled
spectral projectors for the subdimension clocks, not pointwise estimates
of the prime magnetization G_X(t). The broad filter window cannot replace
the gate's single-height requirement.

The arithmetic also identifies a possible depth range. A k-fold product
of inputs of norm≤X has n≤X^k and output prime divisors≤9X^(4k).
Writing k≈λ logt/logX, reaching prime scale t requires λ≥1/4, whereas
the guaranteed sublinear filter bounds require λ<1/2 for total energy and
λ<1/3 for the signed junction. Thus the compatible bands are

    1/4≤λ<1/2 (energy),       1/4≤λ<1/3 (signed junction).

These compare necessary reach with sufficient resolution bounds; they do
not prove that the required large primes occur or that their amplitudes
remain useful. See `clock-transport/TRANSPORT.md` for the full derivation.

## 6. Coverage and the precise remaining desert obligation

Energy-free lifts alone cannot represent primes p≡23 mod24: their relative
norm valuations at these primes are even. Keeping excursions through
energy-bearing states restores every prime clock. The exact inverse return

    conjugate_oct(x)⋆(x⋆y)=p y,     N_oct(x)=p

changes the half-radius by p, hence carries the original clock p^(−it).
There are exactly |S_p| such returns in the double full-shell sum. Under
probability normalization their weight is1/|S_p|=1/[240(1+p³)]. Under
square-root normalization the weight is1 but the trivial operator norm is
√|S_p|. Coverage is therefore proved; a useful amplitude estimate is not.

The surviving construction must retain the signed junction and nontrivial
excursions while controlling normalized transport at the same center height.
It needs both a prime-clock coefficient comparable to log p/√p and an
operator or matrix-coefficient bound strong enough for the desert gate.
Neither is smuggled into the identities above. The new arithmetic supplies
explicit observables, selection rules, and resolution/depth scales on which
that estimate can now be tested.

## 7. Validation and formal scope

- The exact quarter-branch and coefficient-grid checks cover all78336
  cached energy-free ordered products in the five recorded domains.
- The (3,5) transfer fiber, all36 quadratic-form coefficients, reassociation
  example, and paired norm-3 example have independent exact checks.
- The four full-shell moment checks use an independent expansion of Δ.
- The angular certificate includes complete shell checks and an independent
  multiplication-table replay; the exact modular nonzero value is a
  finite certificate, separate from the general paper proof of the cutoff.
- `certificate_bundle.lean`, built from the unchanged project
  `Octavians24.lean` and the four new source files, passes Lean4.28 with
  **20 audited declarations, no errors or warnings, no sorry, no new axioms,
  and no raised limits**. Axioms are subsets of
  [propext, Classical.choice, Quot.sound]; see `lean_check.log`.
- These Lean declarations cover quarter inequalities, the logarithmic gap
  implication, integer-energy arithmetic, junction identities, and concrete
  membership/norm/reassociation certificates, and the integer kernel's
  alternating and Plücker identities. They do not formalize the
  harmonic-theta theory, ideal factorization, filter integration, shell
  enumeration, or the entire desert argument. Paper proofs and finite exact
  computations are labeled separately in the linked notes.

No RH or desert-gate proof is claimed.
