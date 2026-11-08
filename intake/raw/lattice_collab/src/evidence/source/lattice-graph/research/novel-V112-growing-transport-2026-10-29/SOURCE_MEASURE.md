# The interacting prime pair as a signed geometric source

This is a new project object derived from V112's phase charges and V111's
independently checked prime-log derivative. It does not assume a desert gate
estimate. Differential and distributional statements below are paper proofs;
the nonzero arithmetic input is the existing exact V111 certificate.

Use probability measure μ on S7, and probability measures ν_j on the four
great S5s Z_j={z_j=0}. Put ν=Σ_j ν_j, Q=256∏|z_j|² and φ=−log Q/8.
The phase is locally integrable and square integrable. The charge theorem is

    Δφ=6μ−(3/2)ν.                                          (1)

One can prove this one coordinate at a time: Δ(−log|z_j|²/8) has regular
part3/2 and singular part−(3/2)ν_j. Thus intersections introduce no separate
charges. See `spectrum/SPECTRUM.md` for the tubular Green proof.

For a norm-p shell S_p, let

    P_p f(y)=|S_p|^(−1) Σ_(x∈S_p) f((x/√p)⋆y).

Every term is an orthogonal rotation. The inverse of L_(x/√p) is
L_(bar(x)/√p), and octonion conjugation permutes S_p. Consequently P_p is
self-adjoint, preserves constants and spherical mean, and commutes with Δ.
These are the probability operators; they are not the sqrt-shell operators
B_p used in `readout/`.

Define the commutator, its phase potential, and its source by

    C_pq=[P_p,P_q],   W_pq=C_pq φ,   D_pq=C_pq ν.             (2)

Operators on distributions are extended by the adjoint convention
⟨Tη,f⟩=⟨η,T* f⟩. In particular C_pq* =−C_pq, so
⟨D_pq,f⟩=−⟨ν,C_pq f⟩. The source is a finite signed combination of
probability measures on rotated great S5s, with rational coefficients.
This definition retains every lift and both multiplication orderings.

Commuting C_pq through (1) gives the exact Poisson relation

    ΔW_pq=−(3/2)D_pq,    ∫W_pq dμ=0,    D_pq(S7)=0.        (3)

It is crucial that the source has signs. Its zero total mass does not give
positivity, cancellation at a selected height, or a scalar prime-sum bound.

## A rigorously nonzero source, with no subspace enumeration

At the V110/V111 witness

    y=(-6,-9,-8,3,12,-3,6,-1)/(12√5),

the exact finite response is F(t)=C_23(e^(itφ))(y). Every argument of Q in
this finite sum is a nonzero arithmetic field element, so φ and W_23 are
smooth in a neighborhood of y. Differentiating the finite sum gives

    F′(0)=i W_23(y).                                       (4)

V111 independently replayed all14,515,200 paths in each ordering. Its
signed rational logarithm product has prime5 valuation30, and hence is not1
by unique factorization. Thus F′(0)≠0 exactly, and W_23(y)≠0.

If D_23 were zero, (3) would make W_23 a harmonic distribution on the
compact sphere. The spherical harmonic expansion then leaves only its
constant component, which is zero by its mean. This contradicts the smooth
nonzero value at y. Therefore

    D_23 ≠ 0.                                             (5)

This proves that the full arithmetic pair interaction has a nonzero signed
source on a finite union of real codimension-two subspaces. No enumeration
of those subspaces or choice of prime representatives is needed.

## Angular invisibility and the surviving singularity

V110 proves that C_pq annihilates every spherical polynomial of degree<32.
By the adjoint definition, D_pq consequently annihilates every such test
polynomial. Thus D_23 is a nonzero signed geometric measure with all angular
moments below32 equal to zero. The first nonzero degree of this particular
source has not been located: this statement is a lower cutoff, not an
assertion that its degree32 component is nonzero.

For each harmonic degree k≥1, (3) also gives

    Π_k W_pq = (3/[2 k(k+6)]) Π_k D_pq.                    (6)

The formula is understood distributionally when necessary. It identifies
the prime-phase interaction as the mean-zero potential of its signed source.

The exact finite symmetry also acts here. Let H be the subgroup preserving
Q, equivalently permuting its four complex coordinate planes. Then φ and
ν are H-invariant. The projective triality identity from `operators/`
makes every C_pq equivariant under the entire unit rotation group. Hence
W_pq and D_pq are exactly H-invariant. A single shell transports an
H-invariant state to a τ(H)-invariant state; two shells restore H-invariance.
This is a stabilizer transport rule, not a positivity or amplitude bound.

There is a useful local consequence of (5). Collect the finitely many
identical great S5 measures in D_23. At least one distinct S5 has a nonzero
coefficient. A point on that sphere can be chosen away from all the other
distinct spheres: each intersection is a proper lower-dimensional subset.
Near such a point, the finite rotated-log expression for W_23 has a nonzero
multiple of log r plus a smooth function, where r is the normal radius.
The squared gradient therefore has a divergent transverse integral
proportional to ∫_0^ε dr/r. Hence

    W_23 ∉ H1(S7).                                        (7)

The commutator removes all low angular moments but does not remove this
boundary singularity. This restricts arguments that require a finite global
Dirichlet energy of W_23; it is not a general obstruction to the desert gate.

## Provenance and scope

- Phase/charge theorem: `spectrum/SPECTRUM.md` in this run.
- Exact derivative: `../novel-V111-height-coupling-2026-10-29/clock/NOTE.md`,
  `clock/log_derivative.json`, and the independently replayed histogram.
- Low angular annihilation: V110's reviewed harmonic-theta and Moufang proof.

The new object is the signed source D_pq and its exact potential relation.
There is no claim of a new worldwide theorem classification, a positive
source, a proof of RH, or a completed scalar readout estimate.
