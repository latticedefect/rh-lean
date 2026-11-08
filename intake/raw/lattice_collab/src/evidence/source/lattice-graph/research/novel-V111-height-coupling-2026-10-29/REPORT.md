# V111 — the actual height clock, and the angular scale it requires

2026-10-29. Continued from V110 at the owner's request. No web search was
used. The constructions below are new to this working project; there is no
claim of global novelty. The desert gate remains open.

**The actual real-height clock detects the octavian interaction. Its
degree32 component is nonzero at every nonzero height, but decays. The
clock's angular resolution must grow with height: every cutoff K=o(t)
loses asymptotically all its spherical L² mass.** A separate exact discrete
calculation shows persistent commutator response at high heights, and a
finite-dimensional estimate locates that persistence beyond every fixed
polylogarithmic angular cutoff.

## 1. From a fourth moment to the actual clock

Write n=N_oct(w) and

    Q(w)=N_K(w)/n⁴,      g_t(w)=Q(w)^(−it/8).

Thus N_K(w)^(−it/8)=n^(−it/2)g_t(w): the ordinary half-radius clock
times the imbalance clock. For arithmetic w≠0, 0<Q≤1. On the continuous
sphere, Q=0 only on a measure-zero set.

Let P_p be the probability-normalized full-shell operator and retain the
existing norm-5 witness y from V110. The complete two-order comparison gives

    F(t)=[P₂,P₃]g_t(y)
        =Σ_a (c_a/362880) exp(−it log(a/7290000)/8).

The signed measure has10845 nonzero atoms, a=9N_K(w), from14515200 paths
in each order. The root independently replayed every path using the original
Lean multiplication table and a different quadratic-subfield norm formula.
Every atom and coefficient agrees; see `verify_clock.py` and
`clock_independent.json`.

The first four Mellin moments (degrees0 through3) vanish, but the real-height
response starts at first order: F(0)=0 and **F′(0)≠0**. Exact factorization
of the signed product gives prime5 exponent30, so unique factorization
proves the logarithmic derivative is nonzero without numerical log tests.

The exact long-height statistics are

    mean F = 1/181440,
    mean |F|² = S = 30739/65840947200,
    RMS = approximately0.000683277048.

There is also a uniform-center bound, valid for every T and H>0:

    |average_[T−H,T+H] |F|²−S| ≤ B/H,
    B=22912331525/9865003008.

In particular, every window of half-width9949664 has mean square at least
S/2. This is persistent response of the actual exponential clock, not an
inference from the fourth positive moment. It is a broad-window fact about
a fixed arithmetic object, not a pointwise prime-magnetization bound.

The signed measure also has the entire factorization

    Σ_a(c_a/362880)(a/7290000)^s
      =s(s−1)(s−2)(s−3)∫K(u)u^(s−4)du.

Its compactly supported piecewise-cubic K has exact positive and negative
values. Thus a universal fourth-convexity ordering is refuted, while the
signed analytic factorization survives. Details: `clock/NOTE.md`.

## 2. Exact coupling to the first interacting harmonic

On N_oct=1 choose complex coordinates with U_j=|σ_j(w)|²/4. Then U has
Dirichlet(1,1,1,1) distribution and Q=256∏U_j. Let

    h=Π₃₂(Q⁴),

the highest harmonic part of the V110 observable. We computed its exact
Mellin overlap:

    <Q^s,h>=6·256^s Γ(s+1)^4/Γ(4s+4) ·R(s),

where R is an explicit rational function with numerator proportional to
s(s−1)(s−2)(s−3)P₈(s) and a degree12 denominator. The finite625-term
harmonic projection was independently reconstructed and its rational
identity verified at17 exact points, enough after clearing denominators.

The imaginary part of P₈(iu) is −u times a strictly positive even polynomial.
Consequently

    <g_t,h>≠0 for every real t≠0.

The overlap with the unit vector has the sharp asymptotic

    <g_t,h/||h||>
      ∼24.0484503522 e^(3πi/4)t^(−3/2).

It is a real coupling, but its retained mass decays as t⁻³. Nonzero overlap
with one interacting direction does not imply the total commutator is
nonzero at every height; other components can cancel. Exact formulas and
normalizations: `mellin/MELLIN.md`.

## 3. A quantitative angular resolution law

The three-coordinate decomposition

    X=U₁+U₂,   V=U₁/X,   W=U₃/(1−X)

gives independent X~Beta(2,2) and uniform V,W under spherical measure, with

    Q=[4X(1−X)]²[4V(1−V)][4W(1−W)].

This geometric independence is not an independence assertion about primes.
Exact Legendre/Gegenbauer coefficients of these three branch clocks yield
the uniform angular-projection bound

    ||Π_{≤K}g_t||₂² ≤ min(1,
      16π³(floor(K/4)+1)³/t³
                    ·coth(πt/4)coth²(πt/8)).

Therefore K(t)=o(t) retains asymptotically zero clock mass. Retaining any
fixed fraction ε requires the necessary asymptotic scale

    liminf K(t)/t ≥(4ε/π³)^(1/3).

For half the mass the lower ratio is about0.401. This is a proved necessary
scale, not an optimal constant or a matching sufficiency theorem.

There is a pointwise consequence for the actual discrete response. The
dimension of harmonics through K is
D_K=binom(K+7,7)+binom(K+6,7). The addition theorem and contraction of
the P_p give

    |[P₂,P₃]Π_{≤K}g_t(y)|≤2√D_K ||Π_{≤K}g_t||₂
                            =O((K+1)^5/t^(3/2)).

Thus every polylogarithmic angular truncation contributes a vanishing
pointwise response. Combining this with the exact finite-window lower bound
for F shows that its remaining high-degree response has mean square at
least S/4 in every sufficiently high window of the above fixed width.

This explicitly links persistent arithmetic interaction to growing angular
degrees. The linear-in-height necessity concerns retained L² mass; it must
not be misreported as a necessary linear degree for any pointwise response.
Full proofs and independent reviews: `ANGULAR_FRONT.md`,
`mellin/FRONT_REVIEW.md`, `clock/REVIEW-kernel-front.md`.

## 4. A useful normalized shell bound at the first degree

Distinguish the homogeneous shell sum A_p from its spherical rotation sum
T_p=p⁻¹⁶A_p on H₃₂. The square-root-normalized operator is

    B_p=A_p/[p¹⁶√(240(p³+1))].

Using the exact three-dimensional weight36 coefficient space, we constructed
three fixed self-adjoint coefficient operators Ω_j. They are not spectral
projections. The shell family is

    A_n=Σ_{j=1}³ λ_j(n)Ω_j,

where λ_j are coefficients of normalized weight36 Hecke eigenforms.
Explicit rational interpolation bounds on the Ω_j, followed by the standard
Deligne coefficient bound, prove

    ||B_p||<219 for every prime p.

This removes the earlier growing p^(3/2) trivial norm bound on this fixed
angular block. It is cancellation across lifts within each prime shell,
not cancellation across primes.

Any matrix coefficient coupling to the projected clock now factors into
exactly three arithmetic channels. A finite four-prime relation also proves
that no single common linear reader can turn all four normalized prime
blocks into coefficient1. Prime-dependent, nonlinear, or growing-degree
readouts are outside that exclusion. See `kernel/KERNEL.md`.

## 5. What the next construction must handle

The new scale is actual height in angular degree. A fixed degree32 carrier
has both a nonzero clock overlap and a useful uniform shell bound, but it
cannot retain a fixed fraction of the high-height clock. The persistent
finite response survives beyond polylogarithmic angular truncations.

The remaining constructive problem is a growing-degree transport/readout
that retains ordinary prime-clock weights, controls operator amplitudes
uniformly through those degrees, and gives a bound at the same center
height. The V110 product-depth and energy-resolution scales remain additional
constraints. No RH or desert-gate bound has been obtained by the present
identities.

## 6. Verification and formal scope

- Independent full original-table replay matches all10845 signed atoms,
  both14515200-path orderings, moments, derivative witness, and window bound.
- Independent ungrouped625-term computation verifies the Mellin identity,
  normalization, nonvanishing and asymptotic constant.
- The operator interpolation, exact root intervals and uniform bound were
  independently reviewed; so were the angular-front space inclusion and
  constants. Reviews are collected in `REFEREE.md` and linked branch notes.
- `certificate_bundle.lean` contains14 new audited algebraic declarations
  from `FrontBounds.lean`, `MellinNonvanishing.lean`, `ClockConstants.lean`.
  The final Lean4.28 run has no errors, warnings, sorry or new axioms, and
  no raised limits. See `lean_check.log`.
- These formal declarations cover coefficient inequalities, product/scaling
  identities, the nonvanishing polynomial and rational constants. The
  analytic projection, gamma/orthogonal-polynomial theory, modularity/Deligne
  inputs, enumeration and window-integral results remain separately labeled
  paper proofs and exact computations.

Original inputs and V110 results were preserved. All computations finished.
