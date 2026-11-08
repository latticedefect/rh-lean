# V205 original-content prime-square split

2026-11-01. **Paper derivation and exact external finite checks only.**
No Lean source, signed-height bound or RH implication is produced. The useful
cross-level relation below is a primitive-content corollary of an existing
V110 unit-shell identity, not a new unit-commutation discovery.

## Actual objects and complete split

Use the literal `OctavianLattice.latticeVec c = sum c_j octB_j` and physical
vector `k/12`. Define p-primitive by at least one original integral coefficient
`c_j` not divisible by p. The octB matrix is invertible, so coefficients are
unique. This definition is not divisibility of the eight stored coordinates.

For a prime p, k>=2, n=p^k and m=p^(k-2), coefficient division gives the disjoint
partition

    S_n = P_(p,n) disjoint-union p*S_m.                     (1)

Multiplying physical vectors by positive p does not change their normalized
left rotation: `R_(p a)=R_a`. Consequently, for every function f on the actual
sphere (in particular the total `sphereClock t` at every real t),

    A_n f = A_primitive f + A_m f,                          (2)
    A_n f(y) := sum_(i in S_n) f(R_i y).

The square-root-cardinality normalized sum is
`B_n=r_n^(-1/2) A_primitive + sqrt(r_m/r_n) B_m`.
Its two summands do not share a probability normalization. Iterating (1)
gives all primitive layers p^j P_(p,p^(k-2j)); the terminal shell is S1 or Sp.
Every pair of layers is retained in the quadratic expression below.

The first test uses p=2, n=4. Exact frame enumeration gives

    |S4|=17520, |P_(2,4)|=17280, |2*S1|=240.

Set equality of the last part with 2*S1, original coefficient reconstruction,
membership, distinctness and all norms are checked. Stored-coordinate
evenness instead selects 9328 points, including **9088 primitive points**.
For example raw `(0,0,-8,-2,0,-12,4,2)` has original coefficients
`(0,0,-4,-17,2,66,43,39)`. The coefficient test is essential already at p=2.

## Complete signed source, both orders, one denominator

Let h range over the exact `Bool x ShellIndex 2 x ShellIndex 3`, with
`epsilon_h=+1` for true and -1 for false. Write O_h and I_h for the unchanged
`originalMap` and `insertedMap`. Thus the positive branch is
`O_h=R_z R_x`, `I_h=R_z H R_x`; the negative branch is
`O_h=R_x R_z`, `I_h=R_x H R_z`. No reassociation is made.

For two actual lists A,B of normalized rotations, define the raw signed block

    Q_(A,B)(t) = sum_h epsilon_h sum_(i in A) sum_(j in B)
       integral conj(f_t(O_h y))*f_t(R_j(R_i(I_h y))) d sphereMeasure.

First A, then B is literal V158.returnMap order. Put `r_n=shellCard n` and
`L_n=collisionNormalization n`. Identifying the scaled lower shell with S_m,
the exact source expansion is

    mixedShell_n(t) = exp(-it log n)/(r2*r3*r_n*L_n)
       * [ Q_(P,P)+Q_(P,S_m)+Q_(S_m,P)+Q_(S_m,S_m) ].       (3)

There is one inverse return cardinality. Both mixed blocks occur with their
original signed history sums. In particular, the last summand alone equals

    exp(-2it log p) * (r_m*L_m)/(r_n*L_n) * mixedShell_m(t). (4)

It does not inherit `carrier(m,t)` without the displayed carrier ratio.
All collision normalizations remain literal; none is replaced by a constant.
Iterated (3) is a double sum over **every ordered pair** of primitive levels,
not just equal levels.

The original gate is still the real part of the complete prime-power sum

    sum_(p prime, k>=1, 2<=p^k<=floor(X))
      log(p)*p^(-k/2)*(1-k*log(p)/log(X))
      * exp(-i*k*t*log(p)) * [all blocks]/(r2*r3*r_(p^k)*L_(p^k)). (5)

This uses von Mangoldt(p^k)=log p. It keeps all powers, exact floor, taper,
same external height, source signs and both ordered return factors.

## A genuine cross-level relation, already implicit in V110

For k=2 the lower shell is S1. If u is an actual norm-one lattice unit, define
`D_u(i)=(u star i) star u`. Unit Moufang gives

    R_u R_i = R_(D_u i) R_conj(u).                        (6)

`D_u` is an integral invertible map on original coefficient vectors. It
preserves the norm and p-divisibility of all coefficients, hence permutes the
complete primitive shell P_(p,p^2). Conjugation permutes S1. Therefore
`(i,u) -> (conj(u),D_u(i))` is a bijection between the two ordered mixed
blocks, with equal output maps. For each h and y, before the signed sum or
sphere integral,

    sum_(i in P,u in S1) f_t(R_u(R_i(I_h y)))
      = sum_(u in S1,i in P) f_t(R_i(R_u(I_h y))).         (7)

Thus **Q_(P,S1)=Q_(S1,P)** at every t, and (3) contains `2 Q_(P,S1)`.
This preserves both blocks; it does not cancel them or commute K through them.
Equation (7) is separately testable and more than the four-term expansion.

Provenance: V110 `clock-transport/ANGULAR.md` section1 already derives
`[T1,Tn]=0` on the whole function space by the same unit Moufang bijection.
V112 `operators/OPERATORS.md` section3 retains its normalized all-degree
twisted equivariance. Subtracting A1 from A_(p^2) also gives (7). These are
paper sources; no corresponding general primitive-shell Lean theorem was
found in the bounded modern-source search. This report does not promote
their proof level or claim that T1 is the identity.

The new external test checks all 240 complete S1 units against the current
64-term star table: 1920 linear coefficient tests of the Moufang matrix
identity, plus 240 pairs of mutually inverse integral octB-coordinate
matrices for D_u and D_conj(u). This makes the primitive-preservation premise
explicit. It remains an external finite certificate, not a Lean premise.

## Decisive failure of scalar unit collapse on the clock family

At the actual sphere input y=(-5,0,0,2,0,0,0,0)/7, the test evaluates every
one of the 4,147,200 pairs in each mixed block. Let Q be the original
normalized degree-eight sphere field-norm profile. Since `Real.log 0=0`, the
moment used is Q-tilde=exp(log Q), taking value1 at Q=0. All tested profiles
are nonzero, but the code preserves this totalization explicitly.

    sum_(i in P) Q(R_i y) = 611437248/117649,
    sum_(i in P,u in S1) Q(R_u R_i y)
      = sum_(u in S1,i in P) Q(R_i R_u y)
      = 1033595375616/823543.

Each mixed sum minus 240 times the primitive sum is

    6380798976/823543 > 0.                                (8)

Thus neither complete mixed-block clock operator equals 240 times the
primitive clock operator at all real heights: equality for every t would
equate the finite frequency measures for `-log(Q)/8`, hence their Q-tilde
moments, contradicting (8). This last step is a **paper finite-frequency
uniqueness deduction** from exact rational output. No selected real-height
numerical clock value, signed-history integral, or K-commutator is evaluated.
Equality of the two first moments by itself proves no equality of operators;
the separate reindexing (6)-(7) supplies the latter paper argument.

## Limited arithmetic gain and remaining supplier

The lower/lower block at n=p^2 is uniformly small. Correlation norms are one,
so its absolute normalized size is at most

    2*r1^2/(r_(p^2)*L_(p^2)) <= (3/2)*r1^2/p^6.           (9)

The second inequality uses the accepted V174 literal denominator lower bound
`r_n L_n >= (4/3)n^3`. Keeping r1 symbolic avoids using an external shell
count as a theorem. With the externally checked r1=240 the constant is86400.
Multiplying (9) by the exact prime-square gate weight yields at most
`(3/2)r1^2 log(p)/p^7`, summable uniformly in X and t. This is a real
arithmetic gain for the inherited lower/lower part, not for the full source.

The two mixed blocks together have only the elementary absolute bound
`4*|P|*r1/(r_(p^2)*L_(p^2)) <= 2*r1`. Their square-supported weight sum is
at most `2*r1 sum_(p<=sqrt(X)) log(p)/p`, and an elementary all-integer
majorant is `r1 log(X)*(1+log(X)/2)`. This sub-log(t) cost in a fixed polylog
window does not settle the primitive/primitive part, any k>=3 cross blocks,
or the prime k=1 contribution. No cancellation or positivity is inferred.

The first possible Lean interface, **if separately selected by root**, is
the actual coefficient-content shell equivalence, its normalized shellMap
dilation identity, and the per-history equality (7) with its original
normalization. These are bookkeeping/algebra suppliers. The missing signed
idea is an independent original-weight, actual-carrier estimate for the
retained primitive/primitive and higher cross-level source; (1)-(9) do not
supply it. The independent mixedGate lower bound and the exact growing-height
RH implication remain open and separate. No automatic formalization follows.

## Reproduction and status

From motu root, after the driver check:

    python3 -B .rh-worktrees/lattice-collab/research/candidates/v205-supported-couplings/primitive/check_primitive.py --save

The final run completed in about11 seconds. `exact_primitive.json` stores all
rational results and exact input/script hashes. Canonical recovery passed
91 manifests/7639 unchanged files. Bounded duplicate inspection covered the
named V110/V112 operator sources, V171-V174 shell/count interfaces, modern
OctavianLattice/HistoryMaps/Correlation/MixedShell/MixedGate, and V202-V204
reports. No full content-block signed recurrence was found, but the crucial
unit commutation is explicitly prior V110 paper evidence. V202 word/single
noncollapse is compatible with the additive partition here.

All computations are complete; jobs=[]; no Lean build or successor launched.
