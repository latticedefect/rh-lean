# V202 actual mixed-reader operator screen

2026-11-01. **Paper derivation plus bounded exact external certificate.**
No new Lean source, completed mathematical promotion, sign bound, or RH claim.
The full average is retained. The result rejects an ambient operator-order
shortcut, not the possible intended clock-specific signed-height inequality.

## Exact objects and order

Use the actual probability sphere and its L² inner product, conjugate-linear
in the first entry. Put `f=g_t=sphereClock t`, including the existing total
real-log value at Q=0. Let `P_R f=f∘R`; this **pullback convention is the
opposite of V114's inverse pullback**: `P_R P_S=P_(S∘R)`.
For actual physical k/12 shell rotations, with `r_n=V158.shellCard n` and
`L_n=collisionNormalization n`, define

    B_n = r_n^(-1/2) Σ_i P_(R_i),
    D_n = B_n²/L_n = 1/(r_n L_n) Σ_i,j P_(R_j∘R_i),
    H = unitISphere,   A_b = R_b∘H∘R_b⁻¹,
    T_m = 1/r_m Σ_b P_(A_b),   K=T_3-T_2.

The normalization has **one** inverse return cardinality. No shell member,
ordered pair, sign, or history is removed. `HistoryMaps` gives the literal
factorization `insertedMap h=A_b∘originalMap h`. Change variables by that
original map, using the sphere measure invariance. The inner source index
then contributes r₂ on the positive side and r₃ on the negative side. Thus
the exact uncarried scalar is

    Z_n(t) = carrier(n,t)⁻¹ mixedShell(n,t)
           = <f,K D_n f> = <K f,D_n f>.                       (1)

In particular the unsymmetrized product is **K D_n**. This is an observable
reduction of the complete record, not a claim that the history record is lost.
The inverse convention, literal matrix composition, and source denominators
are essential. No octavian reassociation occurs.

## Adjoint, real part, and carrier

Each pullback is unitary, with `P_R*=P_(R⁻¹)`. Shell inverse closure therefore
gives `B_n*=B_n` and `D_n>=0`. On the invariant subspace of even functions,
`H²=-Id` gives `P_H²=I`; similarly `A_b²=-Id` gives `P_(A_b)²=I`. Hence
each outer pullback and T_m is self-adjoint there. The actual f is even
because Q is homogeneous of degree eight; this remains true on Q=0.
All maps and sums preserve this even subspace. Thus `K*=K`, but

    (K D_n)*=D_n K,
    Re Z_n = <f,(K D_n+D_n K)f/2>,
    Im Z_n = <f,(K D_n-D_n K)f/(2i)>.                       (2)

Both displayed operator forms are self-adjoint. Neither self-adjointness
of the individual factors nor positivity of D_n proves the product real.
This screen proves **neither** vanishing **nor** nonvanishing of the full
actual-clock commutator expectation. It must remain in the exact identity.
Reality of the operators gives `Z_n(-t)=conj Z_n(t)`, rather than `Z_n(t)∈ℝ`.
With `θ=t log n`, the actual gate retains

    Re(exp(-iθ) Z_n)=cos θ Re Z_n + sin θ Im Z_n.            (3)

Consequently deleting the commutator term can delete real gate information.
Equation (3) is summed with every original gateWeight, prime power, exact
Icc 2 floor(X) cutoff and taper; none is replaced by unsigned coefficients.

## Energy/covariance identities and their exact limitation

For even u,v put

    E_m(u,v)=1/(2r_m) Σ_b <(I-P_(A_b))u,(I-P_(A_b))v>.

Self-adjoint involutions give `E_m(u,v)=<u,(I-T_m)v>`, so

    Z_n = E_2(f,D_n f)-E_3(f,D_n f).                         (4)

Only `E_m(u,u)` is nonnegative; (4) uses a different second vector. Equally,

    Z_n = <B_n Kf,B_n f>/L_n,
    |Z_n|² <= (<Kf,D_n Kf>)(<f,D_n f>),                    (5)
    Z_n = [E_2(B_n f,B_n f)-E_3(B_n f,B_n f)
            + <[B_n,K]f,B_n f>]/L_n.                      (6)

The order in the last inner product is forced by the conjugate-linear-first
convention. Formula (6) displays precisely the correction omitted by an
attempt to move the outer insertion through the return square. The covariance
bound (5) is an identity-driven inequality, not an independently estimated
height bound. Its return energy still has the original coherent arithmetic
component. Summing such energies does not estimate that component.

The crude contraction estimate gives `|Z_n|<=2r_n/L_n`; it has polynomial
shell cost and supplies no uniform logarithmic-height conclusion over every
polylogarithmic cutoff. A new signed constraint on the actual combinations
in (3)/(6), with original weights, remains required.

## Decisive full-outer order test

`check_operator.py` reads the immutable shell cache through the already used
V110 source reader. It compares all 64 star coefficients against current
ClockAlgebra, checks exact lattice membership, norms, distinctness and the
accepted complete cardinalities 2160/6720, and checks `A_b²=-Id` for every
outer. It evaluates exactly the actual degree-eight Q at the single sphere
input e0. This is 8880 one-outer evaluations, not a joint or return scan.

    (T_2 Q)(e0)=31/81,
    (T_3 Q)(e0)=52529/137781,
    (K Q)(e0)=-202/137781 ≠ 0.                             (7)

**Exact external scope:** the rational values in (7) and source checks.
Completeness uses the saved accepted full-shell cardinalities together with
checked membership/distinctness, not a fresh Lean enumeration.

**Paper consequence:** on the finite-dimensional real space V of degree-eight
homogeneous polynomial restrictions to the sphere, each P_(A_b) is a conjugate
of P_H, since all the physical rotations act on V. Therefore
`tr(T_2|V)=tr(T_3|V)=tr(P_H|V)` and `tr(K|V)=0`. The sphere L² form is positive
definite on these polynomial restrictions and K is self-adjoint. Equation
(7) shows K|V is nonzero. Thus K|V has both positive and negative eigenvalues.
Neither `T_3<=T_2` nor `T_2<=T_3` holds even on this actual even polynomial
space. This refutes a full-outer Loewner-order shortcut. It does not decide
the sign of `<g_t,KD_n g_t>` on the restricted actual-clock family.

An additional smallest-positive-return-shell path check uses n=1, i=1,
j=unitI, hence return H; actual outer b=e0+e1 has norm3 and stored vector
(12,12,0,0,0,0,0,0). At raw y=(1,1,1,0,0,0,0,0), normSq(y)=6,

    Q(H A_b y)=64/81,     Q(A_b H y)=937024/6561.

Divide both by 6⁴ for the literal sphere input y/sqrt(6). This rejects
pathwise exchange of outer and return even at the complete degree-eight
profile. It does **not** reject a cancellation after summing full operators;
indeed the H symmetry reindexes the full outer population. No nonzero
full-clock imaginary part is inferred from this path example.

## Prior sources and first useful endpoint

The bounded duplicate screen read V123 discovery/SCREEN.md (the different
P₂P₃-P₃P₂ off-diagonal reader), V128 reader/REPORT.md (centering loses the
coherent component), V131 screen/SCREEN.md (original mixed source/order),
V132 discovery/DISCOVERY.md and inspect_profiles.py (A_b²=-Id, exact profile
order), V114 returns/WORD_STATE.md (nontraciality and G² in covariance), and
the current HistoryMaps, Correlation, MixedShell, MixedGate, UnitCompensation,
SphereMeasure, NaturalReturn and ClockAlgebra definitions. The scalar
coefficient split and centered reader are not claimed as new results here.

If root selects a formalization, the first useful endpoint is the exact
actual-source identity (1) followed by (2)/(3), on the existing total clock,
not an unqualified real-valued mixedShell theorem. The involution/adjoint
suppliers and finite-sum integral transport can be proved using existing
rotation_correlation_change, shellMap_inverse and originalMap/insertedMap
factorizations. This is an order audit endpoint, not the missing signed idea.
No Lean task is selected or started by this worker. The new useful negative
decision is the complete-outer operator-order failure in (7).

Recovery passed 88 manifests/7336 unchanged files. No live computation remains.
Reproduce from motu root with `python3 -B` on check_operator.py; add `--save`
to regenerate only exact_operator.json after its internal driver check.
