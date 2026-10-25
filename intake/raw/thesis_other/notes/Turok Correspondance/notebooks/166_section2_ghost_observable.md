# 166 — A nontrivial ghost-symmetric observable and normalized transition

## Question and scope

Can the actual fifteen-dimensional Brandt space in letter §2 support a
ghost-symmetric operator that is not merely a function of its kinetic operator,
with the indefinite adjoint used correctly?

**[T, finite algebra]** Yes. Mix the eigenvalue-3 direction with the positive
golden direction, not with its negative conjugate. This commutes with metric sign
but not with the Brandt operator. Below, a self-adjoint observable has trace
weight **2**, whereas a separate projection–gate–projection transition has
normalized probability **9/25**. These are different operators and different
claims.

**[C]** The companion Sage script reconstructs `BrandtModule(167).hecke_matrix(2)`
and checks the construction with exact rational/algebraic arithmetic. It does
not load old outputs. The receipt is
`_out/166_section2_ghost_observable.out.txt`.

**[I, open]** Calling these operators physical observables or physical processes
requires measurement/state selection and a physical choice of dynamics. None is
derived here. This is not a derivation of Bateman–Turok's QFT theorem.

## Sources read and conventions

Read the complete letter §2, both complete scripts
`09_the_operator_two_involutions.sage` and
`10_probability_spine_ward_born_os3.sage`, the complete source note
`../1_their_work/12_2607.00096_hidden_ghost_parity_2026_READ.md`, and the complete
held paper `../../../Refs/_inbox/2607.00096v1.txt`. The comparison uses the
paper's §II, equations (6)–(8): an indefinite adjoint, a trace weight, and weak
ghost symmetry. Its QFT-specific construction in §V is not reproduced.

Use column vectors. Let `B` be the reconstructed Brandt matrix and let `pi` be
its positive stationary vector normalized to sum to one. Set

```text
G = diag(pi),       K = G B,          [x,y] = x* K y,
D = G^(1/2),        S = D B D^(-1),   x_S = D x.
```

Here `*` means ordinary conjugate transpose, never the indefinite adjoint.
Exact checks give `K=K*`, `S=S*`, and `D* S D=K`. Therefore

```text
M^sharp = K^(-1) M* K                         in Brandt coordinates,
M_S^sharp = S^(-1) M_S* S                     in letter coordinates,
J_B = D^(-1) sign(S) D,   J_S = sign(S).
```

The recorded basis has
`pi=(3,6,6,6,6,6,6,6,6,6,6,2,6,6,6)/83`.
The receipt prints all 225 entries of `B`; `G` and `K` are then completely
specified. A future Sage version may permute this basis, so the script derives
the vectors rather than assuming these positions.

**[T]** `K J_B` is positive definite. If `[M,J_B]=0`, the `K`-adjoint of `M`
equals its adjoint for this positive metric. Consequently `tr(M^sharp M)` is
nonnegative. This is a finite linear-algebra statement, not a normalized
probability statement for arbitrary `M`.

## Exact eigenvectors and metric normalization

Write `r=sqrt(5)`, `a=(r-1)/2`, `b=-(r+1)/2`. In the recorded basis,

```text
v0 = (1,1,1,1,1,1,1,1,1,1,1,1,1,1,1),       B v0 = 3 v0,
v+ = (0,0,0,0,1,0,-1,-a,a,0,0,0,0,0,0),     B v+ = a v+,
v- = (0,0,0,0,1,0,-1,-b,b,0,0,0,0,0,0),     B v- = b v-.

v0* K v0 = 3,
v+* K v+ = (18 r - 30)/83 > 0,
v-* K v- = -(18 r + 30)/83 < 0.

E = [v0/sqrt(3), v+/sqrt((18 r-30)/83), v-/sqrt((18 r+30)/83)],
eta = diag(1,1,-1),      E* K E = eta,
L = eta E* K,           L E = I_3,
R = E L,               R^2 = R = R^sharp,
Lambda = diag(3,a,b),   B E = E Lambda.
```

This is indefinite-metric normalization, not Euclidean normalization. In these
three coordinates, the correct adjoint of a block `m` is `eta m* eta`; in the
original space it remains `K^(-1) M* K`. All displayed finite-rank operators
are **actual 15-by-15 matrices**, given without ambiguity by `M=E m L`.
The gates below act as the identity on the other twelve dimensions.

### Certifying the full sign without a splitting field

**[C]** The script verifies the squarefree characteristic polynomial
`chi(t)=(t-3)(t^2+t-1)Q_b(t)`, irreducibility of `Q_b`, all fifteen real roots,
and the exact sign count `(8,7)`. Root enclosures are printed only for
identification; signs and equalities are decided in Sage's exact `AA`.

**[T]** A reproducible full-matrix formula, with each root specified by `chi`
and its real isolation interval, is

```text
P_lambda(B) = (chi(t)/(t-lambda))(B) / chi'(lambda),
J_B = sum_lambda sign(lambda) P_lambda(B).
```

There is no need to sum these algebraic matrices computationally. The rational
rank-three projector `R` commutes with `B`; its complement is annihilated by
`Q_b(B)`, and the script checks

```text
J_B R = E eta L,      (E eta L)^2 = R,
M(I-R) = (I-R)M = 0
```

for each supported operator being tested. Thus its **full-space** commutator
with `J_B` is exactly the commutator with `E eta L`. This is an invariant-subspace
certificate, not an approximation to the wild-sector sign matrix. The existence
and value of the omitted sign block follow from the symmetric spectral theorem.

## A self-adjoint observable, not a probability

Let `e_ij` be the three-by-three matrix unit, with indices `0,+,-` written
numerically as `0,1,2`. Define

```text
O = E (e_01 + e_10) L.
```

**[T, C]** `O^sharp=O`, `[O,J_B]=0`, but `[O,B]!=0`, because `3!=a`.
Therefore its letter-coordinate representative also satisfies `[O_S,S]!=0`.
It is not a spectral function of `B`. Its eigenvalues are `+1,-1,0`, with
verified self-adjoint projections

```text
Q_+ = (O^2+O)/2,   Q_- = (O^2-O)/2,   Q_0 = I-O^2.
```

They sum to the identity. `tr(O^sharp O)=2` is a nonnegative **weight**, not a
probability in `[0,1]`. In particular, having supplied this observable does not
license treating every operator's trace weight as a probability.

## A normalized, nontrivial projection–transition example

Define `P_0=E e_00 L`, `P_+=E e_11 L`, `P_-=E e_22 L`. They are mutually
orthogonal, `K`-self-adjoint rank-one projectors; together with `I-R` they
resolve the identity. Choose the finite gate

```text
Rot = [[4/5,-3/5,0], [3/5,4/5,0], [0,0,1]],
W = I-R + E Rot L,
A = P_+ W P_0 = (3/5) E e_10 L.
```

**[T, C]** `W^sharp W=I`, `[W,J_B]=0`, and `[W,B]!=0`.
For the transition, `A^sharp!=(A)`, `[A,J_B]=0`, and
`[A,B]=(3-a)A!=0`. It is a transition operator, not a self-adjoint observable.

The input is normalized: `tr(P_0^sharp P_0)=tr(P_0)=1`. For outgoing
projectors `(P_0,P_+,P_-,I-R)` the exact weights are

```text
(16/25, 9/25, 0, 0),    sum = 1.
```

Thus **9/25 really is a normalized probability in this specified finite
experiment**. Generally an input projector of rank greater than one has trace
weight greater than one; treating its trace as a normalized ensemble requires
an additional normalization choice.

The metric mistake has a decisive test: the script transforms this very `A`
to the letter's symmetric coordinates and verifies

```text
tr(A_S^sharp A_S) = 9/25,
tr(A_S* A_S) = (9/25) (3/a) > 1,
A_S^sharp != A_S*.
```

Even after symmetrizing `B`, replacing the indefinite adjoint by Euclidean
conjugate transpose gives the wrong answer.

### What if the letter's existing V(t) is retained?

`W` above is a chosen gate, **not** `V(t)=exp(-itB)`: it does not commute with
`B`, whereas `V(t)` does. In particular, `P_+ V(t) P_0=0` for the spectral
input/output just used. One must not attribute the 9/25 channel to that dynamics.

There is also a conditional example using exactly the letter's evolution. In
the positive two-plane take the unit vectors
`u=(E_0+E_+)/sqrt(2)` and `v=(E_0-E_+)/sqrt(2)`, with their `K`-orthogonal
rank-one projectors. Then

```text
A(t) = P_v V(t) P_u,
tr(A(t)^sharp A(t)) = sin^2((3-a)t/2).
```

**[T]** This follows from the amplitude
`(exp(-3it)-exp(-ait))/2`. The complementary output `P_u` has weight
`cos^2((3-a)t/2)`, and all other outputs vanish. These transition operators
commute with `J_B` but need not commute with `B`.

**[C]** At `t=3*pi/(2*(3-a))`, the relative phase is `i`. The script checks the
projected block exactly over `QQbar`, including its indefinite adjoint, giving
weight `1/2` and a nonzero commutator with `Lambda`. The third entry of the
auxiliary phase block is immaterial: both projectors annihilate it. No assertion
is made that this auxiliary block represents the full fifteen-dimensional
`V(t)`; its common phase and unobserved blocks cancel from this calculation.

This uses specified dynamics and specified projectors. It still does not
explain why a physical preparation or detector should select `u` and `v`.

## Opposite-sign negative controls

Replace the positive rotation by a boost between the eigenvalue-3 and negative
golden directions:

```text
Boost = [[5/4,0,3/4], [0,1,0], [3/4,0,5/4]],
Z = I-R + E Boost L,
A_bad = P_- Z P_0 = (3/4) E e_20 L.
```

**[T, C]** `Z^sharp Z=I`, but the four outgoing weights are
`(25/16,0,-9/16,0)`. They still sum to one. Thus pseudo-unitarity and normalized
input do not by themselves guarantee nonnegative probabilities; this experiment
is inadmissible if probabilities are required. Ghost symmetry fails.

Also, `O_bad=E(e_20-e_02)L` is `K`-self-adjoint but has trace weight `-2`.
Self-adjointness alone is not the missing positivity condition either.

## Weak does not mean strong

Use the normalized transition `A` above as the ghost-symmetric contribution,
and set

```text
C = E(e_01+e_21)L,       A_weak = A+C.
```

**[T, C]** `C!=0`, yet `C^sharp C=0`; hence its trace weight is zero.
Moreover `tr(A^sharp C)=tr(C^sharp A)=0`. The range of `C` lies in the null
line spanned by `E_0+E_-`. Therefore `tr(A_weak^sharp A_weak)=9/25` although
`[A_weak,J_B]!=0`. This realizes the algebraic sufficient condition of the
paper's equations (7)–(8).

`C` is **not purely ghost-odd**. The canonical even and odd parts of `A_weak`
have weights `34/25` and `-1`. In an `eta`-orthonormal basis a purely odd
operator has weight minus its Euclidean squared Frobenius norm, so a nonzero
purely odd operator cannot itself be trace-null. The weak decomposition here
is not the canonical even/odd decomposition.

**[open]** No projection–pseudo-unitary–projection realization, complete
normalized measurement family, or physical origin is asserted for `A_weak`.
Its numerical weight falling in `[0,1]` alone does not make it a physical
transition probability.

## Verification and limitations

Run from the workspace root with the specified Sage installation:

```sh
DOT_SAGE="$(mktemp -d /tmp/166_section2_ghost_observable.XXXXXX)" \
PYTHONUNBUFFERED=1 /opt/homebrew/Caskroom/miniconda/base/bin/sage \
  -c 'load("thesis_final/notes/Turok Correspondance/notebooks/166_section2_ghost_observable.sage")'
```

The retained receipt includes the initial startup failure: Sage attempted to
write its default cache outside the writable sandbox. The retry redirects
`DOT_SAGE` to a temporary directory; this changes no mathematics.
The retry completed with exit code 0 and `ALL ASSERTIONS PASSED` in Sage 10.7.

All mathematical assertions are exact over `QQ`, `QuadraticField(5)`, `AA`, or
`QQbar`. Printed real root intervals are certified enclosures, not floating-point
eigensystem evidence. No enormous degree-twelve splitting field is constructed.
The old scripts' numerical results are not used as proof. The Galois group,
Atkin–Lehner interpretation, continuum limit, interactions, Ward identities,
asymptotic states, and a QFT scattering operator are not established here.

The finite existence problem is resolved; the physical identification remains
open. Possible future Lean ports are the small-block adjoint, projector, weight,
and completeness identities after clearing denominators. No Lean proof or
verification-ledger update is claimed or performed.
