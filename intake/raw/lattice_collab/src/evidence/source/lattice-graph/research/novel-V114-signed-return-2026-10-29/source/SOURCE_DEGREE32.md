# The actual logarithmic source begins at degree32

2026-10-29. The new result is about the actual eighth-root field clock,
not just its fourth polynomial norm moment:

    Pi_32 [P2,P3]phi is nonzero,
    Pi_k [P2,P3]phi=0 for every k<32.                    (1)

Consequently the signed source has its first nonzero spherical harmonic
degree exactly32. Its first nonzero balanced normal-plane tensor has
rank32, or power16 of a squared plane projection. We identify that tensor,
prove that it is traceless and outside the invariant carrier, and give a
strict explicit norm lower bound.

Status matters here. The Jacobi projection and harmonic arguments below
are paper proofs. Two independent exact modular replays certify the
nonzero finite shell polynomial; they are not statistical tests. The
small `SourceJacobi.lean` file checks the polynomial/rational Jacobi data
and arithmetic of supplied checksums, not the provenance of the shell
sums or the analytic spherical projection theorem. The full statement(1)
has not been formalized in Lean.

## 1. The logarithmic projection coefficient is explicit

On probability S7 in C4, put U_j=|z_j|², Q=256 product_j U_j, and
phi=−log Q/8. Each U_j has density3(1−u)² on[0,1]. Define

    J_n(u)=P_n^(2,0)(2u−1)
          =[(1−u)^(-2)/n!] (d/du)^n[u^n(u−1)^(n+2)].

Its leading coefficient is L_n=binom(2n+2,n). Integration by parts proves
orthogonality against all polynomials of degree<n. Its square norm follows
without an external special-function formula: replace one J_n by its
leading term under that orthogonality, and integrate the Rodrigues formula
against u^n. This gives

    integral_0^1 3(1−u)² J_n(u)² du = 3/(2n+3).

For n>=1, integration by parts n times against log u gives

    integral_0^1 3(1−u)² log(u) J_n(u) du
           = 3(-1)^(n+1)/[n(n+3)].                     (2)

The apparent boundary issue is harmless: at u=0 every boundary term has
at least a factor u after combining derivatives of the Rodrigues factor
and of log u; the possible logarithm is integrable. At u=1 the Rodrigues
factor has more than enough vanishing order. One can first integrate on
[epsilon,1−epsilon] and pass to the limit.

The spherical Laplacian on functions of a rank-two projection U is

    Delta_S f(U)=4[U(1−U)f''+(1−4U)f'].

The Jacobi differential equation therefore makes J_n(U) a spherical
harmonic of degree2n. Polynomial completeness for the one-variable beta
measure gives the L2 expansion of log U into these harmonics. Equivalently,
one may use the one-dimensional O(2)xO(6)-invariant harmonic line in each
even degree and its coefficient from(2). Linearity of orthogonal projection
then proves

    Pi_(2n) phi = [(-1)^n(2n+3)/(8n(n+3))]
                            sum_(j=1)^4 J_n(U_j).

In particular

    Pi_32 phi=(35/2432) sum_j J_16(U_j),
    L_16=2203961430,
    beta:=(35/2432)L_16=2029964475/64.                   (3)

The exact generator `jacobi_certificate.py/json` expands J16, verifies its
differential equation, all16 lower rational moment identities, its squared
norm3/35, and its logarithmic moment−3/304. It also emits the corresponding
small Lean polynomial/rational certificate.

## 2. The first signed plane tensor is already harmonic

Let C=[P2,P3] for probability-normalized shell operators. Collect the
normal two-planes of the V112 signed source into distinct A with weights
alpha_A, so

    D=C sum_j nu_j=sum_A alpha_A nu_(A-perp),
    W=C phi=−(1/8)sum_A alpha_A log U_A.

For arbitrary v in R8 define

    T_n(v)=sum_A alpha_A ||P_A v||^(2n).                 (4)

These are concrete homogeneous polynomials, equivalently symmetric plane
moment tensors. The V110 low-degree commutator theorem implies T_n=0 for
0<=n<=15: each original sum of plane powers has degree2n<32. This is the
previously derived signed plane balance, now attached to one explicit
next tensor.

For a rank-two orthogonal projector,

    Delta_R8 (||P_A v||^(2n))=4n² ||P_A v||^(2n−2).

Therefore Delta T16=4*16² T15=0. Thus T16 is already a homogeneous
harmonic polynomial of degree32; no further harmonic subtraction is
needed. In tensor language it is traceless.

Apply C to(3). Every lower power of U in J16 disappears by T_n=0 for
n<16. Since shell rotations commute with harmonic projection,

    W32:=Pi_32 W = beta T16|_(S7).                      (5)

The task is therefore exactly to prove that the polynomial T16 is nonzero.
It is not necessary to sample height values or approximate logarithms.

## 3. Two independent exact modular witnesses

Use the existing octavian witness, in the original field-coordinate order,

    y=(-6,-9,-8,3,12,-3,6,-1)/12,   N_oct(y)=5,
    y0=y/sqrt(5).

The cached norm2 and norm3 shells contain2160 and6720 elements respectively.
Their membership and completeness were already independently certified in
V110 against the original octavian basis and E8 shell count. This run checks
their sizes, distinctness, and exact norms again, and reads starZ directly
from the original Lean source.

Let E be the following integer: sum over both complete path lists, with
the commutator sign, of

    trace_(Q(sqrt2,sqrt3)/Q)((v c_K(v))^16),

where v is the final product kept in integer coordinates scaled by12.
Here c_K is ordinary field complex conjugation, not octavian conjugation.
The two orderings are z*(x*y) and x*(z*y); every one of their14,515,200
paths is retained. Each final physical octavian has norm30.

The first implementation uses four squarings in the exact biquadratic
coefficient algebra. It gives

    E = 52829−29816 = 23013 mod65537.                    (6)

The independent implementation uses the four split embeddings at the
different prime1000033, with separately computed square roots of2 and3,
scalar sixteenth powers, and inner-shell block aggregation. It gives

    E = 81316−618630 = 462719 mod1000033.                 (7)

Both residues are nonzero. This proves that E is a nonzero integer and
therefore that the underlying rational polynomial is nonzero. The second
implementation imports no computation module from the first. Their
source hashes, input hashes, exact outputs, and block sums are saved in
`degree32_source.json` and `degree32_source_independent.json`. The two runs
took approximately4.4 and3.7 seconds. All arithmetic is exact integer or
modular arithmetic; no floating-point zero decision is used.

The first replay also checks the zero traces at powers1,2,4,8. Those finite
checks are diagnostics, not the proof of all lower balances. The universal
lower-degree vanishing comes from the already reviewed V110 theorem.

The conversion to the actual source tensor is exact. If r=2160*6720,
then

    T16(y0)=E/[r*17280^16],                             (8)

because a final integer-scaled modulus is divided by12², by the combined
octavian norm30, and by4 to become a spherical U; 12²*30*4=17280. This
includes both probability-shell normalizations. Equations(5)–(8) prove
the nonzero assertion in(1), with every normalization explicit.

## 4. Quantitative source size and its first positive kernel term

The two residues combine to

    E = −7583787553 mod65539162721.

Hence |E|>=7583787553. The full degree32 harmonic space on S7 has
dimension d32=binom(39,7)−binom(37,7)=5085465. Its probability-normalized
reproducing kernel has constant diagonal d32, so
|h(y0)|²<=d32 ||h||² for every harmonic h of that degree. Using(5) and(8),

    ||W32||² >= beta²*7583787553² /
                         [5085465*r²*17280^32] >0.       (9)

The bound is approximately1.3521*10^(-122). Its role is a strict explicit
certificate of source size, not a useful desert-scale estimate. Exact
rational values are saved in `source_norm_certificate.json`.

The source satisfies Delta W=−(3/2)D and the degree32 Laplace eigenvalue
is−1216. Thus D32=(2432/3)W32, giving the corresponding explicit lower
bound for its first nonzero harmonic component.

The V113 positive kernel decomposition can now be sharpened: its first
nonzero summand is exactly n16. Let G be the real Gaussian of coordinate
variance1/2 and let R=||G||² have Gamma(4,1) law. Because every lower plane
moment vanishes, the Laguerre combination at16 is

    sum_A alpha_A L16(||P_A G||²) = T16(G)/16!
                                = R^16 T16(G/||G||)/16!.

The n16 contribution to the squared source-potential norm is consequently

    E|sum_A alpha_A L16(||P_A G||²)|²/(64*16²)
         = [(4)_16²/(4)_32] ||W32||²
         = (19/79606450) ||W32||² >0.                   (10)

Here beta=(4)_32/[128*16!*(4)_16], exactly the same coefficient as(3).
The rational constant in(10) is checked independently by the saved norm
certificate. The Gaussian n16 term is a fraction of the angular degree32
mass; these two decompositions are not being conflated.

## 5. Which finite sector carries this tensor

V112 proves that C is G-equivariant. V113 proves that it vanishes on the
entire invariant harmonic space H32^G. Therefore

    P_G W32=0,   P_G T16=0.                             (11)

The first actual source tensor is thus outside the trivial finite-group
sector, even though the invariant sector retains a positive fraction of
the original height clock. More precisely, set

    H_fin={g in G: Q composed with g=Q}.

The tensor is H_fin-invariant, because the phase is H_fin-invariant and
C commutes with G. Here G is the finite unit-generated orthogonal group
of V112 (or its projective quotient on these even functions). This claim
does not concern the stabilizer H_all inside the group generated by all
normalized shell rotations in `../returns/WORD_STATE.md`; C need not
commute with that larger group.

This is a new explicit subdimension object: a nonzero, traceless signed
rank32 tensor assembled from the source's normal two-planes, balancing
all lower plane powers and invisible to the invariant carrier. It locates
the first interaction channel and gives its first positive scalar energy.
It does not provide a signed comparison of different prime returns or
control their ordinary scalar phases; that remains the desert obligation.

## Formalization boundary

The Lean file has only polynomial and rational-data statements plus
checksum arithmetic and a conditional residue-to-nonzero implication.
Checking a supplied checksum difference does not certify how its two shell
sums were computed. The full shell enumeration, spherical projection,
source identities, and norm comparison remain outside that Lean file.
The two exact replay programs and the explicit paper reductions give a
reproducible mathematical certificate, with this formalization gap stated
rather than hidden.

The final `../source_lean_check.log` records a successful compile and
axiom reports for all nine stated theorems. The two concrete checksum
lemmas use kernel `decide`, not `native_decide`, and depend only on
`propext` and `Quot.sound`; the remaining reports additionally list
`Classical.choice`. No `sorryAx` or extra computation axiom is reported.
This verifies the stated algebraic fragments, with the scope above.
