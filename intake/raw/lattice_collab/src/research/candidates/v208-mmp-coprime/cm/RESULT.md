# V208 (-,-,+) full CM coefficient derivation

Evidence: **exact external certificate and paper argument**, not a Lean result.
The accepted frontier remains V207 claim176. This packet introduces no lattice
content or primitivity assertion, arithmetic prime exception, signed mixedGate
estimate or RH implication. No shell enumeration or numerical inference was used.

## Actual source objects

Let q=ClockAlgebra.normSq and E_f(x;i,j)=V205.cmEntry f x i j. The literal
`linkedTransport x y n m false false`, for n,m>0 and r=m/n, asserts for every
real v:

    cm2(star y v) = -r cm2(star x v)
    cm3(star y v) = -r cm3(star x v)
    cm6(star y v) =  r cm6(star x v).

The left multiplier and argument order are exactly `star x v`. For actual
physical norm scales n=q(x), m=q(y), the norm equation is q(y)=r q(x).
Accepted V205 support restricts each vector to A={0,1,5,7} or B={2,3,4,6}.
Here “in A” means coordinates outside A vanish; this differs from the first
zero-coordinate disjunct in `supportCut`.

The script parses literal star, q, cm2, cm3 and cm6 from ClockAlgebra.lean,
reads the actual signSupport cuts and checks the linkedTransport sign expressions.
It constructs q and all 108 upper-triangular CM entries as a 109-by-36 matrix
in x_i*x_j, i<=j. Direct substitution into the parsed scalar forms independently
verifies all 108 entries and q(star x v)=q(x)q(v). Ordinary off-diagonal v_i*v_j
coefficients are twice the polarized CM entries. CERTIFICATE.json saves every
row, four exact RREF systems, source/script hashes and runtime versions.

The V207 script supplies the calculation layout. Its cut memberships, signs
and arithmetic exceptions were not imported as mathematical conclusions.

## All four cut systems

| Cut | Coordinate order | U-plane and U(x) | V-plane and V(x) |
|---|---|---|---|
| A | (a,b,c,d)=(x0,x1,x5,x7) | (0,7), a²+6d² | (1,5), 2b²+2c² |
| B | (a,b,c,d)=(x2,x3,x4,x6) | (2,4), 3a²+c² | (3,6), 6b²+3d² |

On both cuts q=U+V. For AA and BB the full q+CM coefficient system is exactly
these six equations:

    U(y)=r V(x),             V(y)=r U(x),
    y_i y_j=-r x_i x_j       (i in U-plane, j in V-plane).

The same six equations span the CM-only system: both ranks are six in the
20 formal lifted monomials Y_ij=y_i*y_j/r and X_ij=x_i*x_j. No coordinate or
block norm is divided by in these equivalences, so every zero coordinate is
included. The certificate directly compares the RREF to the six stated rows.

For AB and BA, adding the norm row gives rank twelve. Its rowspace is precisely
U(x)=V(x)=U(y)=V(y)=0 and all eight within-vector crossproducts equal to zero.
The CM-only lifted rank is **eleven**, not twelve. This linear distinction does
not admit a nonzero real solution: the positive-sign cm6 identity below gives
q(y)=-r q(x), and both norms are nonnegative. Hence x=y=0 on either opposite-cut
CM-only system, and positive source norm excludes AB and BA. The certificate
records both ranks and both RREFs separately; no rank assertion is inferred
from real positivity.

## Exact real partners and degeneracies

For a fixed same cut write x=(x_U,x_V), U=U(x), V=V(x). If U,V>0, the complete
real partner law for r>0 is

    y_U=t V x_U,      y_V=-t U x_V,      r=t²UV,      t!=0.

Thus in A order y=t(Va,-Ub,-Uc,Vd), and in B order y=t(Va,-Ub,Vc,-Ud).
The script checks all 218 full q+CM residuals identically and q(y)=t²UV(U+V).
For rational x,y the nonzero-block parameter t is rational, recovered from
any nonzero U-coordinate as y_i/(V x_i).

Paper necessity: the four cross equations give the outer-product identity
`y_U y_V^T=-r x_U x_V^T`. Pick a nonzero coordinate in each x block. Their
product is nonzero, so the corresponding y coordinates are nonzero. The
row and column equations then imply y_U=k x_U and y_V=l x_V with kl=-r.
The first norm swap gives k²U=rV. Put t=k/V; then r=t²UV and l=-tU.
This reasoning allows individual coordinates within either nonzero block to
vanish and does not exclude any coordinate axis.

The boundary cases require separate statements:

- U=0<V: x lies in the V-plane and y may be any U-plane direction with U(y)=rV.
- V=0<U: x lies in the U-plane and y may be any V-plane direction with V(y)=rU.
- U=V=0: x=y=0 for fixed r>0.

Necessity follows from the six equations and positive definiteness. Sufficiency
is checked independently for both zero-block directions on both cuts: all 109
residuals are polynomial multiples of the sole remaining norm equation, giving
436 exact residual divisibility checks. Substituting UV=0 into the generic
parameterization would incorrectly discard these nonzero boundary partners.

## Minimal Lean suppliers

The only new raw coordinate identity needed for a necessary-support endpoint is

    E_cm6(x;0,3) = x0²+2x1²-3x2²-6x3²-x4²+2x5²-3x6²+6x7².

It equals +q(x) on A and -q(x) on B. The intended Lean supplier
`entry_cm6_0_3` can unfold cmEntry, rewrite star_add_right and the accepted
V205.star_coord_0 and V205.star_coord_3, simplify cm6 and close by ring.
Its two support restrictions and V205.entry_transport with sign +1 yield the
opposite-cut contradictions from positive scales and positive source norm.
This polynomial identity remains external until such a Lean proof is built.
A targeted search of the current formal/candidate Lean sources found no
existing `entry_cm6_0_3` supplier.

All four raw crossproducts on each cut already have accepted V205 suppliers:

| Cut | V205 theorem | Restricted right hand side |
|---|---|---|
| A | entry_cm2_0_0 | 2 x0 x1 |
| A | entry_cm2_0_4 | 2 x0 x5 |
| A | entry_cm2_0_7 | -12 x1 x7 |
| A | entry_cm2_0_3 | 12 x5 x7 |
| B | entry_cm2_0_0 | 6 x2 x3 |
| B | entry_cm2_0_5 | 6 x2 x6 |
| B | entry_cm2_0_6 | 6 x3 x4 |
| B | entry_cm2_0_3 | -6 x4 x6 |

Use `entry_transport cm2 x y n m (-1)` and cancel the nonzero real constant
shown in each row to obtain n*y_i*y_j=-m*x_i*x_j. This cancellation is over
real numbers and creates no exceptional prime. Original-lattice arithmetic
must determine any later prime exclusions independently.

For the optional complete block-norm swaps, the already accepted universal
V207.entry_cm2_0_1 restricts to U-V on **both** MMP cuts. Together with the
norm equation and its negative sign transport it yields U(y)=rV(x), V(y)=rU(x).
The script checks this universal source statement, its two restrictions and
all eight V205 cross-entry statements against the newly parsed matrix.
No full partner formalization is required by this CM packet or started here.

## Reproduction and scope

From `/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab`:

```sh
python3 research/candidates/v208-mmp-coprime/cm/mmp_constraints.py > .build/v208-cm/replay.json
cmp research/candidates/v208-mmp-coprime/cm/CERTIFICATE.json .build/v208-cm/replay.json
```

The final replay exits zero, matches CERTIFICATE.json byte for byte, and has
empty `.build/v208-cm/replay.stderr`. The certificate records Python and SymPy
versions plus hashes of the five inspected source files and this script.
All arithmetic is symbolic and exact; no sample, shell bound or statistic is
used to infer a universal identity.

These conclusions concern real coordinate algebra at positive scales. They
assert no original octB integrality, content, primitivity, coprime theorem,
small-prime classification or excluded norm. Root owns the independent
lattice analysis and selects any intended-object arithmetic theorem. No
sign-permutation symmetry or denominator exception was assumed. The uniform
actual transfer, signed one-height bound and exact RH implication retain their
separate existing statuses. Full Lean proof, reproducible build, axiom audit
and independent review are still required for mathematical promotion.

Next action: root combines these specific block pairs, norm-sign identity and
accepted crossproduct suppliers with its independently derived original-lattice
content maps. No CM worker job remains live and no successor is started.
