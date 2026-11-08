# V207 (+,-,-) full CM discovery

Evidence: **exact external coefficient certificate and paper argument only**.
No new Lean proof, shell enumeration, lattice primitivity theorem, identity
profile classification, signed mixedGate estimate or RH implication is claimed.
The accepted frontier remains V206 claim175. The V206 partner script guided
the calculation layout; none of its sign-specific conclusions was assumed.

## Actual objects and complete coefficient check

Write q=ClockAlgebra.normSq and E_f(x;i,j)=V205.cmEntry f x i j. Retain the
literal multiplication `star x v`, with x on the left. V205
`linkedTransport x y n m true false`, n,m>0, asserts on **every real v**

    cm2(star y v) = r cm2(star x v)
    cm3(star y v) = -r cm3(star x v)
    cm6(star y v) = -r cm6(star x v),       r=m/n>0.

For actual physical norm scales n=q(x), m=q(y), the additional norm equation
is q(y)=r q(x). Accepted V205 support gives x and y each in the union of the
literal coordinate cuts A={0,2,4,7} and B={1,3,5,6}. Here “in A” means all
coordinates outside A vanish; it is not the first disjunct of `supportCut`.

`pmm_constraints.py` parses star, q and all three cm forms directly from
ClockAlgebra.lean. It constructs all **109 rows by 36 monomials**: q and the
36 upper-triangular polarized entries for each of cm2,cm3,cm6, in lexicographic
(i,j) order. Off-diagonal ordinary polynomial coefficients are twice the
polarized entries. A second direct substitution/expansion verifies every one
of the 108 CM rows, and directly verifies norm multiplicativity. The complete
matrix, every four-cut RREF, source hashes and runtime versions are saved in
CERTIFICATE.json. No finite vector sample supplies these identities.

## Four cut cases

Use the following block norms and ordered blocks:

| Cut | x in cut order | U-plane, U(x) | V-plane, V(x) |
|---|---|---|---|
| A | (a,b,c,d)=(x0,x2,x4,x7) | (0,7), a²+6d² | (2,4), 3b²+c² |
| B | (a,b,c,d)=(x1,x3,x5,x6) | (1,5), 2a²+2c² | (3,6), 6b²+3d² |

Always q(x)=U(x)+V(x). For **AA and BB**, the exact q+CM system is equivalent
to these six scalar equations:

    U(y)=r V(x),     V(y)=r U(x),
    y_i y_j = -r x_i x_j       (i in U-plane, j in V-plane).

The rank in 20 formal lifted monomials is six. The same six equations also
span the CM-only system; q is redundant here. These statements include every
zero coordinate and do not divide by a coordinate or a block norm.

For **AB and BA**, the q+CM lifted system has rank twelve and its rowspace
equals U(x)=V(x)=U(y)=V(y)=0 plus all eight separate cross products zero.
The **CM-only** lifted system has rank eleven, not twelve. This distinction
does not create a nonzero real solution: the single positive-sign identity
below implies q(y)=-r q(x), and both norms are nonnegative. Thus every
opposite-cut real solution is x=y=0, whether or not the q equation was added.
Positive physical norms exclude both AB and BA.

The first run incorrectly tested linear redundancy of the q row also on
opposite cuts; the retained diagnostic is
`.build/v207-cm/initial-cm-rank-diagnostic.stderr`. Inspection found the
11-versus-12 rank distinction above. The corrected script records both ranks
explicitly and passes; the paper real-positivity argument is separate from
formal lifted-monomial linear algebra.

## Complete real partner law, including degeneracies

On a fixed same cut, write x=(x_U,x_V), U=U(x), V=V(x).

If U,V>0, every real partner with r>0 has the form

    y_U=t V x_U,        y_V=-t U x_V,
    r=t² U V,           t!=0.

In cut A order this is t(Va,-Ub,-Uc,Vd). In cut B order it is
t(Va,-Ub,Vc,-Ud). Conversely each such choice satisfies the entire q+108 CM
system. The script verifies all 218 residuals identically. In particular
q(y)=t²UV(U+V). For rational nonzero x,y, t is rational: recover it from any
nonzero U-coordinate, dividing y_i by V x_i.

Paper necessity: the four cross products form the rank-one outer-product
identity y_U y_V^T=-r x_U x_V^T. Since x_U and x_V are nonzero, some product
is nonzero. Choose those coordinates. Their nonzero product makes the
corresponding y coordinates nonzero, and the two row/column equations imply
y_U=k x_U, y_V=l x_V for scalars k,l with kl=-r. The norm swap gives
k²U=rV. Setting t=k/V yields r=t²UV and l=-tU. This argument allows either
coordinate within each nonzero block to vanish.

The boundary cases must be kept separately; the generic formula with UV=0
would incorrectly return only zero:

* U=0<V: x lies in the V-plane. Every y lies in the U-plane, in any direction
  satisfying U(y)=rV. Every such y is a partner.
* V=0<U: x lies in the U-plane. Every y lies in the V-plane, in any direction
  satisfying V(y)=rU. Every such y is a partner.
* U=V=0: x=0 and y=0. For fixed r>0 this is the only zero-norm solution.

These follow directly from the six equations and positive definiteness. In
addition, in each of the four source-plane/target-plane cases the script
uses independent symbolic coordinates and checks that all 109 residuals
are polynomial multiples of the single required norm equation (436 exact
checks). Thus no coordinate-axis degeneration was omitted.

## Small coordinate suppliers for a possible later Lean endpoint

The new source-derived norm-sign identity is

    E_cm2(x;0,1) = x0²-2x1²+3x2²-6x3²+x4²-2x5²-3x6²+6x7².

It is q(x) on A and -q(x) on B. A short new Lean proof can unfold cmEntry,
rewrite star_add_right and V205.star_coord_0/V205.star_coord_1, simplify cm2,
and ring.
Then V205.entry_transport with sign +1 excludes AB and BA at positive scales
and positive source norm. This identity itself is not yet Lean verified.

Every needed raw cross-product supplier already exists in accepted V205:

| Cut | Accepted V205 theorem | Restricted right hand side | Divide transported equality by |
|---|---|---|---|
| A | entry_cm3_0_0 | 2 x0 x2 | 2 |
| A | entry_cm3_0_6 | 2 x0 x4 | 2 |
| A | entry_cm3_0_7 | -12 x2 x7 | -12 |
| A | entry_cm3_0_1 | 4 x4 x7 | 4 |
| B | entry_cm3_0_0 | 4 x1 x3 | 4 |
| B | entry_cm3_0_5 | 4 x1 x6 | 4 |
| B | entry_cm3_0_4 | 4 x3 x5 | 4 |
| B | entry_cm3_0_1 | -4 x5 x6 | -4 |

For each row, `entry_transport cm3 x y n m (-1)` gives
n*y_i*y_j=-m*x_i*x_j without division by a coordinate or norm. The script
parses and verifies the full RHS of all eight referenced source statements.
Thus these necessary products need no new large coefficient calculation in
Lean. Accepted V206.entry_cm3_0_2 is also a universal real-vector identity;
its restrictions are U-V on A and -U+V on B. Together with the norm transport
it supplies the two block-norm swaps, if a full partner formalization is
later selected. No such formalization was started.

## Reproduction, scope and next action

From `/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab`:

```sh
python3 research/candidates/v207-remaining-signs/cm/pmm_constraints.py > .build/v207-cm/pmm-certificate.json
```

Python 3.13.5 and SymPy 1.14.0; the exact executable, platform, script hash
and five inspected source hashes are recorded in the certificate. The final
run exits 0 with empty `.build/v207-cm/pmm-run.stderr`. The checked certificate
is copied unchanged to this directory as CERTIFICATE.json.

This derivation is over real coordinates and positive scales. It has no
special prime or norm exception. **It proves no original octB integrality,
content, primitivity, coprime, p=2 or p=3 arithmetic assertion.** Root owns
those separate suppliers, including the potential factor-three exception.
No sign-permutation symmetry or V206 arithmetic hypothesis was imported.

Next: root reconciles the concrete block pairs (0,7)|(2,4) and (1,5)|(3,6)
and cross-product suppliers with its independently derived original-lattice
content map. Select a universal arithmetic statement only after that check.
Any mathematical promotion still needs full intended-object Lean proofs,
reproducible builds, transitive axiom audit and independent review. The
(-,-,+) task remains unstarted. No worker job remains live.
