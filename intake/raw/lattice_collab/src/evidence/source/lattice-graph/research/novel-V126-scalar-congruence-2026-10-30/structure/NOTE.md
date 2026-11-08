# V126 scalar congruence structure

Status: **paper argument supported by exact finite residue calculations; not
Lean verified**. This is a candidate route to V125 (P), for both actual orders.
No source-shell pair scan was repeated. No RH obligation is closed.

## Actual arithmetic and normalization

Use the original coefficient lattice `latticeVec c`, physical scale `/12`,
`starZ`, and the four integer quadratic forms `latticeN/Q/C/E` from V123
`LatticeIntegral.lean`. Write these forms as N,Q,C,E and put

    A = 3N² + Q² + 2QE − 2E² − C²,
    B = 3NQ − C(Q − 2E),
    I = A² − 2B² = 9 fieldNormPoly(physicalVec(latticeVec c)).

For the actual composition w=z⋆(x⋆v), or its reverse, with norms 2 and 3,
`9F(v)=I(w)/6⁴`; moreover N(w)=6N(v). These are the actual octavian product
and field-norm polynomial, not ordinary commutative multiplication.

Two integer arithmetic reductions:

1. If 2 divides N, then **16 divides I iff 2 divides each of Q,C,E**.
   The valuations of A² and 2B² have different parity, so divisibility by16
   is equivalent to 4 dividing both A and B. Reducing those conditions modulo2
   gives Q=C and QC=0, hence Q,C even. Modulo4 the A condition then gives E
   even. The converse is direct.
2. If 3 divides N, then **81 divides I iff 3 divides each of Q,C,E**.
   The form a²−2b² is anisotropic modulo3, so 81|I iff9|A and9|B. Modulo3,
   A=(Q+E)²−C² and B=−C(Q+E); these force3|C and3|(Q+E). Substituting into
   A modulo9 gives A=−3Q², hence3|Q and3|E. The converse is direct.

Consequently, for either mixed order the profile integrality premise is
exactly the statement that Q,C,E of every unnormalized output are divisible
by6. This reduction is universal paper algebra; it needs a Lean theorem.
`check_evidence.py` additionally verifies the finite arithmetic residue checks.

## Explicit frame, without a covolume premise

Reuse the eight axis rows X in V125 `discovery/structure.json`, W equal to
`diag(1,2,3,6,1,2,3,6)`, and C_frame=X W octB/144. Here octB has basis columns.
The checked identity X W Xᵀ=288I gives, for frame coordinates d=C_frame c,

    physicalVec(latticeVec c) = Σ d_j axis_j/2,
    N = (Σ d_j²)/2.

Every column of C_frame is integral except column1, whose entries are all
±1/2. Thus d has either all integer or all half-integer coordinates, and
**d is integral iff original coefficient c1 is even**. No equality with the
whole abstract E8 lattice is needed below; this explicit inclusion suffices.
Equivalently define the integer vector D=2 C_frame c. Every D coordinate has
parity c1, and ΣD_j²=8N. The stored frame residues use2 inverse modulo3;
a zero frame residue is exactly3 dividing D_j. If c1 is odd, such a D_j is
an odd multiple of3, hence D_j²≥9. This integer formulation avoids choosing
representatives for half-integer frame coordinates.

## Norm-two outer factor

The conjugate-input argument from root's outer-factor formalization extracts
16|I(x⋆b_j) when x is the outer norm-two factor, from the actual full-input
mixed-profile premise. The first arithmetic reduction gives Q,C,E=0 modulo2
on these eight products. Together with N(x)=0 modulo2, exactly two original
coefficient residues pass:

    x ≡ 0 or e7 (mod 2).

`residue2.py/json` checks the 256 coefficient residues directly using the
original multiplication table. It also supplies seven Boolean-ring polynomial
identities proving coefficients c0,...,c6 vanish: each identity is a sum of
N and the24 basis-output Q/C/E forms multiplied by a constant or one variable.
There are at most30 terms per identity. These are candidates for short
`ZMod 2` ring proofs with `a²=a`, not already Lean proofs.

All eight saved axes have coefficient residue e7. More strongly, c0,...,c6
even makes the explicit frame coordinates integers of common parity.
N(x)=2 gives Σd_j²=4. Common odd parity would giveΣd_j²≥8; hence every d_j
is even, and exactly one coordinate is±2. Therefore x is one of the16 signed
axes. This argument needs neither a cached shell list nor E8 covolume.
The zero coefficient residue is independently impossible for norm2 because
x=2u would imply2=4N(u) with N(u) an integer.

## Norm-three residue restriction

For an outer norm-three factor z, the conjugate-input argument extracts
81|I(z⋆b_j). By the second reduction, N,Q,C,E modulo3 give the following
**seven** coefficient residues, exhaustively checked by `residue3.py/json`:

    0, ±e6, ±e7, ±(e3−e5+e6−e7).

This is the union of three lines, not a three-dimensional subspace. Each
nonzero residue has exactly five zero coordinates in the explicit frame
modulo3. If coefficient c1 were odd, all integer coordinates D=2d would be
odd, and those five divisible-by3 coordinates would giveΣD_j²≥45. Norm3
instead givesΣD_j²=24. Thus every compatible outer norm-three factor has integer frame coordinates,
and its original coefficient c1 is even.

The same argument works after each of the eight fixed norm-two axes acts
on the left. `transport3.py/json` checks, separately for every axis a, all
6561 coefficient residues z modulo3 under

    N(z)=0 and Q,C,E of a⋆(z⋆b_j)=0 for all eight basis inputs.

Each axis has exactly seven passing residues; each nonzero residue again
has five zero frame coordinates modulo3. The zero residue has eight.
Hence norm3 excludes half-integer frame coordinates in every transported case.
Sign changes of a do not alter these quadratic constraints.

A bounded attempt to replace the 6561-case calculation by constant-multiplier
quadratic certificates found only c2² in the span of the25 defining forms
(9 terms). After c2=0, neither the other required squares nor any anisotropic
sum of two squares from their five-dimensional linear span is obtained this
way. The saved `square_certificates` and sequential search fields record
this failed shortcut. This does not rule out higher-degree certificates.

## Both-order candidate proof of (P)

Root's `input-tests/mixed_mod2.py/json` independently checks the complete
finite residue predicate. Once x is nonzero modulo2, N(x)=0, N(z)=1, and
all mixed basis outputs have Q,C,E=0 modulo2, it gives, for **both** orders,

    coefficient0(x⋆z) ≡ coefficient1(z) (mod2).

There are120 passing nonzero-x residue pairs per order, with no exceptions to
this identity. The zero-x class must be excluded by N(x)=2 as above.
The original basis scalar row is exactly2·scalar=coefficient0, so this is
an octavian scalar-parity statement. The basis-only2-adic counterexamples
and root's full-input2-adic failures remain valid: the identity does not
force coefficient1(z) even without the3-adic and norm input.

* **Order x then z:** extract the outer norm-three condition. The seven-class
  restriction and norm bound give coefficient1(z) even. Apply the mixed
  modulo2 identity to conclude coefficient0(x⋆z) even, hence integer scalar.
* **Order z then x:** extract the outer norm-two condition, classify x as a
  signed frame axis, and use the corresponding transported modulo3 predicate.
  The same norm bound gives coefficient1(z) even; use the same mixed modulo2
  identity to obtain integer scalar.

This route avoids canonical shell enumeration and does not require listing
all18 outer norm-three lifts. It uses only the actual polynomial/multiplication
identities, finite residue predicates, and a short sum-of-squares bound.

## Exact remaining Lean obligations

1. Prove the16/81 arithmetic equivalences over integers and connect the
   numerator/normalization to each actual profile order.
2. Prove the coordinate multiplication/form congruence suppliers directly
   from the original definitions; the JSON multiplication table is evidence,
   not an allowed assumption.
3. Kernel-check the nonzero-x mixed modulo2 trace identity over actual
   coefficient residues. Root owns the independent finite data for this lemma.
4. Kernel-check the norm-two residue lemma (the Boolean certificates offer
   an alternative to256 cases), and the standalone/transported modulo3
   frame-zero restrictions (nine tables of6561 cases, or smaller algebraic
   certificates). Keep default proof limits and avoid native-decision axioms.
5. Prove the explicit frame identities, parity facts and norm bounds. Derive
   the16-axis classification directly fromΣd_j²=4; do not import cached
   completeness or the E8 covolume argument.
6. Assemble both orders, build/audit exact declarations, and obtain an
   independent semantic review before claiming (P) proved.

After (P), V125 full-sum reindexing(T), literal calibration and all three RH
obligations still remain separate. The root and coordinator own that map.

## Reproduction and ownership

Run from repository root, in this order:

    python3 lattice-graph/research/novel-V126-scalar-congruence-2026-10-30/structure/residue2.py
    python3 lattice-graph/research/novel-V126-scalar-congruence-2026-10-30/structure/residue3.py
    python3 lattice-graph/research/novel-V126-scalar-congruence-2026-10-30/structure/transport3.py
    python3 lattice-graph/research/novel-V126-scalar-congruence-2026-10-30/structure/check_evidence.py

All computations use exact integers/rationals. `prepare.py` is imported only
for original basis/multiplication definitions; its shell-cache loader is not
called. The norm-three transport uses8×6561 residue classes, not source pairs.
No live jobs remain after these commands. This worker owns only this directory
and its task packet. `manifest.json` records exact source and artifact hashes.
