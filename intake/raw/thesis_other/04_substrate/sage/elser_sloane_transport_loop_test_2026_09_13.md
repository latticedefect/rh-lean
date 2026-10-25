# Testing whether the Elser–Sloane lift resolves a projected transport mismatch

Date: 2026-09-13

**Result:** with the existing pure-frame transport prescription, retaining the
complementary coordinates restores the full loop action exactly. Repeated
projection produces contraction errors, not a demonstrated chiral obstruction.
The effect is not specific to Elser–Sloane. A genuine imposed minus-sign
holonomy survives the change to parallel/perpendicular coordinates.

The exact Sage run completed with **471/471 assertions passing**.

## Inputs and what was actually tested

- The explicit two-shell Elser–Sloane matrices `R_parallel`, `R_perp` from
  receipt 196 were copied unchanged. Their rows have squared lengths
  `5+sqrt(5)` and `5-sqrt(5)`, respectively; their row spaces are orthogonal.
- The distinct five-shell `[I | phi I]` projection and its conjugate were
  tested as a control. Coordinate projection onto the first four axes was
  a second control.
- The sites are the 12 D3 roots `(0,+/-1,+/-1)` and permutations, with five
  zero coordinates appended. Two sites are adjacent when their dot product
  is 1, so their difference is an E8 root. There are 24 edges, eight triangular
  faces and six square faces.
- Receipt 190 supplies local-frame covariance, and receipt 203 explicitly
  gives telescoping frame links. Here a deterministic proper cubic rotation
  `G_i` maps one base contact direction to each site. The selection uses the
  twelve proper cubic rotations with an even number of coordinate sign
  changes, ensuring preservation of E8 half-roots. Each acts on the first
  three coordinates and fixes the other five; preservation of all 240 E8
  roots is checked directly. Links are `T_ji=G_j G_i^T`.
  These are specified E8 lattice symmetries implementing the pure-frame
  prescription, not a derived microscopic connection.

All 14 faces and 24 edge-backtracking loops were tested for each projection.
The contact motif is not being substituted for the whole quasicrystal. No
acceptance window was supplied or invented. The general identities below
hold for any selected loop, but the physical window may change which loops
exist and does not determine the transport connection by itself.

## Exact results

| Projection | Face loops with compressed action unequal to identity | Face actions equal to minus identity | Negative face determinants | Backtracking mismatches |
|---|---:|---:|---:|---:|
| Elser–Sloane, two shells | 14/14 | 0 | 0 | 24/24 |
| Golden five-shell map | 14/14 | 0 | 0 | 24/24 |
| First-four-coordinate control | 0/14 | 0 | 0 | 0/24 |

Every full eight-dimensional loop action equals identity. Summing every
parallel/perpendicular intermediate-sector contribution also gives identity
exactly. All compressed loop maps are contractions: `I-H^T H` is positive
semidefinite, checked using all principal minors over `Q(sqrt(5))`.

These counts describe the stated gauge choice. They are not invariants of a
physical cell connection. In particular, not equalling `-I` does not classify
every individual eigenphase; the verified contraction bound is the relevant
statement about norm growth.

## Why the effect occurs

Write `P` for the physical orthogonal projector and `Q=I-P`. For successive
eight-dimensional link maps `T_1,...,T_m`, the physically observed final map is

\[
P T_m\cdots T_1 P.
\]

If the complementary component is discarded at each intermediate step, the
map becomes

\[
P T_m P T_{m-1} P\cdots P T_1 P.
\]

They are generally different. Inserting `I=P+Q` between the full transports
shows exactly which paths the second expression omits. For two steps,

\[
P T_2T_1P=P T_2P T_1P+P T_2Q T_1P.
\]

For a forward step followed by its inverse, put `T_2=T_1^T=T^T`. Then

\[
P-P T^T P T P=P T^TQTP=(QTP)^T(QTP)\succeq0.
\]

Thus even a retraced edge shows apparent failure to return after repeated
projection. This is lost complementary amplitude, rather than evidence of
topological frustration. Each projected step is a contraction because `T` is
orthogonal; no sequence of such steps amplifies the Euclidean norm.

The frame links telescope before projection:

\[
(G_0G_{m-1}^T)\cdots(G_2G_1^T)(G_1G_0^T)=I.
\]

The coordinate control preserves the transported three-dimensional subspace,
so it introduces no such loss. Both golden projections mix transported and
discarded directions and hence produce mismatches in this specified test.

## Can hidden coordinates remove a real sign obstruction?

The two-channel action in receipt 190 permits a sign ambiguity. As a control,
put a minus sign on one edge of a triangle (and on its reverse, maintaining
inverse transport). Its full loop product is `-I_8`.

For the invertible combined projection-coordinate matrix
`B = stack(R_parallel,R_perp)`,

\[
B(-I_8)B^{-1}=-I_8.
\]

This passed for all three coordinate splits. A genuine central sign
obstruction is not removed by writing down complementary coordinates.
Compensation would require an additional coupling or a different lifted
representation, not merely the fixed linear projection.

## Consequence for the proposed mechanism

The test supports keeping complementary transport information. It does not
show that twelve contacts force chirality, that eversion is dynamically
selected, or that Elser–Sloane is uniquely required. The current frame-only
connection is flat. A stronger test requires a physically specified
nontrivial connection, its relation to the accepted quasicrystal bonds, and
the rule by which physical and complementary sectors couple.

No chapter, correspondence, existing receipt, or Lean dependency was changed.

Sources read for this test: Chapter 11 receipts 189 and 190 (190 in full),
Chapter 4 receipt 196's explicit projection section, and receipt 203's
transport discussion. Their prior full computation suites were not rerun.

- [Test script](elser_sloane_transport_loop_test_2026_09_13.sage)
- [Machine results](_out/elser_sloane_transport_loop_test_2026_09_13.json)
