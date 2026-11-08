# Next theorem: coprime6 calibration support

Status: **open in Lean**, motivated by exact external classification in V124.
Do not repeat the 29,030,400-path scan or treat its certificate as a Lean fact.
Recover canonical coordination state and establish fresh bounded ownership.

## Exact target

Let S_k be the original complete physical octavian shell of norm k, R_u its
actual normalized left rotation, and Q the actual sphere field norm. Define
the full sphere profiles

    F⁺(x,z)(y) = Q(R_z(R_x(y))),
    F⁻(x,z)(y) = Q(R_x(R_z(y)))       (x∈S₂, z∈S₃),
    F_n(a,b)(y) = Q(R_b(R_a(y)))      (a,b∈S_n).

For every natural n≥1 with Nat.Coprime n 6, and every a,b∈S_n, prove

    Σ_(x∈S₂,z∈S₃) ([F⁺(x,z)=F_n(a,b)] − [F⁻(x,z)=F_n(a,b)]) = 0.   (T)

Brackets are indicators of **equality of functions on the actual sphere**,
not equality at sampled points. Finite sums count every ordered path with
its original multiplicity. Probability normalization divides by |S₂||S₃|;
the square-root normalization is distinct but shares the same zero numerator.
Deduce zero normalized profile-collision calibration a_n after matching the
literal V114 definition and target return normalization. Do not replace (T)
by a statement about a selected list, a toy operator or a single test point.

## Proof suppliers and remaining work

1. Reuse V123 physical lattice closure and
   `DesertOctavian.physical_fieldNorm_integral`. At each physical lattice
   input v, homogeneous extension of a mixed source profile has
   `9 Q(R_z R_x v)=A/6^4`, A integer. A double norm-n target has
   `9 Q(R_b R_a v)=B/n^8`, B integer. Prove that equality on the sphere
   extends to these inputs by degree-eight homogeneity. Coprimality then
   forces the common value to be integral. This general necessary condition
   should be the first small intended-object Lean lemma.
2. Classify or structurally pair **every actual S₂×S₃ path in both orders**
   which passes integrality at all eight original lattice basis inputs.
   V124's exact external certificate has 576 paths, 288 each order, 144 full
   raw matrices, each occurring twice with each sign. Only 16 norm-2 lifts
   and 48 norm-3 lifts occur. Inspect these patterns for an integral-coordinate
   characterization and a sign-reversing bijection preserving the full
   normalized transformation. The cache and a declared list are not suppliers
   of actual-shell completeness. Prove completeness or replace it structurally.
3. Prove excluded paths cannot match F_n(a,b). Pair the remaining paths by
   equality of full maps, so their indicators cancel for every target.
   Conclude (T), then literal calibration zero with all factors accounted for.

The strongest useful intermediate statement is that the signed measure on
full transformations of all basis-integral source paths is zero. Equality
of each paired matrix suffices for every nonlinear test; merely a zero sum
of matrices does not. Keep order, factor labels and both sign counts even
after pairing because interior insertion can distinguish histories.

## Evidence to reuse

- V123 `LatticeClosure.lean`, `LatticeIntegral.lean`, `MixedProfile.lean`,
  `OddProfileFilter.lean` and its verified build; original physical scale12.
- V124 `discovery/counts/coprime_paths.cpp`, `coprime6-paths.csv`,
  `coprime6-certificate.json`, `REPRODUCE.md`, `REVIEW-discovery.md`.
  The independent review recomputed all 576 matrices and 4,608 exact values.
- `basis12.txt` is exactly the eight original `octB` rows. For stored data,
  `9Q = 9 fieldNormPoly(L_z12 L_x12 b12)/(12^24*6^4)`. Integrality requires
  divisibility of the integer field norm by 2^52 and 3^26.
- V114 `returns/WORD_STATE.md`, `source/REVIEW-word-state.md` and source
  definitions for the exact profile-collision/calibration convention.
- V124 Lean history theorem and complete-shell fixed-i compensation:
  local insertion does not supply a complete-source gain.

Do not infer equality from the four-point modular buckets or discard their
zero-net entries. The final certificate screens individual paths and groups
complete matrices. Historical cache completeness remains external.

## Decision and release boundary

If (T) is proved, this fixed (2,3) reader cannot calibrate prime-power returns
p^k with p≥5. This is a scoped obstruction and a design constraint for a new
source/reader, not a proof that all desert mechanisms fail. Then inspect
which arithmetic support or retained-history observable a replacement needs;
preserve V112's growing-carrier work and exact actual-height connection.

No signed bound follows from (T). Keep every original Mangoldt weight,
prime power, taper, cutoff and required height in subsequent comparisons.
The three RH obligations remain uniform transfer, independent signed control,
and the exact moving-height implication. Complete this bounded proof only
with fresh Lean validation, named axiom audits and independent semantic review;
then update the minimal map and checkpoint before the next discovery task.
