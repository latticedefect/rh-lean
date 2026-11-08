# Independent V126 discovery review

Verdict: **PASS as an exact-external-supported paper route for both orders**.
Reviewer `/root/v126_review`, a fresh nonauthor, 2026-10-30. This is not Lean
verification of (P). The finite classification and frame/assembly claims
remain outside the completed Lean chain. No source-shell pair scan was repeated.

## Independent checks and exact scope

After root confirmed the structure and input-test freeze, the reviewer
checked all 18 manifest entries and independently replayed the small residue
predicates with a separate inline Python/SymPy/NumPy calculation. It read
V115's actual `OriginalOctavians24.lean`, verified byte equality with the
generation source used by the discovery scripts, rebuilt the basis matrix
and all 512 product coefficients directly from `starZ`, and compared the
entire result with `residue2.json`.

The reviewer separately expanded `N,2*cm2,3*cm3,cm2−3*cm6` after substituting
`physicalVec(latticeVec c)=B*c/12`; all four symbolic polynomials agree exactly
with V123's integer coefficient forms. This checks the coordinate model
without treating the JSON table or the author's extracted form evaluator
as a mathematical assumption. Finite enumeration then used these independently
derived integer quadratic forms and multiplication tensor. All values are
exact integers or rationals; bounded arrays use int64 only at small residues.

The successful independent command exited zero with the following results:

| Predicate | Classes checked | Passing result |
| --- | ---: | --- |
| Norm-two single factor modulo 2 | 256 | Exactly `0,e7` |
| Norm-three single factor modulo 3 | 6561 | Exactly seven saved residues |
| Each of eight transported norm-three predicates modulo 3 | 6561 each | Exactly seven saved residues per axis |
| Each mixed order modulo 2 | All 256×256 factor residues, filtered by norm parity | 240 passing pairs; 120 with nonzero x |

For every standalone or transported mod-3 predicate, the zero residue has
eight zero frame coordinates and each other passing residue has five. The
complete passing sets agree with the saved JSON, not only their cardinalities.
For each mixed order, the eight basis tests select the same pairs as checking
all 256 input residues. Every nonzero-x pair satisfies
`coefficient0(x⋆z) ≡ coefficient1(z) (mod 2)`; 64 of the 120 have odd trace.
The zero-x class contributes the other 120 pairs and is excluded at norm two
by `x=2u ⇒ N(x)=4N(u)`. These checks confirm that dyadic integrality alone
does not force scalar integrality.

This replay loaded no shell cache, called no author `main`, and wrote no
source or frozen artifact. The scripts and full residue tables pinned below
provide the saved reproducible calculations. The earlier 29,030,400-path
scan and bounded additional-input probe were not rerun or used as universal
completeness premises. The failed low-degree certificate search remains
only a report about that search; it is not a general impossibility result.

## Frame and both-order argument

The reviewer checked the exact matrix identities
`X W Xᵀ=288 I`, `C=X W B/144`, and `DᵀD=8 BᵀWB/144` for `D=2C`.
Every entry of D is integral and `D_ij ≡ 1_(j=1) (mod 2)`. Consequently
`Σ(Dc)_j²=8N(c)` and all entries of `Dc` have parity `c1`.
To make the physical scaling explicit: the stored rows X are scaled by 12;
writing `d=Cc`, the raw identity is `Bc=Xᵀd/2` and the physical identity is
`Bc/12=Xᵀd/24`. Equivalently, in terms of actual norm-two physical axes
`a_j=X_j/12`, the physical vector is `Σ d_j a_j/2`.

If `c0,...,c6` are even, d is integral and its coordinates have common parity
`c1/2`: the half-integral column is column 1, while column 7 is even.
Norm two gives `Σd_j²=4`. Eight odd coordinates are impossible; even d then
has exactly one coordinate ±2. Exact reconstruction gives one of the sixteen
signed axes, without an E8 covolume or cached-shell completeness premise.
Each saved positive axis was independently checked to have norm two,
integer original coefficients, and frame coordinate vector `2e_j`.

For norm three, each accepted mod-3 class has at least five coordinates of
`Dc` divisible by 3. If `c1` were odd, these would be five odd multiples of 3,
giving `Σ(Dc)_j²≥45`, while norm three gives exactly 24. Thus `c1` is even.
Zero frame residues are unchanged when passing between C modulo 3 and D
modulo 3 because 2 is invertible. Negative axes need no extra table: the
output forms are quadratic, so their constraints are unchanged by sign.

For order `x` then `z`, with norms two and three, the proved outer-factor
extraction supplies the norm-three single-factor constraint. Its seven-class
restriction and the norm bound make `c1(z)` even; the mixed mod-2 identity
makes the product's coefficient zero even. For order `z` then `x`, extraction
first restricts x to a signed axis; the corresponding transported mod-3
predicate gives the same parity conclusion for z. In both orders, the
original scalar row is `B[0,:]/6=(1,0,...,0)`, so
`2 * scalar(physicalVec(latticeVec c))=c0`. This completes the paper argument
for an integer **octavian scalar coordinate**, not an embedding real part.

The argument requires the all-physical-input integrality premise (or a
profile collision that supplies it). Outer-factor extraction evaluates at
conjugate-product inputs; this review does not claim the stronger statement
that eight original basis tests by themselves suffice for (P).

## Remaining Lean obligations

The frozen `structure/NOTE.md` was written before the local-congruence bundle
finished. Its statements that the integer 16/81 equivalences still need Lean
are superseded by the independently reviewed `LocalCongruence.lean`, including
the 1296 equivalence. Preserve that note as provenance; do not reassign those
completed arithmetic proofs.

What remains is:

1. Connect the actual lattice product coefficient vectors, norm identities,
   profile normalization, and divisibility premises to the proved integer
   reductions. Reuse `physical_latticeProduct`, `latticeFieldInteger_eval`,
   the denominator bridge, and outer-factor extraction.
2. Kernel-check the mixed nonzero-x mod-2 coefficient identity over the actual
   coordinate formulas, including the norm-two exclusion of the zero class.
3. Kernel-check the norm-two residue restriction and the standalone/eight
   transported mod-3 frame-zero restrictions; use default proof limits and
   no native-decision axiom. The Boolean identities or smaller algebraic
   certificates may replace enumeration, but JSON is not an assumption.
4. Prove the displayed frame identities, parity facts, sixteen-axis deduction,
   sign invariance, scalar-row identity and norm-three contradiction in Lean.
5. Assemble both ordered intended-object statements of (P), obtain a clean
   fresh build and named axiom audit, and obtain independent review.

Full signed-sum reindexing (T), literal calibration, uniform transfer, the
independent signed bound, and the exact RH implication remain distinct.

## Reviewed SHA-256 pins

| File | SHA-256 |
| --- | --- |
| `structure/manifest.json` | `d18f88d14b0cdaabadbc8daf18bfbf20ff8165efb51b4bbf6a3df42e421f3d91` |
| `structure/NOTE.md` | `f1849cc87710fb751592932fe3391d845a56937061b7c0d7e27d34fdb2029abc` |
| `structure/residue2.json` | `e863c5dda1fa1a2118c4155248c0b811d95beebfd476988cf06aca419358cdac` |
| `structure/residue3.json` | `1d6d5792823e4fbf9f29dea922d13b02d6a833a9bb2636162ffe96d00b391820` |
| `structure/transport3.json` | `bb2a0c10b4eef297fe573eeafa9bc824f42507ef80f0a5d39ff0b23fd55d8d70` |
| `input-tests/mixed_mod2.py` | `15988b82048dce4a4e2e6d23b2e124ec40b2d70d279e06bb4186e91299a19da1` |
| `input-tests/mixed_mod2.json` | `9f77cf4e03116e12b278983ae392b1d7e39a061aa1c14a7dd0e3556ee3adf989` |
| `input-tests/NOTE.md` | `e6b1d143eaa73fd7f6d41f2bae6833d0e4903cebd09fb0abfd11f3177ba633a7` |

The manifest additionally pins all three reproduction scripts, their logs,
the exact arithmetic checker, the original multiplication source, V123's
forms, and V125's frame. All matched on review. No reviewer jobs remain.
