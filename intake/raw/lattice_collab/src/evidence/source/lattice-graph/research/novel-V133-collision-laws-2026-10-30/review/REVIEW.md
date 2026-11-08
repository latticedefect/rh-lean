# Independent V133 proof review

**PASS at the stated universal algebraic Lean scope.** Reviewer:
`/root/v133_reviewer`, 2026-10-30. I did not author the mathematical sources.
The root authored the final additions to DefectKernel; the formalizer authored
the other proof modules. The separate collision-profile classification remains
paper/external evidence. No RH obligation is closed.

## Exact verified statement

All products are the actual `DesertOctavian.star` from the unchanged V115
ClockAlgebra source, with octavian conjugation and the literal order

    T(v) = a ⋆ (bar(b) ⋆ v),
    Δ(v) = T(c ⋆ v) − (T(c)) ⋆ v.

The norm is `q(x)=Σ w_k x_k²`, with
`w=(1,2,3,6,1,2,3,6)`, and the inner product uses those same weights.
The energy `E` is the sum of `q(Δ(e_k))` with coefficients
`(6,3,2,1,6,3,2,1)`. Thus over the reals it is six times the weighted
Hilbert–Schmidt squared norm; there is no unweighted basis substitution.
`gram3` is the explicit scalar 3×3 Gram determinant expansion.

The following endpoints are verified, in namespace `DesertOctavian.V133`:

| Declaration | Exact scope |
| --- | --- |
| `defectEnergy_eq_gram3` | For every commutative ring and every a,b,c, `E=96*gram3(a,b,c)`, with no nonzero or independence hypotheses. |
| `factorization_iff_gram3` | For real a,b,c, the displayed factorization holds for **every** v iff `gram3=0`. |
| `factorization_iff_plane` | For real a,b,c with explicit `0<gram2(a,b)`, factorization holds iff `c=r•a+s•b` for real r,s. |
| `gram2_nonneg` | `gram2(a,b)≥0` for every real pair. |
| `factorization_of_gram2_zero` | If real `gram2(a,b)=0`, every c and v factor, including zero-factor cases. |
| `defectEnergy_projection_residual` | The generic identity `gram2*E=96*q(residual)` holds without division or a nonzero hypothesis. |

Here `gram2=q(a)q(b)−〈a,b〉²` and the residual is
`gram2*c−(q(b)〈a,c〉−〈a,b〉〈b,c〉)a−(q(a)〈b,c〉−〈a,b〉〈a,c〉)b`.
The positive-Gram2 condition in the plane theorem is retained explicitly.

The trace proof checks the literal PB basis products in Lean, proves all
eight final-coordinate polynomial identities, and extends by complete basis
expansion. It does not import a Python table result as a premise. Norm
composition and paired multiplication derive the degree-six energy identity.
For the real kernel, every inverse metric coefficient is strictly positive;
vanishing energy first gives all basis values zero and then all input values
zero by linearity. The projection residual justifies division only in the
positive case. The zero case separately treats q(a)=0 and otherwise uses the
two-vector residual, so no degenerate factor is discarded.

The upstream actual-to-original integer multiplication/norm bridges are
audited. No analytic estimate, profile-preserver classification, or other
open supplier is a hypothesis of these algebraic theorems. The earlier
paired-operator and quadratic-annihilator results formalize the existing
V114 supplier; they are not claimed as a new discovery or as a minimal
polynomial of degree exactly two.

## Independent machine evidence

The controlling author freeze has SHA256
`88141bb9899242b71ba6e572871ceb19d3855948a6aa0435de13e361b9b44d5f`.
All 18 controlled author files, the freeze itself, and six imported local
source/object paths were hashed before and after the independent build and
remained unchanged. Exact hashes are in `REVIEW_VALIDATION.json` and the
two identical `source-at-build-*.json` files.

The independent command was
`python3 lattice-graph/research/novel-V133-collision-laws-2026-10-30/review/run_build.py`.
It invoked the frozen check.sh with a newly created output directory
`review/build-fresh.s1lu5q0k`, compiling OperatorLaw, Defect, DefectEnergy,
DefectKernel and Audit in order. It exited **0**, with no warnings or errors.
All five `.olean` hashes equal the author's `build-final.JXGd2P` objects.

The image is pinned to
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`,
networking is disabled, sources/dependencies are mounted read-only, and proof
limits are unchanged. A separate container invocation recorded Lean 4.28.0,
commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, and mathlib commit
`8f9d9cff6bd728b17a24e163c9402775d9e6a365` in `toolchain.log`.

Independent source inventory agrees exactly with **52 public + 87 private +
18 upstream = 157** named transitive audits. Every expected name occurs once;
there are no missing or unexpected names. The only axioms are `propext`,
`Classical.choice`, and `Quot.sound`. Public/upstream names use `#print axioms`;
private names use numeric Lean names, a required environment-existence check,
and the same `Lean.collectAxioms` collector. I inspected that audit code. No
custom structures/inductives add separate generated declaration families;
elaborator auxiliaries are included transitively. There are no admissions,
custom unproved axioms, native proof shortcuts, or raised proof limits.

The three imported local modules—OriginalOctavians24, OctavianTypes and
ClockAlgebra—and all three corresponding V115 objects independently match
the preserved V131 release manifest. Their unchanged prior builds were
reused; the new modules were rebuilt. Root separately owns preservation of
the wider prior source inventory.

## Separate paper/external collision argument

**PASS at its stated paper/external scope**, with the field-norm-preserver
descent kept explicit. `paper_check.py` independently reconstructs the actual
V115 multiplication table without executing author discovery scripts. It
verifies all eight complete multiplier systems and nonzero maximal minors,
both rank-six factorization kernels and displayed planes, the original
lattice realization of the norm-three factor, the nonidentity value 73/729,
the four linked-sign residual ranks 52,52,55,55, and the positive-definite
isotropic obstruction. It also checks the general plane sign formula.
The full discovery manifest's 13 hashes remain unchanged. This exact
external calculation is not a Lean premise or a new shell scan.

The paper's compressed use of the two-factor Gram theorem for A_b can be
justified explicitly. Write b=s*1+t*h+v as in DISCOVERY. Outside its identity
exceptions, `c0=t*1−s*h` is nonzero and belongs to the displayed kernel
`A_b L_c=L_(A_b c)`. Inverse multiplication therefore gives
`A_b=L_(A_b c0)L_bar(c0)/q(c0)`. Since `A_b²=−I`, it is nonscalar, so these
two factors are independent and the Gram law makes the kernel exactly a
plane. This explanation repairs no mathematical claim and requires no
change to the frozen discovery report.

The proper exceptional outer-map locus is defined by ranks/minors; its
complete classification is still open. The paper passage from a full
profile collision to a semilinear field-norm preserver remains unformalized.
Consequently the two-plane **profile** restriction is not promoted to Lean
by this review. Neither this restriction nor the universal energy identity
provides a shell-count exponent, original-weight signed bound, uniform
actual-height transfer, or exact RH implication. No histories, signs,
multiplicities, prime powers, weights, heights or cutoffs are removed.

`verify_review.py` reproduces the hash/inventory/object/audit checks. There
are no live review jobs and no remaining review work at this frozen scope.
Root owns integration and packet/map updates; coordinator owns canonical
checkpointing. Later mathematical source changes require reassessment.
