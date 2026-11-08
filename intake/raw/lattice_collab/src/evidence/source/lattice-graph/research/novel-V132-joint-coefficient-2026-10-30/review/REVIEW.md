# Independent V132 review

2026-10-30. Reviewer: `/root/v132_exact_review`, independent of the discovery
author. **PASS at paper-argument and exact-external finite scope. NO NEW LEAN
CLAIM.** No material defect was found in the frozen reduction, computation,
normalization or stated limitations. V131 remains the Lean frontier.

The frozen calculation establishes, with the explicit paper profile criterion
and E8 shell-count dependencies,

    a₂ = -5963/117600,
    a₄ = -543373/11095560,
    a₄ - a₂ = 384721/221911200 ≠ 0.

This rejects V131 screen equation (7), the selected reader's fixed nonzero
constant full-profile calibration. It does not reject other readers, a
controlled varying coefficient, or the richer indexed state. No universal
signed estimate, original-weight defect bound, transfer or RH implication
is certified here.

## Actual model and full-profile reduction

The replay parses the original `Octavians24.starZ` and `octB`. An additional
reviewer check confirms the complete star expression matches
`ClockAlgebra.star`; the three symmetric matrices are exactly `cm2`, `cm3`,
`cm6`, including off-diagonal factors of two. `UNIT=CO[4].T` is actual left
multiplication by physical `unitI=(0,0,0,0,1,0,0,0)`. The original lattice is
the integer span of the rows of `octB`; its inverse membership test matches
`OctavianLattice.IsOctavian`. Exact norm `144n` means physical norm n under
`physicalVec k=k/12`, hence matches `ShellIndex n` and the intended rotation.

Starting from all signed `(ε,x,z)` histories in V131 equation (4), cancellation
of the common inner rotation in whole-function equality leaves
`Q R_j R_i A_b=Q`, where `A_b=R_b H R_b⁻¹`. Each positive outer z has all r₂
inner histories, and each negative outer x has all r₃, giving precisely
the S₃ average minus the S₂ average. Precomposing with `(R_i A_b)⁻¹` gives

    Q R_j = Q A_b⁻¹ R_bar(i).

The order is correct. Since `A_b²=-I` and Q is even, its right side may use
`A_b` in place of `A_b⁻¹`. The computation constructs
`A_b=L_(12b) H L_(12bar(b))/(144m)`. No octavian reassociation is involved.

The V114 factor argument extends to these rational q-similitudes. After
normalization, the four embedding-modulus factors are distinct positive
semidefinite rank-two real quadratic forms, each with maximum 4 on q=1.
They are irreducible over ℝ: a product of two independent real linear forms
changes sign, while proportional factors give rank one. Unique factorization
matches factors; their common maximum removes proportionality. Rational
independence of `1,√2,√3,√6` then forces exactly the four sign patterns
`(ε,δ,εδ)` on the three rational forms. Conversely these signs permute the
four factors. Invertible pullback preserves nonzero forms and equality.
This validates the canonical first-nonzero signs and complete 108-entry keys
at paper scope, without sampled profile comparisons.

## Coverage, multiplicities and exact arithmetic

S₂ and S₃ are independently checked for distinctness, exact norms and original
lattice membership. The norm-four generation uses every product of the 1080
antipodal S₂ representatives, restores both signs, and produces 17520 distinct
members of norm four. Completeness of these sets uses the existing paper E8
formula `r_n=240σ₃(n)` (2160, 6720 and 17520). Cardinality plus membership
then exhausts the actual shell. This is an explicit dependency, not a new
Lean enumeration or an inference from a search plateau.

Every outer index appears exactly once among 858 S₂ and 3087 S₃ profile groups.
The grouped lookup multiplies each result by the complete outer multiplicity;
antipodal i representatives are multiplied by two; the j lookup stores every
shell occurrence. Equality uses all coefficients, with ordinary dictionary
collision resolution. Denominator divisibility is a necessary condition for
matching the integral shell-j form and discards no possible match.

| n | r_n | profile classes | r_n L_n | S₂ triples | S₃ triples |
|---|---:|---:|---:|---:|---:|
| 2 | 2160 | 1061 | 4480 | 1281024 | 2458880 |
| 4 | 17520 | 8752 | 35224 | 9933312 | 19311680 |

Reviewer scalar canonicalization independently reproduces the shell classes,
multiplicity distributions and `Σ multiplicity²=r_n L_n`, matching the actual
`collisionNormalization` definition and inverse-closure interpretation.
The coefficient uses one factor `1/(r_n L_n)`, not another `1/r_n`.

The reviewer audits every integer-operation stage with Python integer bounds,
including preprocessing, lattice checks and shell generation. For example,
`|X_i|≤24` and the sparse multiplication table give `|L_X|≤144`; the loose
outer quadratic-product bound is 338151365148672, below 2⁶³. Tighter final
pullback bounds reproduce 31850496 (n=2) and 71663616 (n=4). Exact Python
integer totals and `Fraction` normalization introduce no floating-point
rounding. Full details are in `ARITHMETIC_AUDIT.json`.

## Identity component and open estimates

The complete 108-entry equality test finds exactly 280 S₂ and 548 S₃ outer
factors with `Q A_b=Q`. For each such b, invertibility gives
`Q R_j R_i A_b=Q ↔ Q R_j R_i=Q`; shell inverse closure makes the ordered-pair
count exactly `r_n L_n` for every positive n. Thus the paper split is

    a_n = -727/15120 + e_n,
    e₂ = -2777/1058400,   e₄ = -59257/66573360.

The identity triple and residual counts reproduce exactly. This split performs
no orthogonal centering and is consistent with V128's different, scoped
centering obstruction. It supplies no independent bound on the reader.

The proposed `M_n(C)≤K_C n²` for each fixed nonidentity profile is explicitly
open. If established with the shell lower bound and `L_n≥2`, the finite outer
sum would give `|e_n|≤K/n`; the original Mangoldt/taper correction would then
be absolutely summable, since `Σ log(n)/n^(3/2)` converges. The two tested
coefficients establish none of those universal premises. The off-profile
actual-height remainder and the independent signed reader bound remain
separate obligations. The proposed actual-object Lean coefficient/count
bridge and identity split are an appropriately bounded first formalization;
criterion and kernel-checked shell/count coverage are still required to
certify the finite inequality in Lean.

## Reproduction and evidence boundary

From the project root:

    python3 -B lattice-graph/research/novel-V132-joint-coefficient-2026-10-30/review/replay.py
    python3 -B lattice-graph/research/novel-V132-joint-coefficient-2026-10-30/review/check_arithmetic.py

Both fresh processes exited 0. Imported author modules retain their original
source paths, with only output `HERE` redirected to `review/replay`; bytecode
writes are disabled. Every semantic field and every per-group count in both
coefficient files matches. Six JSON outputs match after removing elapsed time
and output path context. Derived source hashes are individually verified
against the actual replay files before their semantic outputs are compared;
they are not silently ignored. `shell4.npy` and `identity_decomposition.json`
are byte-identical. All 13 frozen artifacts and 11 pinned dependencies match
before and after replay. `REVIEW_VALIDATION.json` and `ARTIFACT_SHA256.json`
pin the reviewed sources and review outputs.

This review ran no Lean compiler or axiom audit and adds no Lean theorem.
The complete-profile criterion, shell cardinality realization and actual
coefficient identification have not been promoted to `lean_verified`.
No prior release, author file, packet or coordinator file was modified.
No live job or successor remains; root owns integration and packet updates.
