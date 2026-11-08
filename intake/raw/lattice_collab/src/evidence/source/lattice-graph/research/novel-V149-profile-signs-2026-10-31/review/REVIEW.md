# Independent V149 proof review

**PASS at the stated Lean scope.** Reviewer: `/root/v149_review`, 2026-10-31.
The reviewer authored none of the candidate mathematics and changed only this
review directory and its assigned runtime packet. No correction was required.

The exact endpoint is `DesertOctavian.V149.rational_matrix_profile_iff`
(`formalization/ProfileSigns.lean:54`): for every matrix `M : Matrix (Fin 8)
(Fin 8) ℚ` satisfying `∀ x : VecQ, normSq (M.mulVec x) = normSq x`, its
coefficientwise real extension preserves `fieldNormPoly` on every real vector
if and only if `∃ e d : Bool, ∀ y : VecR`, the original `cm2`, `cm3`, `cm6`
transform by `if e then 1 else -1`, `if d then 1 else -1`, and their product.
The signs precede the universal real-input quantifier. There is no missing
inverse, factor-match, scale, radical-independence or real-isometry premise.
Generic rational-preserving real-linear/equivalence endpoints retain their
explicit rationality and physical-isometry hypotheses.

## Mathematical assessment

I read all six mathematical modules, the exact V115 supplier definitions and
statements, the V114 §§1–2/V132/V133 §1 paper context, and the frozen REPORT,
NEXT_TARGET and release verifier. The explicit physical form remains
`diag(1,2,3,6,1,2,3,6)` in the original PB basis. `fieldNormPoly` is the actual
ClockAlgebra degree-eight coordinate polynomial, not a substituted abstract
number-field norm. The multiplication tables and physical form match both
V115's original integer snapshot and the preserved legacy original.

1. **Real geometry.** `fieldNorm_zero_iff_place` derives exactly the union of
   the four actual modulus kernels from the proved V115 factorization. The
   finite-subspace-cover lemma uses closed finite-dimensional subspaces and
   Baire's theorem; it does not assume the desired kernel match. The two
   explicit first-block witnesses in `placeKernel_antichain` distinguish each
   sign coordinate. Applying the cover lemma to both `T` and `T.symm` makes
   the inclusion an equality in `profile_placeKernel_match`.
2. **Physical normalization.** The four actual nonnegative moduli sum to
   `4 * normSq`. The explicit lift has evaluations `(r,i)` and physical norm
   `(r²+i²)/4`; subtracting it attains the kernel-distance minimum. Applying
   these two bounds to `T` and its inverse proves exact modulus equality in
   `placeModulus_eq_of_kernel_match`. This controls scale, not only zero sets.
3. **Rational descent.** `radical_relation_zero` proves rational independence
   of `1,√2,√3,√2√3`. Squaring reduces to irrationality of √2, then rational
   nonsquare 3 and 6 contradictions, including zero-coefficient cases.
   `rational_modulus_coefficients` applies the exact V115 expansion and extracts
   all four rational coefficients, including the constant physical norm.
   `modulus_match_linked_signs` uses rational-image preservation, rational
   density and continuity to obtain the same fixed signs on every real input.
4. **Assembly and converse.** The root obtains the (++ ) match from the proved
   real geometry, then feeds that theorem to the descent. It does not leave
   the match as an endpoint assumption. The converse is direct substitution
   in the actual polynomial. The rational matrix API commutes with casts;
   preservation of q on rationals extends to all reals by continuity. Positive
   definiteness yields injectivity and finite dimension yields surjectivity.

The recovered paper criterion is being formalized, not presented as a new
mathematical discovery. Its Lean proof uses actual kernel geometry rather
than leaving polynomial unique-factorization or field identification implicit.
The broader normalized-similitude and shell-enumeration claims in historical
papers are not automatically promoted by this rational-isometry endpoint.

## Reproducible build and complete audit

Candidate SHA256:
`f6016246f9b399feb63fe9195871c9a5c41f12f34671775b8fb8bb6f069283ce`.
Final author freeze SHA256:
`d94b2cf636185b39b4ba101964e48ffbaf644799968810577436533dbf3c316f`.
Final author validation SHA256:
`7d44c0688174b66566fa04b43dded1393aaf3024534c9a704e9c6493e20e6eec`.
All candidate inputs remained unchanged during the independent build and
match the successful author freeze.

The independent build uses `run_fresh.py`, `V149_BUILD_DIR`, and the exact
frozen `release-check.sh`. Output is `build-fresh.yawcotet`; its clean exit-zero
log is `build.log`, with command/times in `build-result.json`. All **eight**
fresh objects are byte-identical to the successful author objects. The pinned
Linux ARM64 Docker image is
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`,
with network disabled and default proof limits. Read-only image inspection
confirms Lean **4.28.0**, commit
`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, and mathlib revision
`8f9d9cff6bd728b17a24e163c9402775d9e6a365` (`toolchain.log`). An initial
sandbox Docker-access denial is preserved in `attempt-sandbox`; it did not
run Lean and is not proof evidence. The authorized fresh retry succeeded.

The source-derived inventory and actual kernel-module inventory agree:
**55 public, 0 private, 23 generated, and 14 named upstream suppliers**, giving
**92 distinct named transitive audits and 147 raw audit outputs**. The generated
inventory includes `DesertOctavian.castQ.eq_1` and
`DesertOctavian.embeddingModulus.eq_1`, whose names are outside the new namespace
but whose kernel origins are the new modules. No namespace-only filter hides
them. Every listed kernel constant uses only `propext`, `Classical.choice`, and
`Quot.sound`; `Place` uses no axioms. Supplementary source scans find no
admissions, custom axioms, unsafe/native shortcuts, raised limits or linter
suppression. `Inventory` and `Audit` are inspected instrumentation, excluded
from mathematical endpoint counts.

The entire non-library import closure is exactly the six new mathematical
modules plus `ClockAlgebra → OctavianTypes → OriginalOctavians24`. All three
preserved source/object pairs match V148's validated hashes, and actual object
lookup resolves to those pairs. No unrelated historical supplier is used.
The extra `analysis/rigidity/AuditRigidity.lean` contains only its import,
27 already-covered axiom prints and one endpoint print; it is instrumentation.

`SOURCE_PRESERVATION.json` reconciles **7,368** unchanged prior research Lean
paths and **53** unchanged Prime paths. The exact **nine** additions are six
mathematical modules, two combined audit modules and the extra author audit.
There are no unaccounted Lean paths. `check_evidence.py` independently
reconstructs these checks; `verify_review.py` is read-only and compares the
whole saved `REVIEW_VALIDATION.json`, including all frozen input/artifact hashes.

## Boundary and handoff

The frozen REPORT and NEXT_TARGET correctly separate this criterion from
semilinear full-field-unit classification, arbitrary-outer coverage, original
physical-lattice/prescribed-shell intersections, source multiplicities and
original weighted normalization. Uniform actual H−G transfer, the independent
signed every-height inequality and the exact growing-height RH implication
remain three open obligations. No empirical calculation supplies this proof,
and no new claim about the actual-height connection or RH is made.

Independent review is complete. No review job remains and no successor was
launched. Root owns release recording and integration; the sole nonauthor
coordinator owns its canonical continuity checkpoint. Task packets and changing
canonical navigation are deliberately excluded from immutable reviewed inputs.
