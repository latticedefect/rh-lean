# Independent V158 review

**PASS at the complete actual signed coefficient/count-bridge and literal inverse-lookup scope.** Reviewer `/root/v158_review` did not author or edit the mathematical sources. Sole coordinator `/root/v158_coordinator` remained assigned. This review covers the frozen `AUTHOR_FREEZE.json` with SHA-256 `4f4ce8bb05c86891334c937c1079e5a6834cfcb99a22e668dbe7f99c53c2fad4`.

For every natural `n ≥ 1`, `signedHistoryCoefficient_eq` proves that the independently defined complete signed-history coefficient is

    (r_n L_n)⁻¹ ((1/r_3) Σ_z∈S_3 C_n(z) − (1/r_2) Σ_x∈S_2 C_n(x)).

For every `n,m ≥ 1`, every outer `b∈S_m` and every ordered `i,j∈S_n`, `outerProfileMatch_lookup` proves equality of whole sphere profiles in the exact form

    Q R_j R_i A_b = Q  ↔  Q R_j = Q A_b⁻¹ R_bar(i).

On the right, `R_bar(i)` acts first and `A_b⁻¹` acts second. The proof retains the actual inverse; it does not assume `Q A_b⁻¹ = Q A_b`.

## Intended-object and premise review

The independently inspected source matches V131 `screen/SCREEN.md` equations (4) and (6), and V132 `discovery/DISCOVERY.md`'s count and lookup reduction. Both historical source hashes match their preserved releases. This is formalization of that known paper algebra.

| Source | Checked meaning |
| --- | --- |
| `HistoryMaps.lean:10–50` | `JointHistory` is the entire `Bool × ShellIndex 2 × ShellIndex 3`; true has sign +1 and false has sign −1. `W₊=R_z R_x`, `V₊=R_z H R_x`, `W₋=R_x R_z`, `V₋=R_x H R_z`, and `T_ij=R_j R_i`. The homeomorphism composition convention and explicit apply lemmas agree. |
| `HistoryMaps.lean:90–100` | `fullProfileMatch` directly compares inserted-return and original endpoints for every `ClockSphere` input. It does not use `outerProfileMatch` in its definition. Both predicates quantify the whole sphere, including zero-profile points. |
| `HistoryMaps.lean:102–142` | The factor identities use actual inverse cancellation. Surjectivity of the original homeomorphism proves each iff without a missing invertibility premise. Only this scalar predicate loses the inner index; the indexed history remains. |
| `HistoryMaps.lean:146–159` | The lookup precomposes with `A_b⁻¹ ∘ R_i⁻¹`; the converse substitutes `R_i(A_b y)`. `shellMap_inverse` identifies `R_i⁻¹` with the actual conjugate-shell map. Neither octavian reassociation nor polynomial equality outside the sphere is assumed. |
| `SignedCoefficient.lean:21–47` | Both counts sum all ordered `i,j`. The coefficient is defined from the full signed history sum, with denominator `r₂ r₃ r_n L_n`; it is not defined as the desired reduced expression. |
| `SignedCoefficient.lean:50–95` | The Bool/product expansion retains both populations. Inner sums contribute exactly `r₂` and `r₃`, respectively. Cancellation gives the shell-3 average minus shell-2 average and exactly one inverse `r_n`. No antipodal quotient or representative count is introduced. |

The substantive suppliers are the original complete finite shell (`mem_shell` and `ShellIndex`), physical scaling `physicalVec(k)=k/12`, normalized actual rotations and their proved physical evaluation, the actual degree-eight `sphereFieldNorm`, V124's physical `unitI` and `unitISphere`, conjugate-shell membership/inverse rotation, and the original `collisionNormalization`. Their exact source/object import closure is preserved. `shellCard_pos` uses the proved nonempty full shells; `collisionNormalization_pos hn` supplies the only denominator condition requiring `n≥1`. The endpoints have no conditional profile, desired count, estimate, classification, shell-enumeration table, or rationality hypothesis hiding an unresolved supplier.

## Independent machine evidence

`run_build.py` freshly built `HistoryMaps`, `SignedCoefficient`, `Inventory`, and `Audit` through the frozen `formalization/check.sh`, using only the owned `V158_BUILD_DIR=review/build-fresh.irqzxae6`. It exited 0 with no warning/error diagnostics. Source bytes captured before and after are identical, and all ten author-freeze entries still match. All four fresh `.olean` files and the entire fresh log are byte-identical to the author's validated output.

An independent toolchain query confirms Lean 4.28.0, commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, aarch64, and mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, in image `sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`. Networking was disabled; default limits were retained.

The exact environment inventory contains 67 mathematical-module constants: 36 public, one authored private theorem, and 30 generated constants. Their audits plus 16 substantive suppliers give 83 distinct named transitive audits, 119 raw outputs. Only `propext`, `Classical.choice`, and `Quot.sound` occur. Inventory/Audit are inspection instrumentation, not mathematical premises. The source scan of the four modules and 13 imported sources finds no admissions, custom axioms, native shortcuts, unsafe replacements, or raised options; that scan supplements the actual kernel build and named audits.

`check_evidence.py` reconstructs the exact 13-module non-Mathlib import closure and verifies every source/object pair against frozen V115/V124 manifests. It also checks the 39 saved baseline references without repeating a corpus semantic audit or rebuilding unchanged modules. Initial recovery passed 44 manifests / 3,349 files. Mutable navigation and task context were copied into `review/context`; live canonical paths are not frozen review inputs.

The root `verify.py` was inspected and captured as a review input. Its release gate consumes these fresh-build, object, inventory, axiom, provenance and semantic-verdict fields, then checks the wider preserved source baseline. This review does not run its mutating `--record` action or itself promote canonical proof status.

## Scope boundary and handoff

The verified result supplies the complete count bridge and literal inverse lookup only. It does not prove a baseline split, numerical a₂/a₄ values, a two-map key criterion, a universal count estimate, a measure/height remainder bound, an independent signed inequality, uniform H−G transfer, or the exact moving-height implication to RH. It does not identify the coefficient with the entire zero-frequency atom. Existing actual-height results remain unchanged.

No review correction, unresolved premise within this stated scope, live build, or successor task remains. Root may integrate this scoped PASS after the release gate; coordinator owns the final canonical checkpoint. Exact reproducibility records, named audits, object comparisons and frozen input/artifact hashes are in `REVIEW_VALIDATION.json` and its linked review files.
