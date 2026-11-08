# Independent V159 proof review

**PASS at the stated universal symbolic scope.** I did not author or edit the
mathematical candidate. For every `n,m ≥ 1`, every actual `b : ShellIndex m`
preserving `sphereFieldNorm` at every sphere input has
`outerCount n hn m hm b = shellCard n * collisionNormalization n`.
For every `n ≥ 1`, the independently defined complete signed-history coefficient
equals the specified `c_id + e_n n hn`. No correction is required.

The reviewed candidate is `formalization/ProfileBaseline.lean`, SHA256
`59ac65ca1fcaf0dc1c59c4d5b01576feeeaf25bbcf08d1348440b8b7ecbbfab6`, under author
freeze `fd658f8ab60b9acc8f1d1c58fa69ad7e707daea2c138d39b7a7cd5754333db94`.
Exact declarations and source lines are recorded in `DECLARATIONS_WITH_LINES.json`.

The intended-object checks are:

- `preservingProfile` is the full all-sphere identity `Q ∘ A_b = Q`. The actual
  `A_b` is V158's `R_b ∘ unitISphere ∘ R_b⁻¹`; no operator identity premise is
  introduced. `preservingProfile_inverse` evaluates the hypothesis at `A_b⁻¹ y`
  and uses the homeomorphism inverse, with no additional symmetry assumption.
- `outerProfileMatch_iff_collision` applies V158's literal lookup, retaining
  `A_b⁻¹ ∘ R_conj(i)` in that order. Inverse profile invariance leaves the
  equality of the profiles of `j` and `conj(i)`. V115's sphere/full-profile
  equivalence identifies precisely `clockCollision j.1 (shellConjEquiv n i).1`.
  Its degree-eight homogeneity and common physical scale are proved suppliers.
- `outerCount_of_preservingProfile` reindexes the complete first shell index
  by the actual involutive `shellConjEquiv`, then interchanges the two full
  finite sums. It neither discards pairs nor assumes pointwise symmetry to
  swap the collision arguments. V116's `collision_indicator_count` counts the
  entire ordered subtype product; the original `collisionNormalization` is
  that matching-pair cardinality divided by the original shell cardinality.
  Shell nonemptiness supplies the cancellation, giving exactly `r_n L_n`.
- `c_id` is the complete shell-three preserving-indicator average minus the
  complete shell-two average. `e_n` is independently defined from their
  complementary outer counts with the same signs, full multiplicities and
  single `(r_n L_n)⁻¹`. It is not defined as `a_n - c_id`. The final theorem
  combines the proved outer-sum split with V158's full
  `Bool × ShellIndex 2 × ShellIndex 3` coefficient identity. The only denominator
  nonzero fact is proved positivity of `r_n L_n`, not any property of `c_id`.

The fresh build used the frozen `check.sh`, an initially empty
`review/build-fresh.okutpiai`, Lean 4.28.0 and the pinned local image with
`--network none`, default limits, and read-only source/dependency mounts.
`OscillatoryPairs`, `ProfileBaseline`, `Inventory`, and `Audit` all built with
exit 0 and no warnings. All four objects and the full log are byte-identical
to the author build. Source-before/source-after snapshots and the nine author
freeze entries match. The independent toolchain observation also matches the
pinned Lean commit and mathlib revision.

The environment inventory exactly contains 27 V159 kernel constants: 10 public,
one private and 16 generated. All are named-audited, together with 23 explicit
substantive suppliers and the fresh supplier's three emitted audits: 53 distinct
declarations, 63 raw outputs, only `propext`, `Classical.choice`, and `Quot.sound`.
Exact import closure is 18 supplier modules. Seventeen source/object pairs match
preserved release manifests. The unchanged original V116 `OscillatoryPairs`
source also matches its preserved manifest; its old object was not manifest
hashed and is not relied upon. Both builds freshly compile that source, and the
fresh objects match. The source scan is supplementary to these kernel audits.

The V132 baseline argument is existing paper/external evidence. This review
promotes no numerical baseline value, sign, nonzero property, numerical
coefficient, universal decay/count estimate, actual-height remainder bound,
independent signed reader bound, uniform transfer, or exact moving-height RH
implication. The already proved actual-height connection is preserved.

I inspected the release gate, including its fresh-supplier exception, exact
import/inventory coverage, source preservation and review hash checks; its hash
is captured in `GATE_REVIEW.json` and `REVIEW_VALIDATION.json`. Root executes the
release gate after integration. Mutable canonical/task context is snapshotted
inside this review; live canonical paths and the unfinished root report are not
frozen inputs. The transient task-dependency metadata issue was corrected by
the coordinator, and my subsequent recovery run passed 45 manifests / 3,448
unchanged files. All review jobs are complete; no successor was launched.
