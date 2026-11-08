# V177 candidate: actual outer correlation

Status: **lean_candidate; independent review pending**. This is the first
correlation-only proof unit under the user-requested per-unit commit gate.
The complete/complementary outer averages are a separate subsequent unit.

For every positive return shell `n`, positive outer shell `m`, actual outer
index `b`, ordered return indices `i,j`, and real height `t`, the independently
defined `outerCorrelation` is the literal integral

```text
∫ conj(sphereClock t y) * sphereClock t (returnMap n hn i j (outerMap m hm b y))
  ∂sphereMeasure.
```

`correlation_pos` proves the literal V176 correlation at `(true,x,z)` equals
the outer correlation for `m=3,b=z`. `correlation_neg` proves the literal V176
correlation at `(false,x,z)` equals the outer correlation for `m=2,b=x`.
Both use the actual `originalMap` measure preservation and the existing V158
inserted-map factorizations. There is no new assumption beyond positive shell
indices. The original endpoint order is retained: `R_j ∘ R_i ∘ A_b`, where
`A_b=R_b ∘ H ∘ R_b⁻¹`.

The original actual sphere measure and total `sphereClock` remain; all zero
strata and all real heights are included. The actual V158 `shellMap` is used,
so no representative shell, octavian reassociation, sampled profile predicate,
or transformed-input norm-ratio assertion is substituted. The measurable,
norm-one and integrable outer integrand is proved directly. The removed inner
index remains universally quantified in each source identity; no finite sum
or cardinality cancellation is claimed by this unit.

## Verification

The portable checker verifies all 251 available modern source/object/log
identities against the successful source rebuild before importing project
objects. It checks the complete directory inventory, pinned Lean 4.28.0 commit,
all locked dependency Git revisions and clean tracked dependency sources.
It then freshly builds `OuterCorrelation.lean` and `Audit.lean` at default
limits, using only those verified upstream objects and pinned dependencies.
The offline backend uses image
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`,
with dependencies under `/opt/lean-audit/snapshot/source/.lake/packages`.

`Audit.lean` inventories constants by defining module and computes each
constant's transitive axioms. The first candidate build passed with **16
constants: 9 public and 7 generated, no source-private declarations**, all
using subsets of `propext`, `Classical.choice`, `Quot.sound`. This includes
the generated `DesertOctavian.V176.correlation.eq_1` assigned by Lean to the new
module. No axiom coverage is inferred solely from the namespace or a source
declaration regex. The mathematical source build log is empty: no warnings.

The final fresh author build and exact commands, source/checker hashes,
dependency revisions, upstream identities, complete per-constant records,
exit codes and log hashes are retained in `evidence/BUILD_RESULT.json` and
the adjacent logs. Objects remain under the ignored output directory and are
not committed. `FREEZE.json` fixes the review input bytes.

From the repository root, native verification after the pinned Lake dependencies
and the documented source-only upstream build in `.build/proofs` are available:

```sh
python3 research/candidates/v177-outer-correlation/check.py --output .build/v177-author-native
```

The default upstream `.build/proofs` matches the repository README. A machine
without prior upstream outputs first runs `lake exe cache get` and the
repository's portable `python3 tools/build_proofs.py` command. A different
checked upstream directory can be selected with `--upstream`.

The corrected fresh author build in this checkout uses its existing verified
upstream explicitly, with the offline pinned image:

```sh
python3 research/candidates/v177-outer-correlation/check.py --output .build/v177-author-corrected --upstream .build/source-rebuild-final-2026-10-31 --docker
```

Use a fresh `.build/v177-*` output path for each run; independent review may use
`.build/v177-review`. Existing nonempty directories and paths outside this
repository's `.build` directory are rejected. These checker usability fixes
leave both Lean files byte-identical to the first review submission.

## Scope left open

Independently defined full and complementary outer sums and exact signed
shell-three-minus-shell-two average identities are not in this unit. Their
future proof must retain every inner multiplicity and the original
`r₂*r₃*r_n*collisionNormalization n`, plus the exact negated all-sphere outer
profile predicate. No original-weight gate is modified.

The composite total-log/polynomial/cross-gradient interface, quantitative
off-profile estimate, atom classification, baseline sign, independent signed
reader control, uniform transfer and exact RH implication remain open.
No next mathematical unit should begin until this candidate passes independent
review, state/map reconciliation and its focused successful local commit.
