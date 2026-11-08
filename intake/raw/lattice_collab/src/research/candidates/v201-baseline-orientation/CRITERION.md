# V201 finite necessary profile test

Root narrowed the initial full finite-classifier task to a necessary integer
test for the baseline-sign upper bound. This source does **not** assert that
the integer test is sufficient for whole-profile preservation.

`FiniteProfile.lean` proves, for every positive actual shell and every original
`b : ShellIndex m`,

```lean
V201.preservingProfile_rawUnitTest m hm b :
  V159.preservingProfile m hm b → V201.rawUnitTest b.1
```

The conclusion is three exact integer equations:
`cm2 (rawMultiplier b.1) = 0`, `cm3 (...) = 0`, `cm6 (...) = 0`.
The test has a constructive `Decidable` instance. It has no real-input sampling,
unknown unit witness, sphere discretization, or empirical premise.

The actual all-sphere predicate passes through the accepted V162 all-real PB
bridge. V151 supplies physical norm preservation and rational casts. V150's
semilinear representation forces its full field-unit multiplier to equal the
image of the actual field identity. `outerMultiplier` records that image, and
`unitTest` records its complete field-unit equation. The proved
`unitTest_iff_rawUnitTest` removes the nonzero norm denominator, while
`rawUnitTest_physicalQ_iff` removes the exact physical scale `k/12` and transports
the result back to the stored integer vector. Positive actual shell norm
discharges the only nonzero premise.

`rawMultiplier_eq` proves the following exact division-free coordinates over
any commutative ring, where `N = normSq b`:

```text
[0,
 2*b0*b5 + 2*b1*b4,
 -2*b0*b6 + 2*b2*b4,
 -2*b0*b7 + 2*b3*b4,
 2*(b0^2+b4^2) - N,
 -2*b0*b1 + 2*b4*b5,
 2*b0*b2 + 2*b4*b6,
 2*b0*b3 + 2*b4*b7]
```

This identity allows the enumeration proof to use direct integer polynomial
evaluation. It may weaken the conjunction to its `cm3` and `cm6` consequences
when only an upper bound is required. Exact preserving counts, the baseline
sign, independent signed height control, and RH are not conclusions of this
module.

## Build evidence

The final source passed Lean 4.28.0 at default limits in offline Docker image
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`.
Direct imports are unchanged `ShellAdmission` and `SemilinearProfile`.
The local accepted upstream object directory is
`.build/source-rebuild-final-2026-10-31/objects/modern`; `.build/proofs` is not
present in this worktree. Root handles integrated fresh builds, complete axiom
audits, source pin verification, release, and independent review.

Final retained evidence under `.build/v201-criterion-work/`:

- `iter009.lean`: byte-exact successful source snapshot.
- `iter009.log`: empty successful compiler log.
- `iter009.json`: exact Docker invocation, exit status, and source SHA-256.
- `FiniteProfile.olean`: successful local object.
- `build.py`: repeatable iteration command (requires driver check first).
- `iter001` through `iter008`: retained diagnostics and source snapshots;
  `iter004` is an earlier successful necessary field-unit bridge.

Run from `/Volumes/data/Projects/motu`:

```sh
python3 plugins/desert-rh-claude/scripts/driver.py check --host codex
python3 .rh-worktrees/lattice-collab/.build/v201-criterion-work/build.py
```

No admitted facts, custom axioms, native proof shortcuts, or raised proof
limits occur in this source. Independent review remains pending.
