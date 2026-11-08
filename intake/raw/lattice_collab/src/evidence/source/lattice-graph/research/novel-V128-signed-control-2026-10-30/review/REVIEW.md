# Independent V128 review

2026-10-30. Reviewer: `/root/v128_independent_review`, not the proof or discovery author.
**PASS at the stated universal mechanics scope.** The frozen discovery reports
also pass source, arithmetic and scope review at their separate `exact_external`
and `paper_argument` levels. No signed upper bound, modified-source calibration,
uniform transfer or RH implication is established by this release.

The final reviewed `TraceBoundary.lean` SHA256 is
`aabc26f4f3c7e2487b8337fcc9431bae43bce80a0149583e4f92bb88b602a1e3`.
The final author freeze is
`672e01c4eceaff1a7a4615204610c660e0a6b69edc6b2030a93a00eb73f08f2d`.
The superseded initial candidate is not the reviewed release.

The theorem uses the complete actual `ShellIndex m` and `ShellIndex n`, with
`1 ≤ m,n`, physical coordinates `k/12`, the original octavian `star`, normalized
`shellRotation`, every real `t`, and every `ClockSphere` input `y`. The canonical
shell's `mem_shell` equivalence proves completeness without the discovery cache
or an external theta count. `physicalVec_clockRotation` and
`unweigh_shellRotation` preserve the physical normalization. Scalar trace is
coordinate zero of `star`, whose symmetric scalar row also agrees in the
reversed order; it is not a field embedding real part.

`traceOriginal` applies x then z. `traceInserted` applies x, the physical unit i,
then z. Negating x is an actual shell permutation, flips the trace and negates
both endpoint vectors. The full even field norm makes both original and inserted
clock values invariant, including the existing total-real-log convention at
zero field norm. The antipodal partition therefore has equal positive and
negative trace defect sums. The proved V124 `shellRotationSum_unitI` and
`unitISphere_clock` supply the full-shell defect sum zero. No missing analytic
estimate is hidden in these hypotheses.

`traceAdaptive` inserts exactly at negative trace and uses the original at zero;
`traceAdaptive_zero` explicitly verifies the tie. `traceAdaptiveTie θ` retains
both defined responses and uses `(1−θ)O+θI` on trace zero, for every complex θ.
The main identity `trace_tie_boundary` is exactly

```
sum Aθ − sum O = (θ − 1/2) sum_{trace=0}(I − O).
```

The zero-trace original term is retained for arbitrary shells. An inserted-only
right side would need the separate norm-two pairing supplier. The special
θ values 0, 1 and 1/2 give the stated signs and zero response by substitution;
they assert a linear readout, not a quantum or probabilistic interpretation.

`trace_probability_tie_boundary` and
`trace_probability_tie_commutator_boundary` preserve reciprocal shell
cardinalities and literal forward-minus-reverse order. The two
`trace_weighted_probability_tie_*` endpoints preserve arbitrary complex weights
on a finite external set of complete shell pairs, with a common arbitrary θ
and independently indexed real heights and sphere inputs. They do not authorize
arbitrary weights on individual paths within a shell. The corresponding
unparameterized endpoints and `tracePairAverage_original` retain the original
probability-shell composition. The source never imports a finite enumeration,
selects primes only, changes the taper, or substitutes another height; applying
these linear identities to original arithmetic weights does not prove that the
changed reader equals G or H.

The independent fresh build used `run_fresh_check.sh`, pinned offline Linux
arm64 Lean 4.28.0, default proof limits, read-only source/dependency mounts and
new outputs under `review/build-fresh.PfdQRe`. It exited zero with no warnings
or errors. `fresh-build.log` contains all 33 public declarations and 14 distinct
named upstream audits. Only `propext`, `Classical.choice` and `Quot.sound`
occur. The actual 13-module local import closure matches 29 hashes and prior
source/object validation records. Both newly built objects are byte-identical
to the final author's fresh objects. No admissions, custom unproved axioms,
native shortcuts or raised proof limits occur. `REVIEW_VALIDATION.json` records
all 47 named outputs and 58 reviewed hashes. The initial Docker socket sandbox
failure is separately preserved in `docker-sandbox-attempt.log`; the approved
fresh build is the successful evidence, not that failed attempt.

The history manifest's five hashes and reader manifest's three hashes match.
`DISCOVERY_CHECK.json` and `discovery-check.log` record a reproduced Fraction
check of the 576 saved paths and 72 projective matrix classes, and reproduced
finite rational phase certificates at q=53 and q=665. Outputs were redirected
to this review directory; no frozen source or result was overwritten. The
trace histogram identity supports every scalar-only selector on precisely that
saved necessary-compatible support, not a universal completeness or calibration
theorem. The saved full-sector Q² run was reused, not re-enumerated. Its source
arithmetic, raw numerator difference, modular residue, physical denominator
`864^16`, probability normalization and sector mass `23/120` are consistent.
Its exact nonzero polynomial response is not an actual-clock signed gain.

The centered-reader report has the correct conjugate-linear inner-product
coefficients: preserving paths cancel individually after centering. Its
weighted absolutely-continuous phase argument and unbounded recurrence give a
sound paper-level fixed-cut calibration failure while retaining n=4 and its
Mangoldt weight. The two exact phase certificates prove only their finite gate
lower bounds; they do not establish the analytic limit. The root integration
report's branch definitions and antipodal explanation were also checked; its
weighted θ scope is now supplied explicitly by the final source. Its later
clarification correctly retains the history-indexed pair `(O_h,J_h)` without
requiring a choice; θ is an optional scalar readout. Equal aggregate sums do
not identify joint per-history data. A nonlinear joint readout such as
`O_h * conjugate(J_h)` is explicitly outside the proved boundary law and needs
its own theorem and calibration. `integration-report-reviewed.md` pins the
reviewed report text and `INTEGRATION_REPORT_REVIEW.json` its hash. Subsequent
joint-state discovery under `joint/` is outside this review.

No unresolved review correction remains. Root owns integration and the task
packet; the coordinator owns canonical promotion. All three RH obligations
remain open. No review job remains running.
