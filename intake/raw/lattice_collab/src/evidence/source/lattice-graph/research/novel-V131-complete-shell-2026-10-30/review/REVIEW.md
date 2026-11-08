# Independent V131 review

2026-10-30. Reviewer `/root/v131_review`, independent of the proof author.
**PASS at the stated complete ordered-shell quadratic phase-ratio and unchanged
original-weight gate identity scope.** No mathematical correction is required.
Root owns integration and the coordinator owns canonical status promotion.
No new signed-source calibration, signed bound, uniform transfer, or exact
growing-height RH implication is established.

I read the project instructions, local `lean-proof-review` skill, role/release
contracts, canonical workflow/current state and proof map, saved task packet,
V130 `NEXT_PROOF.md`, complete V131 mathematical and audit sources, author
freeze/notes/validation/build scripts, and the substantive upstream sources
described below. Initial recovery passed **17 manifests / 753 unchanged files**.
Root confirmed that it rendered the planned task before dispatch and advanced
only its runtime status/next action after the final freeze. A repeat dispatch
correctly refused the now-running packet. Only this new `review/` directory was
written. No proof edits, mathematical experiments, new agents, historical
rebuilds, or successor work were performed. The separate source screen is
excluded from this review and its claims are not promoted as Lean results.

The exact source statements preserve the intended objects and quantifiers:

- `shellState` and `shellState_eq` use every natural `n`, both complete indices
  `i j : ShellIndex n`, and every `y : ClockSphere`. The nested expression is
  `liftedStar (P (physicalVec j)) (liftedStar (P (physicalVec i)) (P (unweigh y)))`.
  Applying the already proved `quadraticState_star` twice identifies precisely
  `P (star (physicalVec j) (star (physicalVec i) (unweigh y)))`, the imported
  `physicalEndpoint`. Factor order and parentheses are unchanged.
- `shellState_phase_ratio` is pointwise at **every real t**, for all these
  indices and sphere inputs. It uses `statePhase_eq` on the numerator and
  denominator separately. `statePhase t (P x)` equals the actual
  `coordinatePhase t x = exp (I * (-(t/8) * log (fieldNormPoly x)))`, including
  the existing total real logarithm convention at zero. No logarithm-of-ratio
  identity without nonzero hypotheses is introduced.
- `quadraticShellReturn` keeps each ordered pair inside its own phase reader,
  integrates with the original probability `sphereMeasure`, and sums both
  complete `ShellIndex n` indices. The multiplier is exactly
  `((shell n).card : Complex)⁻¹`, **one inverse shell cardinality**. There is no
  squared denominator, mean quadratic state, quotient of the index family,
  deduplication, or sign selection. `quadraticShellReturn_eq_fullShellReturn`
  is the resulting exact identity for **all natural n**, including zero, and
  all real t.
- `quadraticShellReturn_eq_fullNormRatioReturn` explicitly assumes `1 ≤ n`.
  It invokes the existing `fullNormRatioReturn_eq_fullShellReturn`. That
  supplier uses `integral_congr_ae`, `physicalEndpoint_ae_ne_zero`, and
  `sphereFieldNorm_ae_ne_zero`; `coordinatePhase_div_eq_normRatio` retains both
  numerator and denominator nonzero hypotheses. Thus the norm-ratio bridge is
  almost everywhere on a positive shell, not an everywhere assertion at zero.
- `quadraticShellReturn_eq_amplitude` also retains `1 ≤ n` and every real t.
  Its right side is the unchanged
  `exp (I * (-t * log n)) * (shellAmplitude n hn t : Complex)`. No amplitude
  estimate or positivity-transfer assumption is introduced.
- `quadraticReturnGate` and `quadraticReturnGate_eq_actualReturnGate` have
  **every real X,t** as their quantifiers. Their finite domain is literally
  `Finset.Icc 2 ⌊X⌋₊`, and each term uses the original `DesertTransfer.gateWeight`
  and `collisionNormalization`. Cutoff membership proves `1 ≤ n` before the
  positive-shell bridge is used. Empty cutoffs are covered. No prime-only
  restriction, changed cutoff, rational-height restriction, or new weight is
  present.
- `quadraticReturnGate_eq_amplitude` invokes the existing
  `actualReturnGate_eq` and retains
  `gateWeight X n * (actualShellAmplitude n t / collisionNormalization n) *
  cos (t * log n)` for every included integer. The original actual amplitude
  remains explicit. This identifies the quadratic expression with the existing
  weighted actual return H; it does not establish H=G or bound their difference.

The substantive suppliers were checked against V130 `QuadraticBranch.lean` and
its independently reviewed scope, and V115 `NaturalReturn.lean`, `ActualGate.lean`,
`OctavianLattice.lean`, `PhysicalLifts.lean`, `SphereMeasure.lean`,
`ClockAlgebra.lean`, `CollisionNormalization.lean`, and
`OriginalDeterministicTransfer.lean`. `ShellIndex n` is the subtype of the
canonical full finite shell. The proved `mem_shell` characterization is actual
octavian-lattice membership together with `Generations.normZ k = 144*n`;
`physicalVec k = (1/12) • castZ k` then has `normSq = n`. The finite coordinate
box does not discard members: `normZ_mem_coordinateBox` proves coverage.
The sphere measure is the normalized spherical measure of the actual weighted
Euclidean geometry, with its existing probability instance.

The retained collision denominator is the number of matching ordered shell
pairs divided by shell cardinality. The retained arithmetic weight is
`vonMangoldt n * n^(-1/2) * (1 - log n / log X)`. The sum includes every integer
in the exact natural-floor cutoff, hence all prime powers as well as primes.
The existing amplitude identity derives from the actual normalized shell
operator and its squared norm; the new theorem assumes no shell enumeration,
amplitude oracle, calibration oracle, or signed estimate.

The scaled field-norm reader `J=9*fieldNormPoly` is **not identified with the
gate index n**. The source has no new positive/negative history population,
per-integer pushforward coefficient, or joint-history calibration theorem.
It does not assert sufficient/full/minimal history memory or unrestricted
interior-edit compatibility. The complete-shell identification is a useful
mechanical interface; the three RH obligations remain separate and open.

After the explicit final author-freeze notice I checked
`AUTHOR_FREEZE.json` SHA256
`812e54071c96202d575031b5d1f33b00cee285bd8664dcd45f068cd2b78029ec`
and all **12 frozen members**. `check-frozen.sh` rechecked that freeze and the
full dependency manifest before and after the independent build, recording
matching `source-at-build-start.json` and `source-at-build-end.json`.
The initial sandbox preflight could not access the Docker socket and ran no
Lean build; its log and exit code are retained separately. The authorized
offline Docker build succeeded with exit **0**, no warnings/errors, and default
proof limits in the initially empty `build-fresh.2IPzWN/`. All proof/dependency
mounts were read-only; only the separate review output was writable and first
on `LEAN_PATH`.

The pinned image is
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`.
The log records Lean **4.28.0**, commit
`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, ARM64 Linux, and mathlib revision
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Both fresh objects are byte-identical
to the author build: `CompleteShell.olean` SHA256
`1830478de9cfdaa460694c04576c443c49fa9b176d542db02f816e968aa2cf68`,
and `Audit.olean` SHA256
`5838cacec8e78a3e8ccf09bd11cc9866e8cc01830874fe1e5c698d0da5aff625`.

All **40 dependency hashes** and **18 preserved local source/object pairs**
match the prior V115, V123, V129, and V130 release manifests. The independent
validator also traverses the complete local source import graph, confirms
the entry imports and every edge, rejects missing/unreachable modules, and
confirms Mathlib is the sole image-supplied import. Intact prior build/review
evidence is reused rather than rebuilding unchanged historical mathematics.

I matched all **10 authored public declarations** and **28 substantive upstream
suppliers** to the exact source inventory, complete `Audit.lean`, and fresh
output: **38 distinct named transitive axiom audits**, with no generated
declarations in this bundle. Every named audit uses only
`{propext, Classical.choice, Quot.sound}`. Direct inspection and supplementary
scans of the candidate and all local dependency sources found no admissions,
custom axioms, native shortcuts, unsafe declarations, or raised proof limits.

`validate_review.py` reproduces the evidence checks. `REVIEW_VALIDATION.json`
records every named axiom set, all reviewed source/object hashes, the toolchain,
and explicit scope flags. `REVIEW_SHA256SUMS` freezes this review's artifacts.
The reviewer has **no live jobs**. The next action belongs to root: integrate
the scoped PASS and finalize the release with the source screen kept separate.
