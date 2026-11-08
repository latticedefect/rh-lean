# Read-only audit of V115 and V116

Fixed inventory window: **2026-10-29, 14:49:12–17:49:12 PDT** (21:49:12–00:49:12 UTC). This audit adds no proof and changes no prior artifact.

**The next work should not repeat the shell model, actual-height return, arithmetic coefficient separation, or multivariate sublevel theorem: all are already proved. The first missing link in this assigned source graph is the quantitative passage from the actual degree-15 cross-gradient covector to controlled sphere-chart polynomials and sphere measure.** The weighted logarithmic gradient identity and cutoff/integration-by-parts estimate are also absent. The actual decaying pair-overlap bound remains an explicit hypothesis of the available summation theorem.

## Exhaustive coverage and evidence

`COVERAGE-V115-V116.json` accounts individually for all **168 assigned inventory files**, 84 in each directory. An independent recursive directory walk found exactly those same 168 files: no unlisted file in either assigned directory. The coverage consists of 29 Lean sources/audit-query files, 38 logs, 15 Markdown records, 3 JSON manifests, 4 Python helpers, 4 shell helpers, 2 Python caches, and 73 compiled Lean artifacts. Every entry records its current hash, inventory-size agreement, assessment method, provenance and limits. Lean entries include declarations and imports; logs include diagnostics and axiom-report classification. This is not a claim about duplicate results elsewhere in the repository or generic Mathlib infrastructure.

I inspected the source declarations and relevant proof bodies, the full local import/build graphs, every Python helper's source/AST, all logs and manifests, and the narrative claims/references. I searched all Lean sources for chart, stereographic, derivative/gradient, cutoff, integration-by-parts, oscillatory, uniform and signed endpoints. The negative findings below therefore do not rest on reports alone. Compiled binaries were traced and compared bytewise, not represented as independently readable proof sources.

- All **49 V115** and **42 V116** manifest-recorded hashes match the present files. The supplemental RH-audit manifest also matches its recorded files. The inventory sizes match all 168 current files.
- V115's final log is clean and supplies all **298 named audit queries**. V116's final log is clean and supplies all **139 current named queries**, together with the prerequisite evidence. The reported dependencies are restricted to `propext`, `Classical.choice`, and `Quot.sound`. Declaration-name parsing includes names ending in an apostrophe.
- V115's verified build is `build-verified.nvpuCC`. V116's independently rebuilt prerequisite directory `build-prior.VelHfQ` is byte-identical to it for every one of the 17 modules. V116's current verified directory is `build-verified.ifL5CO`, containing 12 modules including audit modules.
- The V116 manifest accurately records that the main graph was rebuilt in fresh directories, after which the completed induction module and regenerated audit were checked in the same fresh current directory. It should not be described as an untouched single initial invocation. The final `check-all.sh` reproduces the whole final graph.
- V115's development copies of `ActualGate.olean`, `ClockGeometry.olean`, and `PhysicalLifts.olean` differ bytewise from the verified copies. They are not used as the final source-to-build evidence. All 11 V116 development module artifacts match their current verified counterparts.
- Failed development logs are retained: six in V115's `attempts/`, and V116's `cross_gradient_check.log` and `fixed_height_defect_check.log`. Several development logs have warnings. Their `sorryAx` reports arose in failed elaboration and are not final proofs. Both final full-graph logs have no error, warning or `sorryAx`. Empty logs provide no standalone theorem evidence; later full builds supply the provenance.
- This read-only audit did **not** rerun the build or the existing verification scripts. Those scripts regenerate prior `Audit.lean`/`VALIDATION.json`; they were inspected instead. The recorded exit codes of zero are corroborated by the clean final logs and compiled artifacts, not newly produced here.

All four Python sources are audit generation or hash/build-preservation utilities. No mathematical experiment, numerical sphere-chart certificate, or Python oscillatory-bound computation is hidden among them. The two `.pyc` files are caches of the audit-generation helpers.

## Actual strongest statements already available

| Existing result | Actual statement and boundary |
|---|---|
| Complete physical shells | V115 `OctavianLattice.lean:71` identifies canonical membership exactly with the original lattice and norm `144*n`; nonemptiness, conjugation and antipodal closure are proved. `ShellGrowth.lean:47` strengthens the older degree-eight box count to **r_n≤25⁸n⁴** for n≥1. Do not redo the quartic count or use the older bound as the strongest result. |
| Actual sphere and nonzero norm | V115 `SphereMeasure.lean` constructs the normalized probability sphere measure and proves rotation invariance. `ClockNonvanishing.lean:73` proves actual field-norm positivity a.e. This is nullity, not a quantitative small-set or chart-Jacobian estimate. |
| Literal same-height return | V115 `NaturalReturn.lean:272` proves `fullNormRatioReturn n t = exp(-it log n) * shellAmplitude n hn t` for every n≥1 and real t, with physical lifts k/12. Integrability, amplitude nonnegativity and t=0 value r_n are proved. Strict amplitude positivity at every height and division by it are not proved by this module. |
| Original arithmetic observable | V115 `ActualGate.lean:50` retains the same t, Mangoldt weights, taper and all integer/prime-power terms. At line65 its exact error bound retains the actual `|A_n(t)-L_n|`; there is no decay premise silently discharged. |
| Exact profiles and arithmetic separation | V116 `ProfilePolynomials.lean:149` identifies the polynomial with the actual physical rotation profile. Degree8 and denominator `12^8*n^4` are proved. `CrossGradientRigidity.lean:161` proves that each noncolliding pair on each positive shell has a cross-gradient coefficient of magnitude at least `(12^16*n^8)⁻¹`. Noncollision⇒nonzero is proved, not assumed. |
| Radial cross-gradient identity | V116 `ProfilePolynomials.lean:255` proves `Σ X_i F_i=0` as a polynomial identity. This is radial annihilation of a covector in the original coordinates. It is **not yet** an analytic identity for the gradient of the log-ratio on the sphere with metric diag(1,2,3,6,1,2,3,6). |
| Full quantitative polynomial bound | V116 `PolynomialSublevelInduction.lean:226` proves, for arbitrary real P of total degree≤d>0, ε>0, δ>0, and a coefficient of magnitude≥δ, ordinary Lebesgue-box sublevel volume ≤K(d,m)(ε/δ)^(1/(2^m d)). Line236 specializes to **seven variables, degree30, exponent1/3840**. The constants are explicit, finite and positive. The multidimensional threshold is ε>0; the earlier one-dimensional theorem also covers ε=0. This is a completed theorem, not just a Fubini step or zero-set-nullity argument. |
| Actual pair decomposition | V116 `OscillatoryPairs.lean:77` expresses A_n−L_n exactly as the sum of actual off-collision integrals divided by r_n. At line135, `shellAmplitude_error_quartic_of_pair_bound` assumes `hpair : ∀ i j, ¬collision → ‖pairOverlap … i j‖≤E` and proves `|A_n−L_n|≤25⁸n⁴E`. It does not produce E or prove any height decay. |

The one-variable, fiber, cube and induction modules must be retained together. The completed induction supersedes earlier progress text saying that the seven-dimensional estimate was pending. Conversely, its comment referring to a “stereographic chart” names the intended application: the theorem still accepts an arbitrary seven-variable polynomial and its coefficient bound as inputs. It does not construct the actual chart polynomial.

## Imported results and easily confused endpoints

Three recent files are byte-identical copies of older sources, checked directly in this audit:

- V115 `OriginalOctavians24.lean` ← `lean-generations-2026-10-26/Generations/Octavians24.lean`.
- V115 `OriginalDeterministicTransfer.lean` ← V114 `DeterministicTransfer.lean`.
- V116 `OriginalMellinRH.lean` ← `lean-generations-2026-10-26/Generations/MellinRH.lean`.

Their copy timestamps are not evidence of newly discovered mathematics. Their freshly rebuilt theorem statements remain useful.

`OriginalDeterministicTransfer.lean:76` assumes an amplitude discrepancy bound. Its `eventual_upper_iff` at line120 assumes an eventual uniform closeness estimate and an error tending to zero. These are valid conditional reductions, not proofs of actual closeness or of either signed upper bound.

V116 `FixedHeightDefect.lean:88,119` proves uniform decay in polylogarithmic cutoffs for an explicitly defined kernel attached to a fixed ordinate, and finite fixed sums of those kernels. Those are real completed uniform estimates. Their objects are neither `pairOverlap` nor the arithmetic gate; they are not an actual-zeta explicit formula. Thus an indiscriminate search for “uniform” or “tends_zero” would incorrectly make the main missing estimate appear complete.

V116 `OriginalMellinRH.lean:329` is a genuine theorem concluding Mathlib's RH. Its hypothesis fixes one height and demands, for every ε>0, a two-sided `O(x^ε)` bound as x→∞ on the **compensated, untapered** symmetric sum with Λ−1. Line402 rules out the analogous uncompensated bound for t≠0 and 0<ε<1/2. Neither theorem consumes the current one-sided, tapered, growing-height/polylog-cutoff desert assertion. The different quantifiers and compensation cannot be silently changed. This audit found no theorem in the assigned graph proving that exact desert assertion or its implication to RH.

## Missing links, checked against the sources

| Requested link | Finding in the full assigned source graphs |
|---|---|
| Actual rational sphere-chart construction, numerator degree and coefficient separation | **Absent.** Arithmetic separation is in eight original coordinates; the completed small-value theorem concerns a seven-variable box. No source defines the required rational chart/numerator or proves a uniform coefficient lower bound after substitution. |
| Weighted analytic log-ratio gradient identity | **Absent.** The existing `pderiv`/Euler statements and affine-line derivative chain rule are algebraic. No actual-sphere Fréchet/gradient identity for the logarithmic phase is declared. |
| Chart measure/Jacobian bound | **Absent.** Rotation invariance, cone nullity and product-box measure do not supply this comparison. |
| Logarithmic cutoff/vector field/divergence or integration by parts | **Absent.** The only analytic derivative results found beyond the algebraic line argument belong to the copied zeta/Mellin proof; they do not involve the shell clock. |
| Decaying actual off-collision oscillatory estimate | **Absent.** The exact actual overlap is defined and integrable, but the bound is explicitly `hpair`. |
| Unconditional uniform actual-clock transfer in the desert | **Absent.** Exact finite reductions and generic polylog decay of a supplied envelope exist. The actual decaying envelope is missing. |
| Signed gate estimate | **Absent.** Positive amplitude, exact return identities and conditional upper-transfer statements do not prove cancellation. |

These are scoped findings about all files and imports in V115/V116; the parent audit must reconcile older-folder results before making a repository-wide duplication claim.

## Concrete next actual-object theorem

The first new formal milestone should be **quantitative sphere-chart separation for the already-defined `clockCrossGradient`**, not another generic polynomial bound.

A suitable statement constructs the fixed rational charts of the original weighted unit sphere and, for every actual noncolliding pair k,l∈S_n, identifies the cleared-denominator pullback of a selected component F_i with a seven-variable polynomial H. It must prove:

1. the exact evaluation identity `H(v) = (1+q(v))^15 F_i(σ(v))`, with the actual weighted rational chart σ;
2. total degree H≤30;
3. a coefficient lower bound at least `c*(12^16*n^8)⁻¹`, for one fixed c>0 independent of n,k,l;
4. enough controlled charts to cover the sphere up to a null set, with bounded domains and the required sphere-measure density comparison.

This is a proposed obligation, **not an existing theorem or a new proof in this audit**. Its available inputs are the exact physical-profile evaluation bridge, homogeneous degree15, radial covector identity, noncollision coefficient separation, the explicit weighted coordinate equivalence, actual sphere measure, and the completed seven-variable sublevel theorem. One may split chart algebra/coefficient control from the measure comparison to keep the first proof bounded.

After that, the actual weighted log-ratio gradient identity and cutoff/IBP theorem can yield a decaying pair bound; the existing pair-to-shell and gate-discrepancy theorems then become reusable immediately. Even completing that transfer would leave an independent signed upper estimate and the precisely quantified RH implication outstanding.
