# V304 independent acceptance review

Verdict: PASS_AT_STATED_SCOPE

Reviewer: `/root/v304_acceptance_review`, a fresh nonauthor of all fourteen mathematical modules. This verdict covers the frozen V304 candidate and its stated absolute representation-price lower bound. Root integration and canonical promotion remain separate.

The declaration `DesertTargetAudit.V304.actual_unequal_split_representation_cost_lower_bound` has exactly the required scope: there exist a real `c₁ > 0` and a natural threshold `X₀` such that every natural `x ≥ X₀` and every coefficient family `c : ℕ × ℕ → ℝ` satisfying `ColumnRep (2*x) c (ktildeZeroExt x 2)` obey

```text
c₁ * (x : ℝ)^(1/6 : ℝ) ≤ ∑ p ∈ splitPairs (2*x), rho p.1 p.2 * |c p|.
```

The constant and threshold are chosen before `x` and `c`; no representation optimality, existence premise, or analytic supplier remains. `ColumnRep` retains every positive natural column. The exact V303 definitions are preserved: all positive ordered split pairs with `a+b ≤ 2*x`, natural floor split rows, `rho = min(sqrt(a+b), min(a,b))`, the literal half-open block `[x,2*x)`, and the ordinary-log-projected actual kernel, zero outside that block. The companion `actual_unequal_split_repBounded_cost_lower_bound` applies to every budget for the complete natural-index prefix representation of the literal Möbius lift, using the accepted `universal_of_repBounded` supplier.

The semantic review covered every owned source and substantive accepted suppliers. The detailed unchanged assessment is in `SEMANTIC_STAGE1.json`; the final Jump delta is in `SOURCE_DELTA_REVIEW.json`. V304Dual proves complete multiple-sum uniqueness including the top column and discharges both summation-by-parts endpoints. Profile identifies the actual kernel, proves `eta = kappa 2 1 > 0` from certified exact log/square-root bounds, and supplies the uniform positive-entry threshold and Lipschitz bound. Accepted V298 `b_abs_le` and `Continuum.pointwise_error` retain only their proved size, width and block conditions; no grid, variance, Möbius-cancellation or RH estimate is imported as an unproved premise.

Geometry, Separation and Disjoint use exact natural centers `(x-1)/m`, upper floors, cube bounds and all support boundaries. Jump first retains every dilation and both endpoint contributions, including steps crossing both ends. Contribution isolates the lower endpoint at `d=m`; the only surviving upper endpoint has `d=2*m` and zero Möbius coefficient for even `m`. Aggregate discharges separation into global envelope/Lipschitz dual admissibility. Its proved conservative tent mass is `5*center/256`, not the paper's sharper `3*center/256`; Gain consistently uses that mass to bound the full smooth error by `J0*m/sqrt(x)`. Scale and GainAlgebra yield the conservative net gain `eta/(256*sqrt(m))`. Count proves the finite even-squarefree reciprocal-root mass bound `sqrt(M)/54` without an asymptotic density assumption. Final discharges all internal interfaces and chooses the explicit positive constant `eta/13824 * sqrt(smallScale/2)` and a uniform maximum threshold.

The initial author run made 36 kernel calls: 35 clean outputs and a kernel-successful Jump output rejected by the nonempty-log gate for an `unnecessarySeqFocus` warning. All original source and run bytes are preserved under `continuation/initial-attempt/`. The independently assessed correction changes only line153 from `convert hbound using 1 <;> ring` to `convert hbound using 1; ring`; all mathematical statements and hypotheses are unchanged. The separately admitted continuation retains the exact 35 clean records and compiles corrected Jump plus eight remaining modules. Its verified history is **45 author kernel calls and one changed-source retry**, not uninterrupted success. The read-only `verify_final_continuation` checks the preserved inventory, exact reuse/suffix and invocation accounting. The author freeze covers 232 files.

The independent reviewer reproduction freshly compiled **all 44 project modules**: 29 accepted upstream, fourteen owned V304 and `V304Audit`. It had zero retries, all exit codes zero and every mathematical log empty. All 44 actual source, object and log hashes were independently compared against the final author records and match byte for byte. The fresh raw audit equals the author's complete structured inventory. Literal intended definitions and both exact public target types are checked in the frozen Audit source. The run used native Lean4.28.0, commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, `-j1`, a 16GB wrapper and 1800-second budget, with default proof limits. Independent elapsed time was 258.855 seconds, including 240.921 compiler seconds. `LEAN_PATH` used fresh reviewer project objects followed only by the pinned accepted native library cache. That cache is trusted and was not rebuilt here; no download or cache alteration is claimed.

The compiled environment inventory contains **322 owned constants and exactly 322 transitive axiom records**, covering all fourteen defining modules, including private and generated constants (71 names have the explicit private prefix). The full axiom union is exactly `propext`, `Classical.choice`, `Quot.sound`; each public endpoint uses only that permitted set. There are 1,051 direct external constants from 159 identified modules, with pinned source/object identities. The audit parser enforces an exactly-once owned/axiom bijection, module coverage and allowed axiom sets. No `sorryAx`, custom unproved axiom, native shortcut or raised proof limit was found. The clean 44-source token scan is supplementary; acceptance rests on the fresh kernel build and complete compiled transitive audit.

This is an unconditional theorem at the specified **natural-x, width-two, complete-column absolute-price scope**. It does not give a lower bound for a signed reader or Mangoldt objective, does not assert the analogous bound for every real x or width four, and does not close H, uniform transfer, S, moving-height I, the missing V265 hypothesis or RH. No mathematical supplier remains unresolved within the two reviewed public declarations.

## Frozen evidence

| Evidence | SHA256 |
| --- | --- |
| [Author freeze](/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v304-optimized-split-lower-bound/AUTHOR_FREEZE.json) | `1bd9df82ca3711cf7b564280dbf3e85584a4512e93978581465d628e7c85f6c3` |
| [Author audit](/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v304-optimized-split-lower-bound/evidence/AUTHOR_AUDIT.json) | `386704963345fd1f2e61548c4c848632fe37f09ee84923a93f7fe5c1ba3d4b81` |
| [Final author plan](/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v304-optimized-split-lower-bound/AUTHOR_BUILD_PLAN.json) | `1b9b286ef1ff4fc351f4e374179923eff74f719cc9399d5828438e4ace343334` |
| [Independent plan](/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v304-optimized-split-lower-bound/review/REBUILD_PLAN.json) | `dbfe5fd53dfb9b6512087c5678f08551a5491fb597e971715bfc22958949992b` |
| [Independent runner](/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v304-optimized-split-lower-bound/review/rebuild.py) | `92751f3798529b14c8b45cb4e9c9f3c2e81f1ee02539f2962e0ad6ca1ddb0847` |
| [Independent build](/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v304-optimized-split-lower-bound/review/evidence/INDEPENDENT_BUILD.json) | `7326297b076bb549af84b4d41e83d97b809e95afcce33be96f9b56f42f5ddb5e` |
| [Independent build records](/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v304-optimized-split-lower-bound/review/run/BUILD_RECORDS.json) | `049288f6f00d7197b484923e00eb58f95f656d08ae124588c253e597006546f1` |
| [Fresh raw audit](/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v304-optimized-split-lower-bound/review/run/V304Audit.log) | `2c0fde6bd6f31ab3e21338c90bf756a6351c7e015a80a20e132b1e2c23eac82d` |

## Reviewed final mathematical source hashes

| Module | SHA256 |
| --- | --- |
| V304Definitions | `0a6e6d87c41a7e2298b33361c2d44ca7559baef5d3df29abb2a93b06580a155e` |
| V304Dual | `49cfb358effd28c96c5d97ceff6dc826094f123303d1c4e3d818c6866b7731a2` |
| V304Profile | `dfaf0c6773cd5ea1bf307199b28ea3a5877300a394bba66942f98b1e109a7706` |
| V304Geometry | `8153a1cb28036c2c7f8504ea85cc0540f6cff5ffabf618b0818bdf5e52a355c7` |
| V304Count | `907442e5af17a77d3ddcf380f2b8e0296549587f819ef70ebc50745a25389b28` |
| V304Scale | `d566608106fbc4b64fa52ddfddcbe01efff7854ff25db6e23f3185e227583784` |
| V304Jump | `663b72d95611e5ef14f87f86f45898296984ca7dd46880eb392bdaaa986e8766` |
| V304Aggregate | `677b0c6e41dbfb15e972a6b81cb0d0cfa2d3ecd668b909e5b8942ab2a578bef1` |
| V304GainAlgebra | `2a354076c0303de75c62d1e11b6dcd4bf5ff0eb58bc041163b9da602ea318936` |
| V304Separation | `653d674d94d4f7ed4449b47a504f677fb1df6417f543b08738a316c71b0e8994` |
| V304Contribution | `4a8f9ee1321ac22f4ca409b6eb666643c507a074880d6140c11c35f960ee12d1` |
| V304Gain | `3effa9834c0a90f72984ce6294b003c4178a304c9474bfb2757d20aaca35dc01` |
| V304Disjoint | `a4813eeb7741a6f9a89bda597dc2b075451ecad1a6adcc6df61b6de4f482cef1` |
| V304Final | `b5369c3d4043e4d7c907ffe6a5f31be8e72e608fd288e5d2ac5d9258a42be993` |

The final metadata receipt links this review to the unchanged reproduction and author freeze. No source repair, second reviewer compiler run, historical recovery rerun, or canonical promotion was performed by this reviewer.
