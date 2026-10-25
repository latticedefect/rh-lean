# Agent work recovery — 2026-09-06

Saved after the user reported an out-of-memory crash. The three live agent sessions were lost; their source files and completed receipts survived. This checkpoint preserves their work and exact continuation points. RH is not proved.

Project: `/Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final`.

## Resource constraint for every continuation

The user explicitly requires at most **two Lean workers**, including workers created when regenerating or rebuilding dependencies. A limit on agent count or threads within one Lean process is not by itself a process/worker limit. Coordinate one compiler owner at a time. Do not overlap command-line compilation and Lean MCP elaboration. Do not run a full project/Gate build or regenerate dependency caches. Preserve existing build artifacts.

Before resuming heavy work, enforce and verify the worker limit. Inspection after the crash found the installed MCP defaults to four open-file workers and one scratch slot; pinned scratch documents do not consume the open-file budget. Its relevant environment controls are `LEAN_LSP_MAX_OPEN_FILES` and `LEAN_MCP_SCRATCH_SLOTS`. No global MCP setting has been changed during recovery. Do not assume `LEAN_NUM_THREADS=2` alone prevents fan-out. Use selected modules or direct single-file elaboration with cached dependencies and a memory cap; do not trigger automatic dependency regeneration.

## Current mathematical objective

Certify all 225 degree-two shells of explicit rank-four quaternion lattices. The matrices and bases are independently regenerated from Sage, rather than defined from the target Brandt counts. Prove finite enumeration completeness, identify coefficient vectors with actual quaternion vectors injectively, recover `r_ij(2) = 2*w_j*B167_ij`, and express the existing Brandt Dirichlet form using these counts.

The ambient algebra is `QuaternionAlgebra ℚ (-1) 0 (-167)`. Basis vectors are ROWS of `P`; coefficient vector `z` has ambient coordinates `Pᵀz`. Let `D = diag(1,1,167,167)`, `N = N_i*N_j > 0`, integer Hessian `H`, and integer scaled inverse `R = 167 H⁻¹`. The exact certificates are:

```
N H = 2 P D Pᵀ
H R = 167 I
R_kk > 0
4 R_kk < 167 (bound_k + 1)^2
normalized reduced norm(beta(z)) = q_H(z)/2
```

Thus norm two means `q_H(z)=4`. Complete enumeration checks 32,591 box points and finds 98 vectors, counting multiplicity across ordered pairs. These counts already pass an independent Python integer/Fraction check against the active `ClassicalRH.BrandtData` source. This is not yet the concrete Lean shell-count theorem.

## Sagan: graph_entropy_sol (GPT-5.6-Sol, high)

**Completed:** `RHClose/QuadraticShellBound.lean` (253 lines; 12 public declarations). Selected build, complete public axiom manifest, Lean MCP diagnostics and main-theorem verifies all passed. Source hash: `08da57d82b83d2dd102c07a28ccb3f01af68845406392f69849031f39b4dbdaa`.

The module proves integral sum-of-squares nonnegativity, the scaled-inverse coordinate inequality, finite boxes and shells, and complete shell membership equivalence. Its key argument applies nonnegativity to `w = R_kk*z - z_k*(R column k)` and cancels the positive `R_kk`.

Receipts: `RHClose/verification/September06QuadraticShellBound.*`. Root read the entire proof and receipts. A separate root MCP verification is still pending.

**Interrupted follow-up:** independent read-only audit of `HomShellData167` and `HomShellFinite167` against the frozen export: check row orientation, normalization, all-225 quantification, `q_H=4`, bounds completeness, actual `ClassicalRH.BrandtData` RHS, and absence of vacuous hypotheses. Expected output was `verification/September06HomShellIndependentAudit.md`; it was not present at recovery. This audit can continue without any Lean worker.

## Harvey: entropy_collision_sol (GPT-5.6-Sol, high)

**Completed external computation:** fresh Sage export and all-integer Lean-data generator, with exact Python validation. Files:

- `verification/September06HomShellExport.py`, `.json`, `.out`.
- `verification/September06HomShellLeanData.py`, `.json`, `.out`.
- Root independent check: `verification/September06HomShellRootCheck.py`, `.json`.

Frozen export hash: `392f517792b7036c60fdde6a5f2b6b1252589c96720de47139a954fd242eee38`.

**Drafts saved, no successful concrete Lean build receipts found:**

- `RHClose/HomShellData167.lean`, hash `a62c932b29213d0dbc8213b1fe8008d1e76f190ff6ce0a1b85e72dad37b010a6`.
- `RHClose/HomShellFinite167.lean`, hash `972a4855f64fbac375f3c26dca3c98c543006b72b36647a3c07456ebc316d073`.

Data contains integer `hessian`, `scaledInverse`, `homBasis`, `latticeNorm`, `coordinateBound`, `normWeight`, `normDiagonal`, and proposed `by decide` proofs of symmetry, inverse/factor identities, nonzero basis determinant, positivity and cutoffs. Finite contains `hessian_factorization_pointwise`, positivity, `homShell`, `mem_homShell_iff`, and `homShell_card_eq_brandt`. It imports the accepted generic core and active `ClassicalRH.BrandtData`.

**Resume:** check Data first, then Finite, with bounded ordinary Lean kernel computation. Fix actual compiler errors; split expensive finite computations per pair if needed. Do not use `native_decide`, `sorry`, `admit`, or new axioms. Complete selected-file checks, full public declaration axiom manifests, MCP verification, and source hashes. The previous owner had just received the compiler lane before the crash; do not infer a successful build from that handoff.

## Curie: kerr_vacuum_bridge_sol (GPT-5.6-Sol, high)

**Completed research audit:** `RHClose/HOM-SHELL-ARITHMETIC-AUDIT-2026-09-06.md`.

**Draft saved, uncompiled:** `RHClose/HomShellArithmetic167.lean`, hash `bd9c96453575375b70d42f196942786edb2369af15b9b5f772768b6baf52430a` (9,139 bytes at recovery).

Plan already implemented in the draft: define `reducedNorm(x) = (x * star x).re`; prove its coordinate sum of squares; define `ambientCoordinatesZ = Pᵀ *ᵥ z` and quaternion map `beta` through `QuaternionAlgebra.linearEquivTuple.symm`; use the saved factorization and generic sum-of-squares identity for normalized norm; derive complete norm-two membership from Finite; prove `beta` injective using `homBasis_det_ne_zero` and `Matrix.eq_zero_of_mulVec_eq_zero`; identify the cardinality of actual quaternion vectors; derive raw and normalized Brandt Dirichlet shell formulas.

**Resume after Data/Finite pass:** compile and repair this draft, then full public axiom manifest and MCP checks. No mathematical gap had been identified in this finite bridge, but none of the draft proofs has a successful build receipt. Useful import for determinant injectivity: `Mathlib.LinearAlgebra.Matrix.Nondegenerate`.

The coefficients are `pi_i*B_ij = 3*r_ij/(83*w_i*w_j)`, raw Dirichlet prefactor `3/166`, and `B/3` Dirichlet prefactor `1/166`.

## Driver continuation and proof boundaries

Restore Sol workers from these assignments as needed; do not recreate an unbounded compiler pool. Read existing files and receipts first. Keep successful generic work frozen unless an actual defect is found. Root must independently verify the final main theorems and check every public declaration uses only a subset of `propext`, `Classical.choice`, `Quot.sound`. Timeouts or missing axiom output are inconclusive. Wire accepted modules into Gate only after checking; do not run the full Gate.

The finite certificate does not classify maximal orders, prove all 15 ideal classes are exhaustive, or formally identify the saved spans as ideal products. Two-way integer span certificates for the 16 products of source basis vectors are a possible subsequent arithmetic step. The user explicitly requires following the mathematics without forcing the physical hypothesis.

The RH target remains the all-window, all-scale inequality `energy x g ≥ kappa x * ∫ g²`, equivalent to RH through `RiemannHypothesis.GroundState.groundState_iff_rh`, or a genuine uniform zero-gap barrier in the required backward de Bruijn direction. Finite entropy dissipation and these finite shell counts alone do not supply that bound or the needed transfer.

Existing route notes to preserve: `ENTROPY-ROUTE-2026-09-06.md`, `TUROK-ENTROPY-BRIDGE-2026-09-06.md`, `PARENT-CORPUS-ENTROPY-2026-09-06.md`, `RICCI-ENTROPY-2026-09-06.md`, `ENTROPY-COLLISION-TARGET-2026-09-06.md`, `KERR-VACUUM-BRIDGE-2026-09-06.md`, and `PROOF-PATH.md`. Previously accepted BrandtGraphEntropy, BrandtSquaredFlowObstruction and EvolvingBrandtEntropy modules and receipts remain on disk; do not redo them.

## Recovery snapshot

`verification/September06AgentRecovery/` contains copies of the current source files, computation scripts/data and completed receipts, plus a hash manifest. These are saved work products and continuation instructions, not restored live agent sessions.
