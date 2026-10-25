# Wider corpus reuse, 2026-09-06

This is a source inspection and work-selection record, not a new Lean proof.
RH remains unproved. Reuse candidates require declaration-level axiom checks.

| Corpus | Concrete candidate | What still needs justification |
| --- | --- | --- |
| `RiemannHypothesis/HeckeBridge.lean` | `mapsTo_eigenspace_of_commute`, `relClose_of_block_tooth_bound` | An actual carrier and its quantitative perturbation bound; commutation alone does not establish that bound. |
| `RHClose/HeckeLOperator.lean` | `HeckeTower`, `heckeL_photon_zeta` | An inhabitant of the full tower, followed by a zero-location argument. The displayed zeta identity on `Re s > 2` is not such an argument. |
| `RHClose/Curves/RiemannHypothesisHEC.lean` | `riemann_hypothesis_hec` | The theorem bounds finite-field hyperelliptic point-count error by `5 * degree * sqrt(q)` under explicit degree, nonsquare, and cardinality hypotheses. Transferring this to classical zeta requires a separate bridge. |
| `SpherePacking/ForMathlib/` and its contour/Fourier modules | Gaussian Fourier, contour, and analytic infrastructure | Match the precise integrability and transform conventions of the selected RH lemma before importing. |
| `/Users/tbids/Projects/FLT/FLT/AutomorphicForm/QuaternionAlgebra/HeckeOperators/Abstract.lean` | `AbstractHeckeOperator.HeckeOperator` and `comm` | `comm` assumes finite double-coset quotients and commuting systems of representatives. It does not assert unrestricted commutativity of every proposed Hecke tower. FLT is pinned to Lean 4.31.0; this project uses 4.28.0. |

There is also a partial FLT port at
`thesis_final/lean/Framework/Vendored/HeckeOperatorsFromFLT.lean` (relative to the
workspace). Its header distinguishes the abstract operator from unported concrete
operators and local double-coset theory. Read the actual declarations and check
compatibility before copying a dependency chain.

`ClassicalRH/Routes/HeckeOperator.lean` contains unfinished definitions and explicit
Eichler/Selberg, Jacquet/Langlands, and zeta-transfer axioms. Its final zero-free
statement cannot serve as an unconditional bridge merely because it compiles.

Lean MCP `lean_local_search` successfully found
`RHClose.HeckeLOperator.heckeL_photon_zeta` in the current project on this pass
(`isError: false`). Search establishes discoverability, not proof trust.
Subsequently, MCP `lean_verify` on that fully qualified theorem completed with
`isError: false`, axioms `[propext, Classical.choice, Quot.sound]`, and no source
warnings. This verifies this declaration, not a zero-location theorem.
The dedicated GPT-5.6-Luna checker owns diagnostics, selected builds, and axiom
audits. Record MCP failures separately from successful direct Lean fallbacks.

Before any next formalization: select the missing mathematical bridge, inspect
these existing declarations, give the checker the exact unchanged statement and
allowed files, and accept the result only after Lean validation and axiom review.
