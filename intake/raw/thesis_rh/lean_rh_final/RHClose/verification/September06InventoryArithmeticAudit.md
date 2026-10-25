# Inventory audit: arithmetic, certificates, and comparison tools

Date: 2026-09-06. Source inspection of candidates from `LIBRARY_MAP.md`,
`RHClose/CORPUS-REUSE-2026-09-06.md`, and their nearby modules. No Lean source
was changed. Selected declaration-level MCP checks are recorded separately.

| Asset | Exact current capability | Scope and use |
| --- | --- | --- |
| `ClassicalRH/Confluence/RamanujanCertificate.lean:44`, `deligne_of_certificate` | A rational LDLᵀ certificate for `bound*diag(w) - B*diag(w)` implies positivity of the corresponding real matrix. The input certificate contains the exact factorization and nonnegative pivots. | General in the finite dimension and `BrandtSystem`; reusable checker for a supplied certificate. It does not construct one at an arbitrary bound. The concrete `B167Certificate` uses bound **3**, not the sharp cuspidal bound `2*sqrt(2)`. |
| `RiemannHypothesis/GramWitness.lean:28`, `quadform_nonneg_of_factor_witness` | A matrix with an explicit factorization `M=LᵀL` has nonnegative quadratic form for every vector. | General finite SOS assembly. The factorization is an input, and finite positivity alone says nothing about an unrepresented infinite-dimensional complement. |
| `RiemannHypothesis/CombBridge.lean:27`, `vonMangoldt_mul_sigma_one` | The all-index arithmetic-function identity `Lambda * sigma_1 = log * id`, where multiplication is Dirichlet convolution. | A genuine general arithmetic identity, useful for reindexing and recovering prime weights. No inequality or positivity-preserving inversion is asserted. It does not identify a graph energy with the Pólya energy. |
| `ClassicalRH/Confluence/ClassNumberComb.lean:32`, `hurwitzH`; `kh_one` through `kh_five` | Explicit finite rational table through discriminant 20 and five Kronecker–Hurwitz numerical identities using Mathlib's divisor sums; `H_zero_eq_zeta_neg_one` identifies the literal endpoint with zeta(-1). | Valid finite instances. `hurwitzH` returns zero outside the listed values; it is not a general Hurwitz-class-number definition. A global trace formula cannot be inferred from these five cases. |
| `RiemannHypothesis/HeckeBridge.lean:204`, `relClose_forms_of_tooth_bound`; `:305`, `relClose_of_block_tooth_bound` | Quantitative relative form/eigenvalue comparison from a supplied two-sided perturbation bound, with explicit factor `delta/(1-delta)`. | Useful for transferring a known margin after matching operators and proving the relative error bound. The same file's commutation theorem only preserves eigenspaces. |
| `RiemannHypothesis/FiniteCertificate.lean:513`, `headCertificate_of_finite`; `:540`, `stability_band_of_finite` | A finite polynomial-block lower bound, Taylor bounds, complement control, and a Schur inequality imply positivity for every window in a fixed band. | A substantial existing finite-to-function-space certification engine. Its explicit hypotheses include `tailLoss <= farFloor` and `crossConst^2 <= lam*(farFloor-tailLoss)`, as well as the finite-block bound. New data and estimates must satisfy these; a positive trial matrix alone is insufficient. It currently concerns the existing band form, not an automatically identified Pólya-weighted form. |

## Corrections to broad inventory readings

The July library map remains useful as a locator. Its phrase "Deligne by
certificate" describes a general checker with certificate hypotheses. It
does not provide a universal certificate generator or the sharp bound by
itself. The class-number entries are explicitly finite in their current
definitions and theorem types.

The older `RiemannHypothesis/Certificate.lean` and newer
`RiemannHypothesis/FiniteCertificate.lean` must be distinguished. The former
retains `nearBlock_nonneg` with a `sorry` and a source comment reporting a
counterexample to that statement. The latter controls the interaction with
the complementary space through the Schur step; it should be evaluated by its
own current proof and axiom output. No fresh acceptance of the unfinished
near-block statement is claimed here.

The strongest immediately reusable items in this inspected group are the
exact matrix certificate checkers, the band certification engine with its
complement estimates, and the general convolution identity. These are assets
to instantiate and compose with justified inputs, rather than assumptions
that can be supplied from their names.

## Verification

Fresh guarded MCP requests for the general `deligne_of_certificate`,
`quadform_nonneg_of_factor_witness`, and `vonMangoldt_mul_sigma_one` are in
`September06InventoryArithmetic.safe-mcp-requests.json`. Result receipt:
`September06InventoryArithmetic.safe-mcp.json`. All three requests completed
successfully with axioms exactly `[propext, Classical.choice, Quot.sound]`,
empty warning lists, and recorded source hashes. The session exited zero at
a 4096 MiB process cap, with dependency builds disabled. The post-session
host process check found no Lean or Lake processes. Other entries above are
source-inspected, not freshly kernel-audited in this inventory pass.
