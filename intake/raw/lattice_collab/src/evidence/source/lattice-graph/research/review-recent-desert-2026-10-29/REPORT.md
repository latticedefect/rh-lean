# Three-hour desert audit and the next proof

The next missing proof is the **uniform small-gradient estimate on the
actual sphere**, followed by the actual pair-overlap decay estimate.
The analytic route is already written in V113. Its arithmetic separation
and polynomial sublevel inputs are now proved in V116. Continue the Lean
formalization from that point; do not rediscover those inputs or rerun
the earlier finite shell experiments.

## Audit scope and coverage

The fixed window is **29 October 2026, 14:49:12–17:49:12 PDT**, ending at
the start of this audit. The entire `/Volumes/data/Projects/motu` workspace
was scanned, including hidden and ignored entries. A second directory
walk checked the file inventory: 166,246 file entries in 4,378 directories,
with no access/stat failures or additional recent file entries. Symlink
directories were not followed outside the workspace.

Creation, modification, or metadata change within the window selected
**321 files and 32 directories**. This deliberately includes recently
edited older files. The selected files comprise 42 Lean sources, 27
Python sources, 77 Markdown files, 31 JSON files, 60 logs, four shell
scripts, 73 compiled Lean files, six Python bytecode caches, and one
NumPy archive. All selected paths have an assessment in the coverage
ledgers. The corresponding V110–V116 source folders were examined with
their relevant earlier context as well.

The audit distinguishes reading sources and recorded outputs from tracing
compiled/cache artifacts. A binary file or a passing finite script does
not establish an analytic theorem. Global ledgers were searched throughout
and their relevant recent sections reviewed; unrelated older mathematical
claims were not all independently revalidated. No new Lean compilation or
large shell replay was needed in this audit: saved successful builds were
checked against unchanged sources and manifests. The six V111–V116
manifests cover 223 unchanged recorded files. The older retrospective and
proof-standard hashes also match. V110 has no `VALIDATION.json` manifest.

`INVENTORY.json`, the four `COVERAGE-*.json` files, and `VALIDATION.json`
record the exact coverage and checks. No existing research artifact was
edited, and no new mathematical proof or experiment was started.

## What we already have

| Existing result | Actual status | Source to reuse |
|---|---|---|
| Actual height-dependent clock, angular spectral scale, phase gradient and cutoff arguments | Earlier paper arguments with exact finite checks and scoped Lean algebra; full analysis not in Lean | V111/V112 audits below |
| Complete shell, physical rotations and probability sphere | Full actual-object Lean proofs | V115 source graph and final audit |
| Same-height return `R_n(t)=exp(-it log n) A_n(t)` | Full Lean proof for every n≥1 and real t | [NaturalReturn.lean:272](/Volumes/data/Projects/motu/lattice-graph/research/novel-V115-lean-foundations-2026-10-29/NaturalReturn.lean:272) |
| Original Mangoldt-weight observable, including all prime powers | Full exact Lean identity and finite discrepancy bound | V115 `ActualGate.lean:50,65` |
| Every actual noncolliding pair has coefficient gap `(12^16 n^8)^−1` | Full Lean proof, including nonvanishing | V116 `CrossGradientRigidity.lean:161` |
| Seven-variable degree≤30 sublevel bound | Full Lean proof for ordinary box volume, exponent1/3840 | V116 `PolynomialSublevelInduction.lean:236` |
| Complete pair expansion and amplitude bound from a per-pair estimate | Full identity and conditional reduction; the per-pair estimate remains a premise | V116 `OscillatoryPairs.lean:77,101,135` |
| Actual sphere/chart separation and cutoff integration by parts | Existing reviewed paper route, not a completed Lean application | V113 `readout/UNIFORM_RETURN.md:68–148` |
| Uniform all-integer return approximation with original prime powers | Existing paper result, conditional Lean transfer, and actual finite reduction | V113 `readout/GATE_TRANSFER.md`; V114 transfer; V115 actual gate |
| Degree32 source, ordered-word covariance and collision geometry | Exact external data, paper arguments and scoped Lean certificates; full provenance/analysis remains incomplete | V113/V114 audits below |
| Signed one-height desert upper bound | Not established by the audited Lean, Python, or paper results | V114 covariance retains the unestimated scalar gate term |

The phase-gradient and cutoff mechanisms themselves are therefore not
fresh discoveries awaiting a new Python search. Conversely, a JSON field
recording an analytic claim is not a computation that establishes it.
The V113/V114 audit found, for example, that some mean/variance values in
`source_kernel.py` are recorded strings, while its symbolic plane and
kernel-coefficient checks are real computations. Likewise
`uniform_constants.py` checks actual norm/table data and exponent
arithmetic; it does not prove the universal sphere or oscillatory bounds.

## The first missing theorem, precisely

For any n≥1 and any two noncolliding lifts in its **complete actual shell**,
let q_k,q_l be their normalized profiles in the actual orthonormal
coordinates, and let

    F = q_l ∇q_k - q_k ∇q_l.

Prove a single absolute constant C>0 works for every such shell and pair:

    μ{y∈S7 : ||F(y)||≤ε} ≤ C (n^8 ε)^(1/3840),  0<ε≤1.

This is a proposed Lean target, not a theorem completed in this audit.
It joins the already-proved coefficient separation and ordinary-box
estimate to the **actual sphere measure**. The missing parts are the
weighted-metric identification, both stereographic chart numerators and
their coefficient lower bounds, and the chart measure comparison.

Then formalize the already-written logarithmic-cutoff integration-by-parts
argument to bound the actual `pairOverlap` uniformly. The existing Lean
shell-summation and exact-weight transfer lemmas can then be applied
without assuming their main analytic input. [NEXT_PROOF.md](NEXT_PROOF.md)
records the full target, quantifiers, existing inputs and work order.

The next genuinely unresolved discovery problem remains the **signed
upper bound across the returns at one height**. Uniform control of each
positive amplitude does not prove that signed bound. The actual-height
connection is retained. A final RH conclusion also needs the exact
growing-height gate-to-RH implication, or a proof of the hypotheses of an
existing RH interface; no such closing implication is supplied by this audit.

## Detailed reviews

- [V110–V112: earlier geometry, clocks and Python discoveries](AUDIT-V110-V112.md).
- [V113–V114: uniform paper route, computational scope and covariance](AUDIT-V113-V114.md).
- [V115–V116: complete Lean statements, assumptions and build evidence](AUDIT-V115-V116.md).

Statistics and empirical averages may guide discovery. Completed universal
claims require full Lean proofs; exact average identities are legitimate
proof ingredients only at the scope actually proved.
