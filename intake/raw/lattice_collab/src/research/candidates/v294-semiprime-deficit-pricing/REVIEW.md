# V294 independent review — PASS at the stated finite graph scope

Reviewer: `/root/v294_graph_review`, independent of the author. Frozen candidate
`388c7e89f8fc4b442d7fc58921493d41355ff622aabc80f8322097b3a179145f`;
all 22 pins match before and after review. No candidate correction was needed.

The six endpoints in `DesertTargetAudit.V294` match both intended statements:

| Scope | Exact declaration |
|---|---|
| G1 | `graphDeficit_le_endpointMass` |
| G2 | `graphDeficit_le_graphBudget` |
| L | `signed_lowPrime_pricing` |
| SG1 | `symmetricDeficit_le_endpointMass` |
| SG2 | `symmetricDeficit_le_graphBudget` |
| SL | `signed_symmetric_pricing` |

They retain every real `x ≥ 256`, the literal natural window `⌈4x⌉₊−1`,
original box and divisor W rows with natural division, and explicit J_B where
required. G/L use every prime through `floor(sqrt x)`; SG/SL use any finite P
of primes within the original window. Partners include both orientations and
squares, with the exact interval `[2x/p,4x/p)`. The endpoint mass retains all
original noncoprime edges and every prime power.

The G proof uses least-factor injectivity. The symmetric proof bounds every
product fibre by two, and separately proves the three-divisor square row;
`g(p) ≥ 0` then pays twice the square deficit. The constants are exactly
512/1024 for mass and one/two times graphBudget. Pricing permits arbitrary
signed u and zero-degree vertices while retaining `M ≥ 0` and the explicit
price premise. At degree zero that premise constrains negative u; there is
no hidden positive-degree assumption.

The independent literal-definition and typed-endpoint harness passes.
One fresh native Lean 4.28.0 sequence compiled all seven project modules and
two harness modules, with default proof limits, exit 0, no warnings or retries.
All seven author objects and logs match byte for byte. Exhaustive module
ownership gives 66 candidate constants (31 public, 35 generated) and 41
harness constants, each audited exactly once with only `propext`,
`Classical.choice`, and `Quot.sound`. All 631 direct constants and 116 source/object
module identities reconcile; upstream mathlib uses the explicitly recorded
frozen compiled-cache trust, revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.

The compatibility log is independently reproduced derived metadata, not
kernel stdout; it preserves all 66 records and links the unchanged raw audit.
See [validation](VALIDATION.json), [build evidence](review/INDEPENDENT_BUILD.json),
[compatibility review](review/COMPAT_REVIEW.json), and [runtime](review/RUNTIME.json).

This proves the scoped finite implications. Affordable M, the absolute signed
logarithmic main bound, density/cascade suppliers, full-certificate D,
TwoWidthBound, S, I and RH remain open. Root owns integration and promotion.
The wrapper finished cleanly; no review job remains live.
