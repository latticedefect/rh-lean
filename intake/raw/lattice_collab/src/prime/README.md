# Prime 0.1 — preserved language release

This optional language/tooling snapshot preserves its **V127-era** example and
catalog. The RH program's current frontier is V176 in `research/current/`.
Do not follow historical “next” entries as current tasks.

`lean/PrimeCore.lean` contains the expression semantics on the actual coordinate
algebra; `PrimeAudit.lean` audits those declarations; `Research.lean` is the final
generated example. The portable full build includes these with `--with-prime`.
`lean-source-manifest.json` preserves their exact source identities.

To run or edit the original Python tool in a writable, ignored original-layout
tree, follow [the materialization instructions](../evidence/README.md).
The 16 software tests and 21 exact rational example checks are separate from
Lean verification. The compiler can emit the preserved 85-check Lean example
byte-for-byte; this does not prove universal compiler correctness.

The tool keeps both products, parenthesized histories, signs, exact coefficients,
root residues and cuts. Its executable height is rational; the research
theorems retain their real-height quantifiers. No 144-state, fixed bit-width or
quantum-hardware claim is made.
