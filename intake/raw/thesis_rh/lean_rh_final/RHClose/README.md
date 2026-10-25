# RHClose — the clean base

Work on the RH close happens here. Nothing here is copied; everything is imported from
`RiemannHypothesis/` and `ClassicalRH/`, which stay exactly as they are (every explored path
preserved, none labelled). When a piece is needed, add its `import` to `Core.lean` or
`Drive.lean`, or a new file under `RHClose/` that imports it.

* `RHClose.lean` — root; imports Core and Drive.
* `Core.lean` — the frame: statement, Weil form, equivalences, explicit formula, knife, criterion.
* `Drive.lean` — the S-series being driven (2026-09-02/03).

Build (single lane): `LEAN_NUM_THREADS=4 timeout 900 lake build --old RHClose`.
Axiom check: a scratch file importing `RHClose` with `#print axioms` on the theorem in question,
run with `lake env lean`.
