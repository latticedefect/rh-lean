# Prime 0.1 independent review

**PASS at the stated scope.** No unresolved material finding remains. This
reviewer authored neither the implementation, Lean semantics, nor example.
The review followed `plugins/desert-rh/skills/lean-proof-review/SKILL.md`.
Exact reviewed hashes are frozen in `review/FREEZE.json`.

`PrimeLang.Expr.evalR_eq_castQ` proves agreement for every expression over the
actual coordinate algebra. The lattice constructor uses `latticeVec/12`;
field and octavian products, conjugations, and parentheses stay distinct.
`normSq_evalQ_oct` reuses the actual norm law. `normSq_evalR` preserves its
real interpretation. `profile9_cast` retains positive factor norms and
`z⋆(x⋆y)`, matching the actual normalized rotations; the surface separately
requires a unit witness. All 16 explicit semantics declarations and their
43-name audit are inventoried in `lean/audit-declarations.json`.

Independent exact extraction matched all 64 octavian terms, 64 field basis
products, and 64 lattice coefficients to immutable source. Paths retain both
signs, positive weights, labels, ordering, and a lossless acyclic binding
graph. Roots retain factor digits, exact cuts, original height and height/d;
16 and 24 branch independently from 8. Nine catalog results and five open
obligations retain their original evidence levels.

The final release is `evidence/candidate-07`, with fresh offline pinned Lean
4.28.0 build `lean/build-verified.cityo544`. Review reproduced exact generated
Lean and execution JSON from the current compiler/program, reconciled the
source map, and checked all source, output, driver, dependency and log hashes.

- All 16 software tests and 21 example checks pass.
- All 85 generated certificates build; the combined audit covers 130 explicit
  declarations and 157 named declarations. All 48 pinned dependencies match.
- Only `propext`, `Classical.choice`, and `Quot.sound` occur. No admissions,
  custom axioms, native shortcuts, or raised proof limits are used.
- Four documented stylistic tactic linters are disabled. Kernel checking,
  axiom audits, heartbeat and recursion limits remain unchanged.
- The actual backend rejects the deliberately false `1 = 2` fixture with
  unsolved goals and no success marker or validation manifest. The expected
  failed build is `lean/build-verified.w3pyp71d`. Its source under
  `review/negative/` is a rejection fixture, not a research proof. A preceding
  sandbox Docker denial is archived separately and supplies no kernel evidence.

All three reported defects were repaired and rechecked: ignored split
keywords, exponential provenance expansion, and missing modulus/lattice
size checks. Invalid inputs now fail with line diagnostics. Thirty doublings
retain all 31 bindings in 3,277 JSON bytes. Statement limits and direct-reference
value lemmas also bound compiler expansion. Reproducible scripts and results
are under `review/`; `release-checks.json` pins the successful manifest/build.

This PASS covers universal vector semantics, the actual profile bridge, the
finite compiled example, and tested software. It is not universal compiler
correctness or a guarantee that every bounded program compiles. Rational
heights do not replace real-height quantifiers. P, T, transfer, the independent
signed estimate, the exact moving-height implication, and RH remain open.
No 144-state, bit, degree, or dimension bound is established. No job remains live.
