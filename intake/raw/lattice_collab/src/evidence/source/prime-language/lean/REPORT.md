# Prime 0.1 Lean semantics

This new module interprets the requested vector AST over the existing exact
rational and real eight-coordinate algebras. The constructor `lattice c`
means `physicalVec (latticeVec c)`, or rationally `latticeVec c / 12`.
Both multiplication kinds, both conjugations and literal operation order
remain distinct. No associativity rule for octavian multiplication is added.

`PrimeLang.Expr.evalR_eq_castQ` proves agreement for every expression tree.
`normSq_evalQ_oct` directly reuses the existing universal `normSq_star` law;
`normSq_evalR` transfers every expression's rational norm to its real norm.
`profile9_cast` proves the rational profile equals nine times the actual
field-norm polynomial after the two normalized rotations, with x acting first
and z second, assuming their rational norms are positive. Its witness may be
any rational vector; the language surface separately requires norm one.

`SignedPath` retains its name, Boolean sign, rational weight and complete AST.
The compiler checks positive path weights. `Context` stores rational height
and natural cutoff as distinct fields. Rational executable heights do not
replace any real-height quantifier of the existing research statements.

## Reproducible build

Run `sh prime-language/lean/check.sh` from the repository root. An optional
compiler-output directory adds its `Research.lean` to the check. The driver
copies the current inputs into a fresh `build-verified.*/sources` directory,
builds fresh `.olean` files into `output/`, retains `build.log`, and writes
`VALIDATION.json` only after all checks pass. It requires explicit public
definition/theorem audits, rejects proof admissions and raised proof limits,
checks every named transitive axiom result, and records input/output hashes.

The Docker image is pinned by immutable SHA256 ID and runs offline on
linux/arm64 with Lean 4.28.0 and Mathlib revision
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Existing V115 and V123 sources and
cached outputs are hash-pinned and mounted read-only. Their original release
validation hashes were checked before the dependency manifest was recorded.
The driver checks the dependency hashes again before and after each build.

The final standalone semantics/driver build is `build-verified.2np9g6wg`.
It audits 43 distinct names, including all 16 explicit public declarations,
syntax/record constructors, projections and recursors, plus eight unchanged
upstream suppliers. Only `propext`, `Classical.choice` and `Quot.sound` occur.
The first failed candidate is retained in `build-verified.d9meu4gu`; its errors
were Lean abbreviation matching and an ambiguous imported name in the cast
bridge. The final statement was not weakened.

The generated-program entry point was exercised against root's
`prime-language/evidence/candidate-01/Research.lean`. The backend correctly
failed the build and retained it in `build-verified.gh39vvd4`: the compiler's
initial `decide` certificates do not reduce rational arithmetic in this
toolchain. Root is repairing certificate generation with kernel arithmetic
tactics. This failure does not affect the independently successful semantics
modules. A preceding unaudited compiler candidate was rejected before Docker
because its public definitions lacked named audits; that defect is repaired
in candidate-01. No generated program is claimed verified by this report.

## Scope

These are semantics theorems and per-program kernel checks. The Python parser,
reference evaluator and compiler are tested software; this is not a universal
proof of compiler correctness. An axiom/source audit is not independent
semantic review. Independent review remains pending until root integrates it.
The proof does not establish scalar P, complete sum T, signed-gate bounds,
uniform transfer or RH. It changes no prior research release.
