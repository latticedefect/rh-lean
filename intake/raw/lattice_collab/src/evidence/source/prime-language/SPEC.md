# Prime 0.1 implementation contract

A small exact research language for this project's actual eight-coordinate
radical/octavian construction. No fixed state count, approximation or new axiom.
Root degrees are independent positive integers, not a division-algebra dimension.
The surface compiler and reference evaluator use Python's standard library.
The Lean target defines expression semantics using the existing ClockAlgebra;
compiled programs carry kernel-checked concrete results. The parser/compiler
itself is tested software, not a universally verified compiler.

## Semantic interface (formalizer owns lean/)

Namespace `PrimeLang`, module `PrimeCore` importing `MixedProfile` and
`PhysicalLifts`. Inductive `Expr` constructors, names fixed for compiler use:
`literal (v : DesertOctavian.VecQ)`, `lattice (c : DesertOctavian.VecZ)`,
`add (a b : Expr)`, `scale (q : ℚ) (a : Expr)`, `oct (a b : Expr)`,
`field (a b : Expr)`, `octConj (a : Expr)`, `fieldConj (a : Expr)`.
Define `Expr.evalQ` in the original radical basis
[1,sqrt2,sqrt3,sqrt6,i,i*sqrt2,i*sqrt3,i*sqrt6]. Lattice means actual
physical latticeVec(c)/12. No normalized-octet coefficient convention is mixed in.
Define actual real interpretation `Expr.evalR` and prove for every expression
`evalR e = castQ (evalQ e)`, retaining literal operation order.

Define rational `profile9 (x z y : VecQ)` as
9*fieldNormPoly(star z (star x y))/(normSq z^4*normSq x^4).
Prove its cast agrees with the actual normalized two-rotation field-norm
readout under positive norms, using existing theorems. The surface requires
positive factor norms and a norm-one witness, avoiding division-by-zero.
Reuse `normSq_star` for the universal norm rule; do not assert associativity.
A simple `SignedPath` stores name:String, positive:Bool, weight:ℚ, expr:Expr.
Context height:ℚ and cutoff:ℕ remain explicit separate fields/data.
Audit all public definitions and theorems. Default limits; no admissions or
custom axioms. Frozen old releases are read-only.

## Surface v0.1 (root owns compiler, examples, tests)

Line-based .prime source, # comments; mandatory `prime 0.1` header.
`context height = RATIONAL` and `context cutoff = NATURAL`.
`prime NAME = NATURAL` checks primality.
`lift NAME : PRIME_NAME = lattice(INTEGER, ... eight coefficients)` checks norm.
`let NAME = EXPR`; `check NAME: EXPR == EXPR` (also !=, <=, <, >=, >).
`show NAME = EXPR` records exact output.
`path NAME + WEIGHT = VECTOR_EXPR` (or -) retains the full expression tree.
`root NAME = split(POSITIVE_INTEGER, POSITIVE_DEGREE)` records factorization,
quotient/residue digits, exact reconstruction, cutoff and height/degree.
`evidence ID` references a pinned source catalog with distinct evidence levels.
`obligation ID` references the catalog's open obligations, never an axiom.

Expressions: exact integers/fractions, names, eight-coordinate `vec(...)`,
`lattice(...)`, `basis(0..7)`, `add`, `sub`, `scale`, `star`, `field`,
`oct_conj`, `field_conj`; scalar `norm`, `field_norm`, `cm2`, `cm3`, `cm6`,
`profile9`, and vector `modulus`. Integer exponentiation is allowed for scalars.
No implicit vector multiplication, reassociation, floating values or arbitrary
Python execution. Name/type errors include line numbers. Positive path weight
is separate from sign. Both signs and full original paths survive cancellation.

CLI: `python3 prime-language/prime.py run FILE` for exact discovery output;
`compile FILE --out DIR` emits Lean + manifest/source map; `check FILE --out DIR`
compiles and runs pinned Lean offline, reports verified only after success.
Artifacts retain input/semantic/dependency hashes and axiom audit. `run` never
claims Lean verification. The example covers fusion, energy, order-dependent
profiles, signed paths, root degrees 2/4/8/16/24, height/cuts and current proof
frontier references. It does not pretend to implement the entire historical corpus.
