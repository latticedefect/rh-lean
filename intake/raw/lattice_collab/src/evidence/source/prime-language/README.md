# Prime 0.1

An executable research language for the project's exact prime lifts, two
multiplications, ordered histories and root decompositions. Its first program
replays the fusion identity and ordered profile witnesses and carries a
source-pinned account of the current proof frontier.

```sh
python3 prime-language/prime.py run prime-language/examples/current_work.prime
python3 prime-language/prime.py check prime-language/examples/current_work.prime --out /tmp/prime-check-01
python3 -m unittest discover -s prime-language/tests -v
```

Run these from the motu project root. `run` needs only Python 3.10+ and uses
exact integer/rational CPU arithmetic. `check` also needs the project's existing
Docker installation, cached pinned Lean 4.28 image and unchanged verified
research dependencies. It uses no network. The output directory must be new or
empty; prior evidence is preserved. `compile` has the same arguments as `check`
but only writes the Lean program and manifests. `run --json` gives full results.

```text
prime 0.1
context height = 1001/2
context cutoff = 100000000000000000

prime p2 = 2
prime p3 = 3
lift x : p2 = lattice(2, 0, 0, 0, 1, 0, -1, 0)
lift z : p3 = lattice(0, 4, 0, -6, 1, 26, 16, 15)
let y = lattice(1, 0, 0, 0, 0, 0, 0, 0)

check forward: profile9(x, z, y) == 1/144
check reverse: profile9(z, x, y) == 121/16
path first + 1 = star(z, star(x, y))
path second - 1 = star(x, star(z, y))
root eighth = split(4333224817852416, 8)
```

## What the language keeps

- Exact coefficients in `[1, √2, √3, √6, i, i√2, i√3, i√6]`.
  `vec` supplies physical coordinates; `lattice` supplies integer coefficients
  in the original octavian basis, then divides stored coordinates by 12.
- Explicit `field` and `star` operations, separate conjugations, every
  parenthesis, lift choice, path label, positive weight and sign.
- Exact modulus coefficients `(norm, cm2, cm3, cm6)`. These describe place
  moduli before logarithmic energy readouts. `modulus(x)` returns the field
  product with its field conjugate. `norm(x)` means **squared octavian norm**.
- `profile9(x,z,y)` means **nine times** the field-norm profile after the
  normalized rotations x then z. It requires positive factor norms and a
  norm-one witness. It retains the actual rotation convention proved upstream.
- Root exponent residues and quotients, `n = q*m^d`, integer cut, original
  height and `height/d`. Degrees 16 and 24 branch from 8. Each displayed split
  is independently certified; the general refinement theorem is a source
  reference, not a new compiler-correctness theorem.

The executable height parameter is rational; the original research theorems
quantify over real heights. Angles, logarithmic energy and analytic gates are
not numerically evaluated by this version. There is no 144-state cap, fixed
bit width, or quantum hardware claim. Raw exact coordinates need not lie in
[-1,1]; normalized rotations have their own established normalization.

## Verification boundary

`run` is exact **external computation**. `compile` emits a Lean syntax tree,
concrete value certificates, prime/lattice membership checks, root arithmetic
certificates and named axiom audits. `check` freshly builds these with the pinned
Lean kernel and reports success only after the audits pass. The generated
source, original program, source map, outputs and build logs remain inspectable.

`PrimeCore` proves that every expression's rational evaluation agrees, after
casting, with its compositional real interpretation in the existing coordinate
algebra. It also connects `profile9` to the actual normalized rotations and
reuses the universal octavian norm law. The Python parser, code generator and
root-factorization algorithm are **tested software, not a universally verified
compiler**. Kernel checks certify the emitted statements; reviewers can inspect
their source mapping. Source catalog references retain their previous evidence
level; importing a reference does not prove it again.

History is stored as a lossless reference graph: each binding is recorded once,
and later expressions point to it. Repeated subexpressions therefore do not
cause exponential output growth. Endpoint summaries retain both signs and all original paths even when net
weight is zero. They do not authorize quotienting histories or discarding
information needed after an interior insertion. The two example paths have
illustrative unit weights; they do not compute the complete signed source T or
the original Mangoldt-weighted analytic gate.

## Extending a program

The complete grammar is in [SPEC.md](SPEC.md). Add statements to a new `.prime`
file, use `check name: left == right` for a concrete exact claim, and run `check`.
False claims fail. Floats, arbitrary Python calls, implicit vector multiplication,
duplicate names and invalid profile domains fail with line diagnostics.

An `evidence ID` references a supported catalog entry; `obligation ID` records an
open one. Neither introduces a Lean axiom. The example preserves five open
targets: scalar integrality P, complete signed calibration T, uniform transfer,
the original-weight signed bound, and the exact moving-height RH implication.
The mathematical next task remains V127's mixed modulo-two trace suppliers.

The implementation has explicit resource limits (1 MB source, 1024 statements, 80 expression
nesting levels, 4096-bit rationals, a bounded exact trial-factorization budget).
These are adjustable software limits, not claims about the mathematical state
space. This workload is small and exact, so GPU execution adds no benefit.

Generated certificates disable four stylistic tactic linters because they use
a shared simplification vocabulary. Kernel checking, axiom audits, heartbeat
and recursion limits remain unchanged.
