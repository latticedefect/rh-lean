# Independent review of the invariant degree-32 shell block

2026-10-29. Reviewed `../invariant/INVARIANT_BLOCK.md`,
`invariant_block.py`, `invariant_exact.py`, and `block_structure.py`.
The mathematical reduction and normalization pass. The finite arithmetic
is separately being replayed by the root; this review does not claim an
independent 14-million-path computation.

The dimension bound correctly declares its standard invariant-theory
input: the E8 polynomial generator degrees. For W(E8)^+ invariants below
120, decomposing under a reflection gives an invariant part and an
anti-invariant part. The latter is divisible by all 120 distinct root
linear forms, so it vanishes in degree 32. Removing the radial degree-2
generator leaves exactly five degree-32 monomials, as listed. This is an
upper bound independently of the proposed root-moment basis.

Fischer decomposition is orthogonally equivariant. Therefore the
degree-32 quotient by q times invariant degree-30 polynomials is precisely
the invariant harmonic space. The five proposed polynomials are genuinely
invariant, since their root sums are over the full root shell. Evaluation
at complex metric-null vectors annihilates every multiple of q. An
invertible real-part evaluation matrix therefore proves their classes
independent over R, and the dimension upper bound makes them a basis.
There is no need for the real null cone of the positive-definite metric
to contain a nonzero real vector: the exact computation uses its
complexification explicitly.

Norm composition gives `A_n(qf)=n q A_n f`, so the radial ideal is
preserved. Each left multiplication is a similitude, hence preserves
harmonicity after composition; the finite-sector theorem preserves the
invariant subspace. As a result the five null evaluations determine the
actual operator on the entire five-dimensional quotient, rather than
only an interpolation approximation. The exact program divides the common
12^32 scaling of the shell inputs, with no omitted normalization. Its
independent imaginary-part equations check the remaining Gaussian-integer
evaluation data. All powers are converted to arbitrary-precision objects
before exponentiation; the preliminary linear products involve only
small cached coordinates and cannot overflow int64.

The polynomial restriction checks in `block_structure.py` have the correct
orientation. Since P2(A)P3(A)=0 and their ranks are 3 and 2,
`im P3(A)=ker P2(A)` and `im P2(A)=ker P3(A)` by dimension. Thus multiplying
each proposed A3 restriction by the opposite polynomial verifies it on
the required entire kernel. The coprime factors give the stated rational
3+2 splitting. These are blocks, not unproved assertions that every
chosen basis vector is a Hecke eigenvector.

On invariants A1=240I. Substituting the two A3 restrictions into the
reviewed weight-36 three-coefficient shell formula gives exactly the
stated companion constants 762, −339840, and −5820595200. Once the exact
A2,A3 commutator is zero, that same formula proves commutativity for every
shell on this degree. The modular-only extensions through degree 40 are
correctly kept separate from rational vanishing claims.

The result concerns H32 in the invariant sector. It neither contradicts
the full H32 noncommutator witness nor proves commutativity on all higher
invariant angular degrees.
