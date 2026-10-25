# 165 — Exact certificates for the finite algebra in section 2

## Scope and status

**[Computation, exact]** This notebook reconstructs `BrandtModule(167)` and
certifies the finite signatures, parity restrictions, factorization, golden
kinetic trace and zero modes used in section 2 of `8_letter_to_send.md`.
The final SageMath 10.7 run ends with `ALL ASSERTIONS PASSED`.
No floating-point eigensolver, eigenvalue threshold, or numerical matrix
symmetrization is used. All matrices, congruences and root-isolation endpoints
are over the rationals; the counts are integers.

The source inputs read were the whole section 2, notebooks
`09_the_operator_two_involutions.sage` and
`05_atkin_lehner_trace_split_tower.sage`, and both corresponding saved outputs.
Those receipts guided the assertions but were not loaded as mathematical data.
Notebook 09's floating-point inertia and joint table are replaced here by exact
congruences. Only level 167, not notebook 05's four-level tower, is recomputed.
The local Sage implementations of `monodromy_weights`, `hecke_matrix` and the
Brandt-series matrix construction were also read to fix the conventions.

## Reproduction and artifacts

Run from `/Users/tbids/Projects/New Physics`:

```sh
DOT_SAGE=/private/tmp/165_section2_exact_signature_sage \
  /opt/homebrew/Caskroom/miniconda/base/bin/sage -c \
  'load("thesis_final/notes/Turok Correspondance/notebooks/165_section2_exact_signature.sage")'
```

Append stdout and stderr to
`_out/165_section2_exact_signature.out.txt` to preserve the execution history.
Loading the source this way avoids a generated `.sage.py` beside the notebook.
The source is standalone: no shared helper or other agent's artifact is needed.
The seed is fixed at 165; the saved matrices give the actual basis ordering.

**Failure retained:** The first run passed the rational congruence, parity,
golden-trace and zero-mode assertions, then failed because this Sage polynomial
type has no `sturm_sequence` method. Its output and traceback remain at the
start of the output file. After the explicitly marked rerun separator, a fresh
Brandt construction and every assertion pass. The replacement is the direct
rational Euclidean Sturm recurrence, with recurrence assertions, not a
numerical fallback. The initial deprecated `version()` call was also replaced.

The successful receipt prints the two original Brandt matrices, metric diagonal,
full symmetric form, rational parity bases, restricted matrices, congruence
matrices and diagonals, characteristic factorization and ascending wild
coefficients, all fourteen rational root intervals and endpoint variation
counts. It contains the exact artifacts needed to check the matrix identities
independently. A future Lean port of these rational/integer artifacts is not
provided or claimed here.

## Definitions and coordinate conventions

Use **column vectors of functions** on the fifteen Brandt classes. Set
`B = module.hecke_matrix(2)` and `U = module.hecke_matrix(167)`.
The latter is the rational-coordinate operator; the letter's orthonormal
operator called `U` is its similarity transform, not this raw matrix.

Sage's `monodromy_weights()` gives half the order-unit count. Under the usual
Brandt/supersingular identification these are `w_i = |Aut(E_i)|/2`.
The weights in this run, with zero-based indices, are 2 at index 0, 3 at index
11, and 1 at all other indices. Define `G = diag(1/w_i)` and
`pi_i = (1/w_i)/sum_j(1/w_j)`. Thus:

- `G` has diagonal 1/2, thirteen entries 1, and 1/3 in the printed order.
- The total mass is `83/6 = (167-1)/12`.
- Normalized masses are `3/83`, `2/83`, and `6/83` at the respective classes.
- `B*ones = 3*ones`, all entries are nonnegative integers, and `pi*(B/3)=pi`.
- Exactly `G*B = B.transpose()*G`, `G*U = U.transpose()*G`,
  `U^2=I`, `U*B=B*U`, and `U.transpose()*G*U=G`.

**[Theorem, coordinate consequence]** With `S=G^(1/2) B G^(-1/2)`, the first
identity makes `S` symmetric. The rational symmetric form `K=G*B` satisfies
`K=G^(1/2) S G^(1/2)`. Hence its inertia equals that of the letter's
orthonormal indefinite form, by congruence. Normalizing `G` to `diag(pi)`
only multiplies it by a positive scalar. The monodromy diagonal `diag(w)`
must not be substituted for its inverse in this column-function convention.

## Exact inertia and the joint table

The elimination routine constructs an invertible rational matrix `C` and
checks **exactly** `C.transpose()*form*C = diagonal_matrix(entries)`.
It permits a basis-vector sum when a nonzero symmetric block has zero
diagonal, so it does not assume all leading pivots are nonzero.
The printed diagonal entries are congruence pivots, **not eigenvalues**.

| Rational form | Positive | Negative | Zero |
|---|---:|---:|---:|
| `G` | 15 | 0 | 0 |
| `G B` | 8 | 7 | 0 |
| `G B` restricted to `ker(U-I)` | 7 | 6 | 0 |
| `G B` restricted to `ker(U+I)` | 1 | 1 | 0 |

The full `G B` diagonal certificate is
`[1/2,-2,1/2,-2,1/2,-2,1/2,-4,1/4,-4,9/4,2/9,-1/2,3,-3]`.
The even-space certificate is
`[1/2,-2,1/2,2,-2,2,-2,1/2,-9/2,2/9,-1/2,3,-3]`;
the odd-space certificate is `[-2,2]`.
Also `det(B)=-27` and `det(G B)=-9/2`, so neither is singular.

The rational column bases `E_plus`, `E_minus` have dimensions 13 and 2;
their concatenation is invertible. Assertions check both cross-forms vanish:
`E_plus.transpose()*G*E_minus=0` and
`E_plus.transpose()*G*B*E_minus=0`.
Restrictions are obtained by solving `B*E=E*B_restricted` and checking this
identity, rather than relying on an implicit row-action restriction convention.

**[Theorem from the exact computation]** Since the two self-adjoint operators
commute, the restricted inertias are exactly the joint dimensions for metric
sign `J=sign(S)` and transformed `U`:

| Metric sign | U-even | U-odd |
|---|---:|---:|
| Positive | 7 | 1 |
| Negative | 6 | 1 |

Thus the two labels do not coincide. This is not statistical independence:
the table is not a product distribution. `J` has trace 1 and negative rank 7,
whereas `U` has trace 11 and negative rank 2. The script does not need to
construct a floating approximation to `J` to establish these facts.

## Polynomial, golden sector and zero modes

**[Computation, exact]** The characteristic polynomial is
`(t-3)*(t^2+t-1)*Q_b(t)`, with all factors of multiplicity one, where

```text
Q_b(t) = t^12 - 2*t^11 - 17*t^10 + 33*t^9 + 103*t^8 - 189*t^7
         - 277*t^6 + 447*t^5 + 363*t^4 - 433*t^3 - 205*t^2 + 120*t + 9.
```

Both non-linear factors are checked irreducible over the rationals. The
characteristic polynomial is checked square-free. `Q_b(0)=9`, `Q_b(3)=8217`,
and `Q_b'(1)=54` are fresh exact assertions. **No Galois-group calculation is
performed**; the earlier `S_12` result in notebook 09 is not newly certified.

The rational kernel of `B^2+B-I` equals `ker(U+I)` exactly, proving that the
entire odd space is the golden sector. The even characteristic polynomial is
`(t-3)*Q_b(t)`. The traces are `Tr(B_even)=5`, `Tr(B_odd)=-1`,
`Tr(U B)=6`, and `Tr(B)=4`.

In the printed odd basis:

```text
B_odd = [ 0 -1]    H_odd = [3 1]    (H^2)_odd = [10  7]
        [-1 -1]            [1 4]                [ 7 17]
```

For `H=3I-B`, the golden characteristic polynomial is `t^2-7*t+11`;
that of the kinetic square is `t^2-27*t+121`. Consequently the golden trace
of `H^2` is **27**, with the intertwining into the full square asserted.

Both `H` and `H^2` have rank 14, algebraic zero multiplicity one, and kernel
exactly the rational span of the constant vector. `B` has no zero mode.
The identity `G*H^2=H.transpose()*G*H` is also checked exactly.

## Rational spectral bounds

An independent Sturm count of `(t^2+t-1)*Q_b(t)` has variation counts
`(14,7,0)` at `(-3,0,3)`. Hence it has seven negative and seven positive real
roots there; together with the simple eigenvalue 3 this independently
confirms the full sign count. Bisection produces fourteen disjoint rational
open intervals, each containing exactly one root and of width at most
`1/10000`. Every endpoint has square strictly less than 8, certifying the
strict finite-instance bound `|lambda_cusp| < 2*sqrt(2)` without invoking a
floating approximation or reproving Deligne's general theorem.

The largest cuspidal eigenvalue lies in
`(21621/8192,86487/32768)`. Therefore:

- `11817/32768 < gap(H) < 2955/8192`, in particular `0.36 < gap(H) < 0.361`.
- `139641489/1073741824 < gap(H^2) < 8732025/67108864`.

The decimals in the first bound are finite rational numbers, not numerical
eigensolver estimates. These are dimensionless gaps of the finite operators.

## Identification and open boundaries

**[Interpretation, not established here]** Calling the constant mode a photon,
calling the odd parity a CPT sheet exchange, or identifying `H^2` with a
physical four-derivative scalar kinetic operator is not a consequence of the
matrix certificates. No physical units, interaction or observable algebra is
constructed here. Root-number agreement with independently constructed
newforms is also **not** checked by computing `U`; the receipt certifies the
Hecke parity and its signs, not that additional arithmetic identification.

**[Open beyond this finite receipt]** Positivity for interacting physical
transition operators, a Bateman–Turok observable-class correspondence and a
continuum interacting field theory remain outside these calculations. Exact
free finite signatures neither establish nor refute those identifications.
The letter, verification ledger and all other agents' files are unchanged.
