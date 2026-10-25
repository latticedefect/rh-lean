# 168 — Section 3 discrete scalar product-rule test

## Question and bounded scope

This receipt tests one specified discretization only: the literal replacement
of the continuum operator in the field redefinition
`Omega = exp(lambda sigma)` by the existing finite Brandt graph operator

```text
B = BrandtModule(167).hecke_matrix(2),   H = 3 I - B,
```

acting on column vectors of functions, with ordinary pointwise multiplication.
It does not define a new thesis action. It does not test all possible discrete
interactions, counterterms, derivative calculi, or continuum limits. No letter,
chapter, source-audit, or other receipt was edited.

The local paper
`../turok papers/2026_anderson_bateman_herzog_turok_four_derivative_scalar_2608.12210.txt`
was read at its equations (5.1)--(5.6). Its continuum comparison is

```text
Omega = exp(lambda sigma),
(Box Omega)/Omega = lambda [Box sigma + lambda (partial sigma)^2],
L_PS = -(1/2) [Box sigma + lambda (partial sigma)^2]^2.
```

The sign in the finite calculation below follows the thesis convention that
`H=3I-B` is the nonnegative graph Laplacian. It is therefore a convention check,
not a claim that `H` has already been derived from the paper's spacetime `Box`.

## Existing work and why 168 is not a duplicate

The following prior thesis-only sources were inspected before this calculation:

- `165_section2_exact_signature.sage` and its receipt/output fix the actual
  level-167 matrix, column-function convention, inverse-monodromy reversible
  measure, and `H=3I-B`.
- `../../../05_brandt_hamiltonian/sage/01_brandt_matrix_construction.sage`
  independently uses the same Sage Brandt construction and row sums.
- `../../../04_substrate/sage/46_perfect_square_H2_dim0_scalar.sage` tests the
  free square `H^2`, but not the exponential substitution or pointwise product
  rule.
- `../../../experiments/sage/cell_scale_ward_krein_model.sage` contains the
  prior check
  `L(v^2)/2-v*(Lv)=-Gamma` for `L=I-B/3` and one rational field. The associated
  mechanism note records only
  `exp(-epsilon v)L exp(epsilon v) = epsilon Lv - epsilon^2 Gamma + O(epsilon^3)`.

Thus an existing receipt already settles the **second-order normalized-
Laplacian identity**. It does not settle the requested exact `H` convention,
the universal bilinear product rule, the sign of the next term, or whether an
actual higher coefficient is nonzero. Receipt 168 reuses that result and adds
only those missing bounded checks.

## Assumptions and exact level-167 convention

Let `B` be a finite matrix with row sums three, and set `H=3I-B`. For the
pointwise statements below, row sums are the only essential operator
assumption. Nonnegative entries imply `Gamma(f,f)>=0` pointwise. Reversibility
is not needed for the local product rule or exponential expansion; it is the
additional property that supplies a weighted self-adjoint pairing.

The fresh exact Sage construction confirms:

- `B` is the nonsymmetric 15-by-15 nonnegative integer matrix printed in the
  output, and `B*1=3*1`.
- The monodromy weights are `(2,1,...,1,3,1,1,1)`, with the `3` at zero-based
  index 11.
- With `G=diag(1/w_i)`, exactly `G B = B^T G`; normalized `1/w_i` is stationary
  for `B/3`.
- At zero-based vertex 0, row 0 is `(1,2,0,...,0)` and column 0 is
  `(1,1,0,...,0)`. The matrix is not silently symmetrized. Its self-loop
  `B_00=1` contributes zero to every field-difference term.

These are the notebook-165 conventions. All assertions use rationals,
multivariate polynomials, or formal power series over those polynomials.

## Product rule and expansion

For pointwise multiplication, define

```text
Gamma_H(f,q) = (1/2) [f Hq + q Hf - H(fq)].
```

Using `sum_j B_ij=3`, component `i` is exactly

```text
Gamma_H(f,q)_i
  = (1/2) sum_j B_ij (f_i-f_j)(q_i-q_j).
```

No symmetry of `B` is used. In particular,
`Gamma_H(sigma,sigma)_i=(1/2)sum_j B_ij(sigma_i-sigma_j)^2`.

For a formal coupling `g`, row sums also give the exact component formula

```text
exp(-g sigma_i) (H exp(g sigma))_i / g
  = [3 - sum_j B_ij exp(g(sigma_j-sigma_i))] / g.
```

Taylor expansion therefore yields

```text
= H sigma_i
  - g Gamma_H(sigma,sigma)_i
  - (g^2/6) sum_j B_ij (sigma_j-sigma_i)^3
  - (g^3/24) sum_j B_ij (sigma_j-sigma_i)^4
  + ...,
```

and, for every `n>=1`, the coefficient of `g^(n-1)` is

```text
-(1/n!) sum_j B_ij (sigma_j-sigma_i)^n.
```

This verifies the requested signs. The script checks the universal polynomial
product rule and the formal exponential coefficients through `g^5`; the
displayed all-order coefficient follows directly by the formal exponential
series and finite summation.

## Exact nonzero higher term

Take the indicator field `sigma=e_0`. The exact actual-matrix vectors are

```text
H sigma                    = (2, -1, 0, ..., 0),
Gamma_H(sigma,sigma)       = (1, 1/2, 0, ..., 0),
coefficient of g^2         = (1/3, -1/6, 0, ..., 0),
coefficient of g^3         = (-1/12, -1/24, 0, ..., 0).
```

Hence the first term beyond the continuum-shaped `H sigma-g Gamma` truncation
is **exactly nonzero**. Indeed, the complete nonzero components are

```text
row 0: 2(1-exp(-g))/g,
row 1: (1-exp(g))/g.
```

Their expansions reproduce every printed rational coefficient. For the older
normalization `L=I-B/3=H/3`, all these vectors are simply divided by three.

## Constant shift

For every constant `c`, `H*1=0` and all edge differences are unchanged, so

```text
exp[-g(sigma_i+c)] H exp[g(sigma+c)] / g
  = exp(-g sigma_i) H exp(g sigma) / g
```

exactly. Thus every coefficient, including the cubic-difference correction,
is constant-shift invariant. The script also checks that the weighted cubic
cross pairing `(H sigma)^T G Gamma_H(sigma,sigma)` is unchanged. This is only
an algebraic shift identity for the tested finite expression, not a Ward
identity for renormalized couplings.

## What this proves and does not prove

**Proved for this finite discretization:** the exact Brandt matrix obeys the
stated pointwise carré-du-champ product rule; the literal exponential
substitution has the displayed signs; and it contains nonzero higher powers
starting at `g^2` for a concrete field. Consequently, with ordinary pointwise
multiplication, the finite graph Laplacian does **not** obey the continuum
exponential chain rule that truncates after `(partial sigma)^2`.

**Not proved:** this is not a no-go theorem for all discrete interactions or
calculi; not a thesis-derived interacting action; not a continuum limit,
counterterm calculation, renormalization result, or gravitational Ward proof;
and not evidence against the continuum perfect-square theory. A different
discretization, deformed product, auxiliary-field formulation, or controlled
limit could behave differently. The result only rejects literal finite
substitution into this fixed `H` with the pointwise product as an exact
two-term chain rule.

## Validation

Run from `/Users/tbids/Projects/New Physics`:

```sh
DOT_SAGE=/tmp/codex-section3-sol-sage \
  /opt/homebrew/Caskroom/miniconda/base/bin/sage -c \
  'load("thesis_final/notes/Turok Correspondance/notebooks/168_section3_discrete_scalar_product_rule.sage")'
```

The saved output is
`_out/168_section3_discrete_scalar_product_rule.out.txt`. A successful run ends
with `ALL ASSERTIONS PASSED (exact QQ/polynomial/formal-power-series arithmetic)`.
