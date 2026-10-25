# Hom-shell arithmetic audit — 2026-09-06

## Scope and verdict

This asks what a literal degree-two shell certificate can prove about the
`p = 167` Brandt data. It does not certify Sage or classify quaternion ideals.

For each of the 225 exported bases, Lean can identify the quadratic form with
reduced norm on its explicit `ℤ`-span, certify the norm-two shell, and prove its
cardinality is `2 * w j * B i j`. This does **not** prove that the 15 source
bases are all right-ideal classes or that the spans are `I_i * conj(I_j)`.

## 1. What source 68 actually computes

`sage/68_brandt_theta_degree_form.sage:35-64` obtains
`BrandtModule(167).right_ideals()`, forms

```text
L_ij = I_i * conj(I_j),
Graw_ij[k,l] = Trd(b_k * conj(b_l))/2,
G_ij = Graw_ij/(N_i N_j),       H_ij = 2 G_ij,
q_ij(z) = z^T G_ij z = (1/2) z^T H_ij z.
```

It asks Sage for representation numbers through degree 13.  Lines 81-108 check
only the six Hecke indices `{2,3,5,7,11,13}` and find
`B_n(i,j) = r_ij(n)/(2 w_j)`.  The symmetry check in lines 76-79 is likewise a
finite check for `n < 14`; its label is not a proof of a conjugation bijection.
The off-diagonal unit-shell check in lines 70-74 is numerical evidence for
distinct classes, not a formal ideal-class theorem.

The older source-68 JSON has no bases or Grams. The newer exact-data receipt
`RHClose/verification/September06HomShellExport.json` contains:

- invariants `(-1,-167)`, 15 source bases and norms;
- 225 Hom-basis coordinate arrays, raw and normalized rational Grams, integral
  normalized Hessians, inverse Hessians and positive leading minors;
- exact coordinate bounds, all degree-two coordinate vectors, and their counts;
- the independently parsed literal `B167` and weights, compared only after the
  shell enumeration.

Its script exhausts 32,591 bounded-box points; the largest coordinate bound is
7. It records 98 shell vectors with pair multiplicity. The integer-only
`September06HomShellRootCheck.py` independently rechecks all points, vectors,
norm identities, bounds, and `count_ij/(2 w_j) = B167_ij`. These computations
become kernel certificates only when their literals and proofs enter Lean.

## 2. The reduced-norm identity is a small Lean bridge

Mathlib already provides the needed ambient algebra:

- `QuaternionAlgebra.linearEquivTuple` and `basisOneIJK` (`Quaternion.lean:572-590`);
- conjugation as `star`, including `star_mul` and coordinate lemmas (lines 642-707);
- `mul_star_eq_coe` and `star_mul_eq_coe` (lines 728-733).

For `B := QuaternionAlgebra ℚ (-1) 0 (-167)`, define

```text
redNorm(x) := (x * star x).re.
```

If `u = (u0,u1,u2,u3)` are the `1,i,j,k` coordinates, direct simplification of
Mathlib's multiplication gives

```text
redNorm(u) = u0^2 + u1^2 + 167*u2^2 + 167*u3^2
           = u^T D u,             D = diag(1,1,167,167).
```

Mathlib's named `Quaternion.normSq` is for `QuaternionAlgebra R (-1) 0 (-1)`
(`Quaternion.lean:1230-1243`), so it should not be reused for `(-1,-167)`.
The displayed general identity should
be a short `simp` plus `ring` proof from the existing multiplication and star
definitions.

The export stores basis vectors as **rows** of `P_ij`. Thus coefficients `z`
give coordinates `P_ij^T z`. With `N_ij = N_i N_j`, its integer certificate is

```text
N_ij H_ij = 2 P_ij D P_ij^T,       H_ij R_ij = 167 I.
```

Here `H_ij = 2G_ij` and `R_ij = 167 H_ij^-1` is integral. With basis columns
`C_ij := P_ij^T`, the first identity is `N_ij H_ij = 2C_ij^T D C_ij`.
Entrywise integer evaluation proves it. Positive definiteness then makes the
coefficient map injective; a literal nonzero determinant would be even shorter.

## 3. Exact theorem supported by literal data

For each `i,j : Fin 15`, let `beta_ij(z)` be the quaternion with coordinates
`P_ij^T z`, let `S_ij` be the exported list of degree-two vectors, and use the
positive integer norms `N_i,N_j`.  A data module can prove:

```text
(a) redNorm(beta_ij(z))/(N_i*N_j) = z^T G_ij z;
(b) z in S_ij  <->  redNorm(beta_ij(z))/(N_i*N_j) = 2;
(c) S_ij.Nodup;
(d) S_ij.length = 2 * w_j * B167_ij.
```

Statement (b) needs a complete finite reduction. The integer certificates
`H R = 167I` and `4R_kk < 167(bound_k+1)^2` give the needed strict coordinate
bounds when `z^T H z = 4`. The planned generic module
`RHClose.QuadraticShellBound` will certify an integer quadratic value, rational
weighted-SOS coordinate bounds, a finite box, and the shell-membership iff.
It intentionally contains no generated quaternion or 225-form data.

From (a)-(d), Lean may state that the normalized-norm-two shell of
`span_ℤ(rows P_ij)` has cardinality `2 * w_j * B167_ij`. No ideal-class
hypothesis is needed.

## 4. What remains external after the coefficient export

The existing framework does not close the ideal interpretation:

- `Framework/Brandt/Order167FromHurwitz.lean:113-121` defines
  `inMaximalOrder _ := True`; its integer norm and class-number discussion is
  explicitly placeholder material (lines 157-168 and 190-207).
- `YMClosure/BrandtAsAutomorphicForm.lean:197-213` records its key claims as axioms.
- the RHCurves copies contain no quaternion-order or ideal-class definitions.
- `ClassicalRH/Confluence/QuaternaryTheta.lean:43-56` and the SpherePacking
  `PoissonSummationGeneral` API concern full real Euclidean `ℤ`-lattices.  They
  can be used after a real linear transport of `G_ij`; they do not identify the
  exported bases as ideal products.

There is a finite intermediate certificate. From the four exported basis
vectors of `I_i` and `I_j`, form the 16 products
`g_kl = b_i,k * star(b_j,l)`.  Export integer matrices `U : Mat(16,4,ℤ)` and
`V : Mat(4,16,ℤ)` such that every `g_kl` is the indicated `U`-combination of the
four `P_ij` rows and every `P_ij` row is the indicated `V`-combination of the
16 products.  Exact quaternion-coordinate checks then prove

```text
span_ℤ(rows P_ij) = span_ℤ { b_i,k * star(b_j,l) }.
```

That proves equality of two explicit `ℤ`-spans. Calling the factors right
ideals still requires a concrete maximal-order subring and closure certificates.
Calling the 15 factors all ideal classes additionally requires pairwise
inequivalence and exhaustiveness.  Unit-group enumeration is also needed to
identify each literal `w_i` with an actual half-unit-group order.  Independent
coefficient export does not remove any of these classification obligations.

## 5. Entropy specialization supplied by the shell theorem

`RHClose.BrandtGraphEntropy.brandtPi` is
`pi_i = 6/(83 w_i)`.  Put `r_ij := |S_ij| = 2 w_j B_ij`.  Then the raw Brandt
conductance is exactly

```text
c_raw(i,j) = pi_i B_ij = 3 r_ij/(83 w_i w_j).
```

Therefore its Dirichlet form specializes to

```text
E_raw(h) = (1/2) sum_ij c_raw(i,j)(h_i-h_j)^2
         = (3/166) sum_ij r_ij/(w_i w_j) (h_i-h_j)^2.
```

For the row-stochastic normalization `P = B/3`,

```text
E_P(h) = (1/166) sum_ij r_ij/(w_i w_j) (h_i-h_j)^2.
```

This finite algebraic corollary asserts neither an ideal-class theorem nor an
RH stability inequality.

## 6. Minimal sound next theorem

After the generic finite-box lemma, add one generated data module proving
`(a)-(d)` for all 225 entries and the normalized Dirichlet shell formula above.
Name its objects “explicit quaternion lattices indexed by `Fin 15`.”  A later,
separate module may add the two-way product-span matrices.  Reserve “the 15
right-ideal classes” and “Hom ideal lattices” for the still stronger maximal
order, right-ideal, unit, inequivalence, and exhaustiveness certificates.
