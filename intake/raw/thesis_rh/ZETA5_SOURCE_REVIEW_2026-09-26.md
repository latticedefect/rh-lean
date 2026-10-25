# ζ(5) source review and thesis connections — 2026-09-26

User-supplied source: [mo271/Zeta5](https://github.com/mo271/Zeta5), reviewed at commit **f19a1960609f7d38e7b63fd2acb05e6f60a7b741**. This is a read-only source/CI review, not a local rebuild or a full independent review of every proof module. No code was vendored and no project toolchain was changed.

## What the formal result actually says

[Solution.lean](https://github.com/mo271/Zeta5/blob/f19a1960609f7d38e7b63fd2acb05e6f60a7b741/Solution.lean) proves

```lean
theorem irrational_five : ∃ x, Irrational x ∧ riemannZeta 5 = x
```

by `Apery.irrational_five`. The inspected `Apery/Zeta5.lean` defines the real value as the convergent sum of reciprocal fifth powers and proves equality to Mathlib's complex `riemannZeta 5`; the target is not a newly defined substitute for zeta. The challenge file intentionally contains the benchmark `sorry`; the separate solution is what Comparator tests.

The [Comparator run](https://github.com/mo271/Zeta5/actions/runs/35914565128) completed successfully at this exact commit, including its Run Comparator step. Its inspected configuration permits only `propext`, `Classical.choice`, and `Quot.sound`. The ordinary Lean CI also reports success. This is external CI evidence; no fresh local axiom print is claimed. The source pin uses Lean 4.34.0-rc1, Mathlib `f385f9fd18abed332ebcd3df239cb357e264aceb`, and PrimeNumberTheoremAnd `04d81b2a68ea3548b9990813fdc463c78511f412`.

## The mechanism that matters for the thesis

The full inspected files `Construction`, `Positivity`, `Criterion`, `MainEstimate`, `Main` and `Zeta5` expose a concrete chain:

1. The entries of a Hankel matrix are affine polynomials in a candidate value X. At X = ζ(5), a proved moment representation makes it the Gram matrix of a positive weight. Its determinant is strictly positive.
2. Arithmetic normalization produces integer polynomials Q_n of degree 37n.
3. The main estimate proves, eventually, `0 < Q_n(ζ(5)) < exp(-c n²)` for some c > 0. This uses the formalization's own normalization and positive decay rate, not a claim that every constant in the original preprint was reproduced.
4. If ζ(5) = a/b were rational, multiplying by b^(37n) would give a positive integer tending to zero, a contradiction. `Criterion.lean` explicitly proves the denominator-clearing step and that contradiction.

Thus positivity is one ingredient; the arithmetic integrality and asymptotic small-value bound are what make it an irrationality proof. The construction and verified estimate are useful mathematical sources, beyond the headline result.

## Chapter 9: what changes and what stays open

The irrationality statement can be cited for the special value appearing in the three-loop term `-(215/24) ζ(5)`. It does **not** derive the coefficient -215/24, select its framework decomposition, or construct the external-electron vertex/source law. Irrationality also does not establish linear or algebraic independence from ζ(3), powers of π or the other periods in C3. In particular it does not by itself imply ζ(5) lies outside a particular algebraic number field.

Tom Blackburn subsequently supplied the exact reading `215/24 = (2*107+1)/(2*12) = (214+1)/24`, with 24 the Leech dimension. Chapter 7 already gives `215=5(36+7)`, so 43 has an arithmetic reading too. Chapter 9 now records both connections and replaces the old arithmetic-gap label with the physical coefficient-selection question. The ζ(5) irrationality theorem does not itself select either expression.

## Chapter 16: a different Hankel construction

Here the special-value variable X enters the **entries** before taking a determinant. In the thesis's raw Pólya Hankel candidate, the spectral variable z enters `det(z I - H_N)` for an already positive moment matrix. These are different polynomial families.

`RHClose/HankelConvergenceObstruction.no_hankel_convergence` rules out scalar-normalized raw characteristic polynomials converging locally uniformly to `Xi_line`; its proof uses their nonnegative roots and Xi's real-axis decay. It does not reject the Zeta5 construction, nor every shifted, symmetrized or other moment construction. Conversely, positive Zeta5 determinants do not provide the thesis's missing same-window Pólya energy/covariance comparison. A proposed reuse must identify the actual form and prove its transfer and bounds.

## Evidence and scope

The [source manifest](review_checks_2026-09-26/sequential_root/zeta5_source_manifest.json) saves inspected file hashes, commit, toolchain and CI-step evidence. The source read covers the endpoint, its real-zeta identification, positive moment representation, irrationality criterion and main-estimate assembly; it does not claim a complete manual read of the large generated certificate tables or a new local Lean build. The repository attributes the underlying preprint to A. Fauzan (17 September 2026); that attribution is retained separately from Tom Blackburn's thesis construction.
