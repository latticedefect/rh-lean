# cm_corners — 2026-12-14

Tom, 2026-12-14: "Yes, build both" (the two CM corners `j = 1728` and `j = 0` in every supersingular genus, in
Hartnoll–Yang's billiard and Turok's cosmologies, and the Brandt traces as class-number sums).

The Lean is `Vendor/Whole/Dec14/CMCorners/CMCorners.lean` (`RH.CMCorners`). This run checks its data and its cited
inputs: Eichler's trace formula for the Brandt matrices at 167 with the modified Hurwitz class numbers, the Hecke
recursions that give `B₄, B₆, B₈, B₉, B₁₂` from the tree's `B₂, B₃`, the class-number formula across primes, and the
rational maps of Turok's family against the j-function. Earlier runs of the idea: the thesis's receipt 83 §6
(`11_qm_brandt_arithmetic/sage/83_seam_walls_corners_cusps.sage`, not in this repo; it reports the trace-formula match
at the twelve non-square `n ≤ 15`), receipt 80 and 82 (corners and `ν₂, ν₃`). None of those is re-run here; this script
is written fresh.

## Proposal (written before the run)
- QUESTION: (1) At `p = 167`, `n = 1..12`, is `Tr B(n)` (Sage `BrandtModule(167).hecke_matrix(n)`) equal to Eichler's
  sum `Σ_{s ∈ ℤ, s² ≤ 4n} H_p(4n − s²)`, with Gross's modified Hurwitz class number `H_p(0) = (p − 1)/24` and, for
  `D > 0`, `H_p(D) = Σ_{f² | D, −D/f² ≡ 0, 1 (mod 4)} h(−D/f²)/u(−D/f²) · (1 − {−D/f², p})/2`, `u = |O^×|/2`, `{d, p}` the
  Kronecker symbol when `p ∤ f` and `1` when `p | f`? Same at the control primes `p = 5, 7, 11, 13, 23, 37, 101, 173`
  for `n = 1..30` (this exercises the ramified weight ½ and the `p | f` rule). (2) Are the tree's `B167`, `B3_167`
  Sage's `hecke_matrix(2)`, `hecke_matrix(3)` entry for entry, and are Sage's `hecke_matrix(n)` for `n = 4, 6, 8, 9, 12`
  equal to `B₂² − 2`, `B₂B₃`, `B₂³ − 4B₂`, `B₃² − 3`, `B₃(B₂² − 2)`? (3) For every prime `5 ≤ p < 3000`, is the number of
  supersingular `j` in `F_{p²}` (degree of Sage's `supersingular_j_polynomial` plus the census) equal to
  `(p − 1)/12 + ¼(1 − (−4/p)) + ⅓(1 − (−3/p))` and to `dim S₂(Γ₀(p)) + 1`, with `j = 1728` supersingular iff
  `p ≡ 3 (mod 4)` and `j = 0` iff `p ≡ 2 (mod 3)`; for `p < 400` also against `BrandtModule(p).dimension()`? (4) With
  `τ = iK'(m)/K(m)` (mpmath `ellipk`, parameter `m`) and `x = (1 + m)²/m`: is `j(τ) = 256(x − 3)³/(x − 4)` (the thesis's
  formula) and `j(τ/2) = 16(x + 12)³/(x − 4)²` (the torus of `sn` itself, periods `4K, 2iK'`), at `m = −1, e^{iπ/3},
  1/2, 2` and at ten random complex `m`? Is `j` real on the three walls (`Re τ = 0`, `|τ| = 1`, `Re τ = ½`), in
  `[1728, ∞)`, `[0, 1728]`, `(−∞, 0]` respectively, and non-real at a generic interior point? Does the Legendre curve
  `y² = x(x − 1)(x − m)` have `j = 256(m² − m + 1)³/(m²(m − 1)²)` and the curve `Y² = X(X² + 2(1 + m)X + (1 − m)²)` have
  `j = 16(m² + 14m + 1)³/(m(m − 1)⁴)` (Sage, over `ℚ(m)`)?
- HYPOTHESIS: every equality in (1)–(4) holds exactly (integers, rationals, rational functions) or to 1e−25 (the
  numerical j-values at 50 digits). Context, not the claim: at `x = 3` the two j-values are `0` and `54000`, so the
  thesis's "`j = 0` at `x = 3`" holds for the period ratio `τ = iK'/K`, not for the torus of `sn` itself.
- REFUTES / Stop (a Lean statement or its cited input contradicted): any `n` at 167 where the trace and the class-number
  sum differ; a tree matrix differing from Sage's; a Hecke recursion failing; any prime where the class number formula
  or the census fails; `j(τ)` differing from `256(x − 3)³/(x − 4)` beyond 1e−25; a wall where `j` is non-real or out of
  its range.
- NODES: (none)

## Run
- command: `sage -python compute/sage/cm_corners/cm_corners.py > compute/receipts/2026-12-14_cm_corners/log.txt`
- python: Sage's Python 3.14.3 with mpmath 1.4.1 (SageMath 10.9, 2026-05-04)
- machine: Darwin arm64
- repo commit: be18d91a0ec6ecff63feabf6241d6ef390c45b45 (script, Lean module and this receipt uncommitted at the run)
- parameters: Brandt matrices from Sage's `BrandtModule(p).hecke_matrix(n)`; class numbers `h(d)` as the number of
  primitive reduced forms (`BinaryQF_reduced_representatives(d, primitive_only=True)`); Kronecker symbols from Sage;
  the tree's `B167`, `B3_167` parsed from `Definitions/Def_RH_Thesis_Framework_Brandt.lean` and
  `Vendor/Nov01/RicciBrandt/BrandtMatrix167.lean`; supersingular `j` from `supersingular_j_polynomial(p)` (which omits 0 and
  1728) and `EllipticCurve(j = …).is_supersingular()`; mpmath at 50 digits for `ellipk`, `kleinj`, `jtheta`; random `m`
  seeded `20261214`; points exactly on a cut (`m = −1, 2`) moved off it by `1e−40 i`.
- wall time: 24.7 s
- three runs. **Run 1** (`log_run1.txt`) stopped at the control prime `p = 5`, `n = 19, 21, 25, 26, 29`: the script's
  Eichler symbol used "1 when `p | f`" with `f` the index of `Z[b]` in the order, where the rule is about the conductor of
  the order `O_d` itself (for odd `p`: `p² | d`). Nothing at 167 changed (no `D < 167²` meets either rule). The fix is
  marked post hoc in the script. **Run 2**: no stop. **Run 3** (`log.txt`) adds one post-hoc block (marked in the script
  and the log), `W₁₆₇` as Sage's `hecke_matrix(167)`, for `RH.CMCorners.mirror`; its proposal-time output is identical to
  run 2's.
