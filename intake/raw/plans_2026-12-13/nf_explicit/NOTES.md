# The converse for number fields: OpenAI's ERH gives von Koch's `lcm` bound (started 2026-12-13)

Tom: "Yes, start it", after `../../plans_2026-12-12/von_koch/` built von Koch's door for every number field
(`RH.NFVonKoch.ne_zero_of_lcmBoundK`: the `lcm` bound gives the zero-free half-plane) and asked about the converse.

The target, `RH.NFExplicit.lcmBoundK_of_criticalLine`: OpenAI's `CriticalLine`, with Hecke's functional equation and
finite order for its continuations, gives `LcmBoundK K` for every number field `K`. That is, the `lcm` of the ideals of
norm `≤ x` has `log N(lcm_x) = x + O(√x log² x)`. This is the arithmetic content of their ERH, the number-field form of the
Poincaré-sphere paper's `lcm` criterion.

## Files

`NFExplicit.lean` (namespace `RH.NFExplicit`) is compiled by `build.sh` against `NFVonKoch` in `.lake/von_koch_scratch/`
(made by `../../plans_2026-12-12/von_koch/build_nf.sh`).
- `NFExplicit.out` has two warnings, the `sorry`s of `zero_density` and `explicit_formula`.
- `Axioms.out`: the five proved links are on `[propext, Classical.choice, Quot.sound]`. `zero_density`, `explicit_formula`
  and the target `lcmBoundK_of_criticalLine` add `sorryAx`, through the two nodes only.

**A correction made here.** `HeckeFE` first said `Λ_K(1 − s) = Λ_K(s)` for all `s ≠ 0, 1`. That is false for this
`completed`: at `s = −2`, Mathlib's `Γ(−1) = 0` makes the product `0` while `Λ_K(3) ≠ 0`. It now holds at the non-integer
`s`, where every factor is regular; the integers are discrete, so nothing is lost.

`NFGolden.lean` (`RH.NFGolden`): **the first node fill, done.** `HeckeFE` holds at `ℚ(√5)` for every continuation,
OpenAI's included (`heckeFE_golden`), on standard axioms (`Axioms.out`). An Opus agent filled it on the skeleton written here.
- `gGolden = (s − 1) ζ(s) L(χ₅, s)` continues `(s − 1) ζ_{ℚ(√5)}`, using the record's `dedekindZeta_eq` and `zetaReg`.
- `completed_gGolden`: off the integers, `Λ_{ℚ(√5)} = ξ(s) · 5^{s/2} Λ(χ₅, s)`.
- `gaussSum_chi5`: the Gauss sum of the golden character is exactly `√5`:
  `e(1/5) − e(2/5) − e(3/5) + e(4/5) = 2cos(2π/5) − 2cos(4π/5)`, via Mathlib's `cos(π/5) = (1 + √5)/4`. Hence
  `rootNumber_chi5 = 1`.
- `heckeFE_gGolden`: Mathlib's `completedRiemannZeta_one_sub` and `completedLFunction_one_sub` for the primitive even `χ₅`,
  with `5^{(1−s)/2} · 5^{s−½} = 5^{s/2}`.
- `eq_gGolden`: every continuation is `gGolden`, by the identity theorem.

At `ℚ(√5)` the open input `HeckeFE` is closed. `FiniteOrder` and the two nodes remain.

## The chain, node by node

| node | statement | status | what it needs, and where the pieces are |
|---|---|---|---|
| `IsContinuation`, `ERH` | OpenAI's four clauses, split | definitions | their `CriticalLine` (`RH.NFVonKoch.OpenAICriticalLine`) |
| `HeckeFE K g` | `Λ_K(1 − s) = Λ_K(s)`, `Λ_K = |d_K|^{s/2} Γ_ℝ^{r₁} Γ_ℂ^{r₂} g/(s − 1)` | **open input** (Hecke 1917) | Not in Mathlib or the record for general `K`. A Lean proof outside both is reported in arXiv:2610.38870 (a completed Dedekind zeta and its functional equation, ported from a Fermat's Last Theorem formalization); not read: port it rather than rebuild. For abelian `K` it follows from the Dirichlet functional equations (Mathlib: `completedRiemannZeta_one_sub`, `DirichletCharacter.completedLFunction_one_sub`) once `ζ_K = Π_χ L(χ)` is known. **Closed at `ℚ(√5)`** (`RH.NFGolden.heckeFE_golden`), from the record's `RH.GoldenResidue.dedekindZeta_eq` |
| `FiniteOrder g` | `|g(s)| ≤ C exp(C|s| log(|s| + 2))` | **open input** | Hecke's integral representation, or for abelian `K` the growth of `ζ` and `L(χ)` in vertical strips (not in Mathlib at the pin) |
| `zero_density` | `#{ρ : |γ − t| ≤ 1} ≤ C log(|t| + 2)` | **node, `sorry`** | Jensen's formula (Mathlib `Analysis/Complex/JensenFormula.lean`) on discs around `2 + it`, with `FiniteOrder`, `HeckeFE` and Stirling for `Γ` |
| `explicit_formula` | `ψ_K(x) = x − Σ_{|γ| ≤ x} x^ρ/ρ + O(log² x)` | **node, `sorry`** | truncated Perron for `−ζ_K'/ζ_K` (not in Mathlib; the record's PNT+ copy `thesis_rh/lean_rh_final/PrimeNumberTheoremAnd/PerronFormula.lean` has the smoothed kernel `x^s/(s(s+1))`, on Lean v4.28), rectangles and residues (Mathlib `integral_boundary_rect_eq_zero_of_differentiableOn`; PNT+ `ResidueCalcOnRectangles.lean`), and `ζ_K'/ζ_K = Σ_{|γ − t| ≤ 1} 1/(s − ρ) + O(log |t|)` (Hadamard; PNT+'s `HadamardFactorization.lean` is a stub). The template is the outside tree's `explicit_formula_closed` for Dirichlet characters, used by `RH.ExplicitPull` |
| `zerosBox_finite`, `norm_zsum_le`, `norm_zsum_erh`, `recip_bound_of_density`, `psiBoundK_of_explicit` | finiteness; triangle inequality; under ERH `|x^ρ| = √x`; zero density gives `Σ 1/|ρ| ≤ C log² T`; the assembly | **proved**: an Opus agent filled them on this skeleton; standard axioms | the assembly is the record's `RH.ExplicitPull.psi_grh_bound` pattern, for `ζ_K` |
| `lcmBoundK_of_criticalLine` | the target | **assembled**, depends on the two nodes | |

## An alternative for abelian fields

For abelian `K`, `Λ_K = Σ_χ Λ·χ` over the characters of `Gal(K/ℚ)`, so `ψ_K(x) = Σ_χ ψ(x, χ)` up to the ramified primes.
For quadratic `K` this is exactly `ψ_K = ψ + ψ_χ` (`../../plans_2026-12-12/von_koch/scratch/nf_von_koch.out`). With GRH for
each `χ`, the record's `RH.ExplicitPull.psi_grh_bound` gives each `ψ(x, χ) = O(√x log² x)`. That route needs no
`HeckeFE` or explicit formula for `ζ_K`, only:
- the factorization;
- the outside tree, absent from this checkout, which `ExplicitPull` is compiled against.
