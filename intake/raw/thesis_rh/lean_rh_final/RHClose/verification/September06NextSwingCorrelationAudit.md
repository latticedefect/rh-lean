# Next-swing autocorrelation audit — 2026-09-06

RH is not proved. This audit isolates one quantitative consequence of compact
support, implements it in Lean, and records exactly what it changes in the
prime-comb estimate.

## Existing definitions and search result

The active definitions are in `RiemannHypothesis/WeilForm.lean`:

```lean
autocorr g t = ∫ w, g w * g (w + t)
primeComb x g =
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    Λ n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))
```

`IsWindow x g` supplies smoothness, evenness, and the strict exterior support
law

```lean
Real.log x / 2 < |w| → g w = 0.
```

The existing general estimate is
`RHClose.CombCeiling.abs_autocorr_le` in
`RHClose/CombCeiling.lean`:

```lean
|autocorr g u| ≤ ∫ w, g w ^ 2.
```

The free-radius vanishing theorem is
`RiemannHypothesis.CombBound.autocorr_eq_zero_of_support`; it applies after
`2*r < |u|` and therefore does not cover the intermediate range
`r ≤ |u| ≤ 2*r`.

Searches over `RHClose/`, `RiemannHypothesis/`, `ClassicalRH/`,
`PrimeNumberTheoremAnd/`, `SpherePacking/`, and the vendored Mathlib used the
terms `autocorr`, `autocorrelation`, `correlation`, `translation support`,
`shift support`, `disjoint translate`, `half mass`, `half norm`, `path chain`,
and `chain bound`. No existing theorem gives the factor `1/2` from compact
support. The closest reusable project proofs are:

- `RHClose/CombCeiling.lean`: compact-support integrability and the unrestricted
  square expansion;
- `RiemannHypothesis/LevyEnergy.lean`:
  `sq_sub_autocorr_nonneg`, translation invariance, `combEnergy`;
- `RiemannHypothesis/CombBound.lean`: `abs_tooth_le`, finite comb ceilings, and
  free-radius support vanishing;
- `RiemannHypothesis/PinningLemma.lean`: `tooth` and
  `primeComb_eq_sum_tooth`;
- Mathlib `MeasureTheory/Integral/Bochner/{Basic,Set}.lean`:
  `abs_integral_le_integral_abs`, `integral_mono_ae`,
  `integral_indicator`, and `integral_add_compl`;
- Mathlib `MeasureTheory/Group/Integral.lean`:
  `integral_add_right_eq_self`;
- Mathlib `MeasureTheory/Measure/Typeclasses/NoAtoms.lean`:
  `Measure.ae_ne`.

## The half-mass argument

Let `M = ∫ g(w)^2 dw`, suppose `g(w)=0` when `h < |w|`, and assume
`0 ≤ h ≤ u`. Except at `w=0`, a nonzero product
`g(w) g(w+u)` forces

```text
w < 0 ≤ w+u.
```

Indeed, `w>0` would give `w+u>h`, while `w+u<0` would give
`|w|>h`. Split the two squares in `2|ab| ≤ a²+b²` across
`Iio 0` and `Ici 0`. Translation invariance turns the shifted nonnegative
half-line square integral back into the nonnegative half of `M`, while
`integral_add_compl` joins it to the negative half. The exceptional point
`w=0` is null for Lebesgue measure. Thus

```text
2 * |autocorr g u| ≤ M.
```

This proof does not assume `g ≥ 0`. The absolute value and the endpoint
`u=h` are both part of the theorem.

## Implemented Lean target

`RHClose/SupportOverlapBound.lean` now provides:

- `two_abs_autocorr_le_mass_of_support`, the general continuous compact-support
  theorem with hypotheses `0 ≤ h ≤ u` and strict exterior support;
- `two_abs_autocorr_le_mass_of_halfWidth`, specialized to `IsWindow x g` and
  `log x / 2 ≤ u`;
- `two_abs_tooth_le_mass_mul_weight_of_halfWidth`, the termwise prime-tooth
  consequence;
- `tailPrimeComb` and `tailPrimeWeight` for the finite range
  `log x / 2 ≤ log n`;
- `two_abs_tailPrimeComb_le_mass_mul_tailPrimeWeight`:

```lean
2 * |tailPrimeComb x g| ≤
  (∫ w, g w ^ 2) * tailPrimeWeight x.
```

The final source SHA-256 is
`d3a2caa8b173129c1b8dc09ec4e38e78a12475480bcf7b0997f7d54a7cbb3a38`.
The selected-file command passed at `-j2 -M4096` in 2.74 seconds. All seven
public declarations have complete axiom reports using only `propext`,
`Classical.choice`, and `Quot.sound`. Exact commands, the superseded import
failure, hashes, and outputs are recorded in
`September06SupportOverlapBound.compile.json` and
`September06SupportOverlapBoundAxioms.out`. Guarded MCP verification remains
for root.

## Effect on the prime comb

Split the arithmetic weight below the cutoff into

```text
W_head = Σ_{n≤x, log n < (log x)/2} Λ(n)/√n,
W_tail = Σ_{n≤x, (log x)/2 ≤ log n} Λ(n)/√n.
```

The existing Cauchy--Schwarz estimate gives `M` per unit of head weight; the
new theorem gives `M/2` per unit of tail weight. Consequently the same
termwise triangle argument yields on paper

```text
|primeComb x g| ≤ M * (W_head + W_tail/2).
```

This is a real improvement and the implemented tail theorem is its new input.
It does not supply the all-scale closing estimate. The weighted von Mangoldt
sum is still of order `sqrt x`; the upper half of the index range contributes
at half strength rather than disappearing. The exact closing target in
`RHClose/ArchDominance.lean` is

```text
2 * primeComb x g ≤
  2 * poleMoment g ^ 2 + levyEnergy g
    + archKernel 0 * M.
```

The support estimate alone does not relate the residual `sqrt x` comb weight
to the pole and Lévy terms, and `archKernel 0` is negative. It therefore does
not prove this uniform inequality.

There is a systematic stronger direction: compress translation by `u` to
`[-h,h]`. If `N*u ≥ 2h`, the compression is nilpotent of order `N` modulo
endpoints, and the Haagerup--de la Harpe numerical-radius inequality suggests
the sharp factor `cos(pi/(N+1))`, with `N = ceil(2h/u)`. The `N=2` case is the
half-mass theorem proved here. Formalizing the general finite-chain spectral
bound would require a separate matrix/operator development and was not needed
for this bounded swing.

## Translated Brandt fallback

The closest accepted finite APIs are
`RHClose.BrandtGraphEntropy.brandtPi_sum`,
`brandtB_threeRegular`, `brandt_detailed_balance`, and
`RHClose.HomShellArithmetic167.normalizedBrandtDirichlet_eq_quaternionShellEnergy`.
They support the following exact paper identity. For

```text
D_t(F) = (1/2) Σ_i,j pi_i B_ij ∫ (F_i(w)-F_j(w+t))² dw,
```

the class-constant embedding `F_i(w)=g(w)` and the row sum `Σ_j B_ij=3`
give

```text
D_t(F) = 3 * (M - autocorr g t).
```

Replacing `B` by `B/3` gives exactly `M-autocorr g t`. This construction
preserves translated support and the overlap information lost by the rejected
point-sampling map. It also reproduces the existing jump bracket in
`RiemannHypothesis.LevyEnergy.combEnergy` exactly. Since the image is constant
in the class coordinate, the positive Brandt gap on class-orthogonal vectors
does not improve it. A useful next formal target would be the displayed
product-space identity, but it needs a nonconstant, canonically controlled
window-to-class map before it can contribute a new closing estimate.
