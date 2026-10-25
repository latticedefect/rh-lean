# Budget initial-strip audit

Date: 2026-09-06. This is a source and proof-plan audit, not a Lean theorem or an RH proof. No builds were run for this audit.

## Source and exact quantifiers

Primary source: N. G. de Bruijn, *The roots of trigonometric integrals*, Duke Mathematical Journal 17 (1950), 197–226; local original [PDF](../../../Refs/papers/debruijn1950.pdf). Original printed pp.218–220 are PDF pages 23–25, counting the cover. Those pages were rendered and inspected. The existing [reading notes](../../../Refs/papers/debruijn1950.md) are secondary to that inspection.

**Lemma 3, printed p.219:** for every fixed real `λ > 0` and natural number `n`, there exists a positive `Δ(λ,n)` such that, for every real polynomial `f` of degree `n` whose roots are strictly negative real numbers, every zero of

`B_f(z) = ∫_{ℝ} exp(-λ cosh² u) f(cosh u) exp(i z u) du`

satisfies `|Im z| ≤ Δ(λ,n)`.

The bound is uniform over coefficients, nonzero scalar normalization, and locations/multiplicities of the negative roots, at fixed degree and λ. It is **not asserted uniform over all degrees**, nor uniform as λ tends to zero. There is no budget hypothesis in Lemma 3. The zero polynomial must be excluded by the ordinary meaning of a polynomial of specified degree. Nonzero constant polynomials can be handled as degree zero; a bound for degree at most `n` follows by a finite maximum over the individual degree bounds, including degree zero.

Theorem 26 imposes `f'(1)/f(1) ≤ 2λ`. Its `Δ₀(λ,n)` is the least strip bound over the budget-admissible class of degree at most `n`. The paper argues that the polynomial reduction and strong universal factors improve any positive minimum to a strictly smaller bound. It displays a square-radius decrement of one, sufficient for that contradiction. A formal proof can instead iterate a uniform positive decrement until the strip closes, avoiding the need to attain an infimum.

De Bruijn **omits the proof of Lemma 3**. He points to the proof of Theorem 25, with the substitution `u = τ/2`. Theorem 25 concerns `exp(-λ cosh u)` and roots in a sector around the negative axis, and derives its uniform bound from a Gamma-relative asymptotic and a lower bound for a product of linear factors. Its proof is not already a proof about the `cosh²` kernel without the additional calculation.

## Current local foundations versus missing analysis

The source files currently contain explicit Lean proof terms for:

- [BudgetReduction.lean](BudgetReduction.lean): finite-product reduction, negative roots, degree preservation, positivity and budget inheritance.
- [BudgetNormalization.lean](BudgetNormalization.lean), `exists_budget_reduction_general`: the same reduction for the general polynomial class, with `(X-C a)*g = C(2λ)*X*f - derivative f`, `a ∈ [0,1]`, and degree and budget preserved.
- [BudgetKernel.lean](BudgetKernel.lean): super-Gaussian kernel domination, integrability of the full-line cosine integrand, equality with twice the half-line transform, and entire differentiability.
- [PhaseDoor.lean](PhaseDoor.lean): phase-shift strip contraction on `StripApprox`, including `stripApprox_sinhShift` and `stripApprox_coshShift`.

These are observations about the current source; independent build/axiom verification is coordinated by the root task. This audit did not execute Lean.

The missing initial strip is an analytic statement about actual transform zeros. Even after it is proved, conversion to `StripApprox` still requires a justified canonical-product/polynomial-approximation bridge. Entireness and a zero bound alone do not establish that bridge in the local API. The usual classical result also needs a suitable growth/order hypothesis.

The requested corpus sweep covered `SpherePacking`, its Mathlib dependency, `ClassicalRH`, `RiemannHypothesis`, and `PrimeNumberTheoremAnd`, under `Bessel`, `Gamma`, `asymptotic`, `zero strip`, and `cosh`/`integral`, followed by Gamma-ratio/Stirling/complex-asymptotic terms. Modified-Bessel large-order asymptotics and the needed complex Gamma-ratio estimate were not found. Bessel hits were predominantly the Hilbert-space inequality, not the special function.

Reusable foundations are Mathlib `Analysis/SpecialFunctions/Gamma/Basic.lean`: `GammaIntegral`, `Gamma_eq_integral`, `Gamma_add_one`, and `Gamma_conj`. `Analysis/SpecialFunctions/Stirling.lean` proves a factorial asymptotic; it does not supply a sector-uniform complex Gamma estimate. These searches identify an absent local analytic ingredient, not an impossibility theorem.

## Proposed asymptotic interface, not a proved theorem

Use the **full-line** transform and the Fourier convention `exp(+i z u)`. Since `K_f(u)=exp(-λ cosh²u)f(cosh u)` is even, its Fourier transform equals its full-line cosine transform, once the sine term is shown integrable and odd. This agrees with `DeBruijnBudget.budgetTransform`. The existing half-line transform is half this value.

Set `s = i z/2`, `a₀ = λ/4`, and define the principal powers on the right half-plane. Write

`C_λ(s) = (1/2) exp(-λ/2) a₀^(-s) Γ(s)`,

`w(s) = (s/λ)^(1/2)`,

`M_k(z) = ∫_{ℝ} exp(-λ cosh²u) cosh^k(u) exp(i z u) du`.

The exact substitution `y = exp(2u)` gives

`M_k(-2is) = exp(-λ/2) 2^(-k-1) Σ_{j=0}^k binom(k,j) ∫₀∞ y^(s+j-k/2-1) exp(-a₀(y+1/y)) dy`.

The following is a **proposed sufficient analytic target**. For fixed λ and n, establish constants `A > 0`, `R > 0`, `B > 0` such that, whenever `Re s ≥ A` and `|s| ≥ R`, simultaneously for `0 ≤ k ≤ n`,

`|M_k(-2is)/C_λ(s) - w(s)^k| ≤ B |w(s)|^k / |s|`.

Choose `A` large enough that every shifted argument `s+j-k/2` stays in a right half-plane bounded away from the Gamma poles. The leading term comes from `j=k` and the expected ratio `Γ(s+k/2)/Γ(s) ≈ s^(k/2)`. Lower `j` lose integer powers of `s` relative to that leading term.

**Uniformity caveat:** an asymptotic only along positive real `s`, or only in a fixed smaller sector `|arg s| ≤ π/2-ε`, does not prove this target. On `Re s = A`, the argument tends to ±π/2 as `|Im s|` grows. The required relative remainder must remain controlled there, including the second branch in the modified-Bessel expansion and the Gamma half-integer ratios. A bound on an integral by absolute values divided by `|Γ(s)|` can lose an exponential factor and is not a valid shortcut. The target rate `O(1/|s|)` and its stated region must themselves be established; the displayed Mellin identity alone does not prove them.

Conditional on that target, the coefficient-uniform conclusion is elementary. Normalize

`f(y) = a_f ∏_{j=1}^m (1+c_j y)`, with `a_f ≠ 0`, `c_j > 0`, and `m ≤ n`.

For `Re s > 0`, the principal square root has `|arg w| < π/4`. Thus

`|1+c_j w| ≥ 2^(-1/2)(1+c_j|w|)`

and

`|f(w)| ≥ 2^(-m/2)|a_f|∏(1+c_j|w|)`.

All coefficients of `f/a_f` are nonnegative, so summing the moment errors gives

`|B_f(-2is)/C_λ(s)-f(w)| ≤ (B/|s|)|a_f|∏(1+c_j|w|)`.

If `|s| > B 2^(n/2)`, the error is strictly smaller than the main term. Consequently there are no zeros in the sufficiently far lower half-plane of `z`. Reflection gives the upper half-plane. For example, a choice strictly exceeding `2 max(A,R,B 2^(n/2))` gives a finite strip bound. The constants may depend on λ and n; none depends on the `c_j` or `a_f`. No budget enters this argument.

## Integration by parts and exact PhaseDoor constants

Assume the general polynomial identity

`(X-a)g = 2λXf - f'`.

Define `K_h(u)=exp(-λ cosh²u)h(cosh u)` and use the full-line cosine transform `B_h`. Differentiation gives

`K_f'(u) = -K_g(u)(cosh u-a)sinh u`.

For every complex `z`, integration by parts then gives the exact identity

`z B_f(z) = ∫_{ℝ} K_g(u)(cosh u-a)sinh u sin(zu) du`.

For a Lean proof, establish integrability of `K_f sin(zu)`, `K_f z cos(zu)`, and `K_f' sin(zu)`. Apply `MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable`, in Mathlib `MeasureTheory/Integral/IntegralEqImproper.lean:1233`, to `u ↦ (K_f(u):ℂ)` and `u ↦ sin(z*u)`. This theorem directly uses integrability of the product and both derivative terms. It avoids separately proving endpoint limits. An equally direct alternative is `integral_eq_zero_of_hasDerivAt_of_integrable` in that file at line 994, applied to the product `K_f sin(zu)`.

Existing examples of those helpers are `RiemannHypothesis/GuinandWeil.lean` (complex oscillatory integration by parts) and `RiemannHypothesis/Oscillator.lean:126` (integral of a derivative vanishes). Their compact-support hypotheses are application-specific; the Mathlib helpers do not demand compact support.

Let

`S_a G(z) = G(z+i) + G(z-i) - 2a G(z)`.

Cosine addition shows `S_a B_g = 2 B_{(X-a)g}`. Since `phaseAvg I 1 H(z) = i H(z+i)-i H(z-i)`, the exact assembled operator identity is

`phaseAvg I 1 (S_a B_g)(z) = 4 z B_f(z)`.

Expanded, this is

`i [B_g(z+2i)-B_g(z-2i)-2a B_g(z+i)+2a B_g(z-i)] = 4 z B_f(z)`.

This matches `stripApprox_coshShift` with `c=-a` and shift size one, followed by `stripApprox_sinhShift` with shift size one. The first spends `1/2` of squared strip width, the second spends `1`, when their threshold hypotheses hold. This particular composition yields decrement `3/2`; de Bruijn's displayed decrement `1` is a weaker sufficient estimate. Small-strip cases need separate saturated contraction/preservation lemmas; the current displayed PhaseDoor theorems impose their respective threshold hypotheses and must not be applied below them.

**Sign and parity caveat:** for the `exp(+izu)` convention, `phaseAvg ξ b` corresponds to the Fourier-kernel multiplier `ξ exp(-bu)+conj(ξ)exp(bu)`. Thus `phaseAvg I b` corresponds to `-2i sinh(bu)`, not literally `i sinh(bu)`. A general phase operator also does not correspond to merely multiplying an even kernel inside a cosine transform, since an odd multiplier changes parity. The preceding cosine identities, with sine on the intermediate odd factor and the explicit factor four, avoid that ambiguity in the PhaseDoor prose.

At this stage the operator identity and analytic remainder estimates are derived mathematical targets for formalization. They are not new kernel-checked theorems supplied by this audit, and completing them would establish parts of the classical budget theorem, not the remaining connection from this class to the Riemann kernel.

Subsequent verification on 2026-09-06: `BudgetDifferential.lean` proves the kernel
derivative and `budgetTransform_reduction_ibp_of_integrable`, with its three
integrability hypotheses explicit. Both passed the selected build and standard
axiom audit in `verification/September06BudgetProgress.out`. The assembled shift
operator identity and initial-strip asymptotics above remain unformalized.
