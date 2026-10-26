# Blind read-back — `replan/unit6-bessel`, 1 bundle and 15 statements (2026-10-26)

Auditor: a fresh Claude Opus agent that saw only `Definitions/Def_RH_Bessel.lean`, the 15 `Theorems/Thm_RH_Bessel_*.lean` stubs
(read with `git show replan/unit6-bessel:<path>`) and Mathlib source (`MellinTransform.lean`, `Gamma/Deligne.lean`, `Gamma/Basic.lean`,
`Gamma/Beta.lean`); no prose, no plan, no registry, no receipts, no `intake/` (in particular not the Prove2me sources the stubs were
generated from), no commit messages; no header pointer followed. Nothing compiled, nothing written in the repository. Its report is
reproduced verbatim in §1; the orchestrator's comparison with the port's intent (dag/plans/2026-10-26_unit6_bessel.md, the Prove2me
FLT `LanglandsTunnell_ArchBessel` cluster) follows in §2.

## 1. The auditor's report, verbatim

# Gate A blind read-back: `replan/unit6-bessel` @ 4534e23

Auditor saw only: `Definitions/Def_RH_Bessel.lean`, the 15 `Theorems/Thm_RH_Bessel_*.lean` stubs (via `git show replan/unit6-bessel:<path>`), and Mathlib source (`Mathlib/Analysis/MellinTransform.lean`, `Gamma/Deligne.lean`, `Gamma/Basic.lean`, `Gamma/Beta.lean`). Header comments, receipts, plans and intake were not followed.

Mathlib objects used throughout:
- `mellin f s = ∫ t in Ioi 0, (t:ℂ)^(s-1) • f t` (Bochner integral; it is 0 when the integrand is not integrable).
- `MellinConvergent f s` means `IntegrableOn (fun t => (t:ℂ)^(s-1) • f t) (Ioi 0)`.
- `Complex.Gamma` is the usual Γ, analytically continued. Mathlib sets it to 0 at 0, −1, −2, … (`Gamma_zero`, `Gamma_neg_nat_eq_zero`).
- `Complex.Gammaℝ s = π^(−s/2) · Γ(s/2)`.
- `cpow` `(t:ℂ)^w` is the principal power. For t > 0 it equals exp(w log t).
- `HasDerivAt g g' x` is the ordinary derivative of g : ℝ → ℂ at x.

---

## The bundle `Def_RH_Bessel`

```lean
def besselKernel (ν : ℂ) (x : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (Real.exp (-(x * (t + t⁻¹) / 2)) : ℂ) * ((t : ℂ) ^ (ν - 1))
theorem besselKernel_def ... := rfl
```

**What it is.** besselKernel(ν, x) = ∫₀^∞ exp(−x(t + 1/t)/2) · t^{ν−1} dt. This is a Lebesgue/Bochner integral over (0, ∞), with complex values, for any ν ∈ ℂ and any real x. `besselKernel_def` just unfolds the definition (`rfl`). Nothing else is declared.

**Value when the integral diverges.** The integrand is continuous on (0, ∞), so it is measurable. When it is not integrable, Mathlib's Bochner integral returns 0. That happens for every x ≤ 0:
- At x = 0 the integrand is t^{ν−1}, with modulus t^{Re ν − 1}. This is never integrable on (0, ∞).
- At x < 0 the exponential factor blows up at both ends.

So **besselKernel ν x = 0 for all x ≤ 0 and all ν**. This is a junk value, not K_ν.

**For x > 0 it is 2·K_ν(x)**, twice the modified Bessel function of the second kind. Derivation: start from K_ν(x) = ∫₀^∞ e^{−x cosh u} cosh(νu) du = ½ ∫_{−∞}^{∞} e^{−x cosh u} e^{νu} du. Substitute t = eᵘ, so du = dt/t, cosh u = (t + t⁻¹)/2 and e^{νu} = t^ν. This gives K_ν(x) = ½ ∫₀^∞ e^{−x(t+t⁻¹)/2} t^{ν−1} dt, hence besselKernel ν x = 2K_ν(x).

Two consequences used below:
- t ↦ 1/t gives besselKernel(−ν) = besselKernel(ν).
- conj(besselKernel ν x) = besselKernel ν̄ x.

Below, B_ν(x) := besselKernel ν x.

---

## 1. `besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div`

(a)
```lean
theorem RH.Bessel.ArchBessel.besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div
    (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    besselKernel ν x =
      (((2 / x : ℝ)) : ℂ) ^ ν *
        ∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-(τ + x ^ 2 / (4 * τ))) : ℂ) * ((τ : ℂ) ^ (ν - 1))
```

(b) Hypotheses: ν is any complex number and x > 0.

(c) Conclusion: B_ν(x) = (2/x)^ν · ∫₀^∞ exp(−τ − x²/(4τ)) τ^{ν−1} dτ. Here (2/x)^ν is the principal power of the positive real 2/x.

(d) Paraphrase: the "Schläfli/Basset" form of K_ν. The classical statement is K_ν(x) = ½(x/2)^ν ∫₀^∞ e^{−τ−x²/4τ} τ^{−ν−1} dτ. Here it appears with ν ↦ −ν, which is the same identity because K_{−ν} = K_ν. Proof: substitute t = 2τ/x. Then x t/2 = τ, x/(2t) = x²/(4τ), dt = (2/x) dτ and t^{ν−1} = (2/x)^{ν−1} τ^{ν−1}. Both bases are positive, so cpow multiplies, and (2/x)^{ν−1} · (2/x) = (2/x)^ν.

(e) True. The substitution holds for Bochner integrals even without integrability, and both sides converge anyway.

(f) It does not say anything for x ≤ 0. It does not mention K_ν. It does not give the τ^{−ν−1} form directly.

## 2. `eq_mul_cpow_mul_besselKernel_of_continuousOn_of_mellin_eq_mul_GammaR_mul_GammaR`

(a)
```lean
theorem ... (f : ℝ → ℂ) (A p q : ℂ) (σ₀ : ℝ)
    (hcont : ContinuousOn f (Set.Ioi 0))
    (hM : ∀ s : ℂ, σ₀ < s.re →
      MellinConvergent f s ∧ mellin f s = A * Complex.Gammaℝ (s + p) * Complex.Gammaℝ (s + q)) :
    ∀ t : ℝ, 0 < t →
      f t = 2 * A * ((t : ℂ) ^ ((p + q) / 2)) * besselKernel ((p - q) / 2) (2 * Real.pi * t)
```

(b) Hypotheses:
- f : ℝ → ℂ is continuous on (0, ∞).
- On the half-plane Re s > σ₀, f's Mellin integral converges absolutely and equals A · Γℝ(s+p) · Γℝ(s+q), where Γℝ(s) = π^{−s/2}Γ(s/2).

(c) Conclusion: for every t > 0, f(t) = 2A · t^{(p+q)/2} · B_{(p−q)/2}(2πt).

(d) Paraphrase: Mellin uniqueness applied to the inverse Mellin transform of a product of two Γℝ factors. The product Γℝ(s+p)Γℝ(s+q) is the Mellin transform of ½ t^{(p+q)/2} B_{(p−q)/2}(2πt), the archimedean Whittaker function. Check, with α = (p+q)/2 and ν = (p−q)/2:
- M[t^α B_ν(2πt)](s) = (2π)^{−(s+α)} M[B_ν](s+α).
- Using statement 7, this is (2π)^{−(s+α)} 2^{s+α−1} Γ((s+p)/2) Γ((s+q)/2) = ½ π^{−(s+α)} Γ((s+p)/2) Γ((s+q)/2) = ½ Γℝ(s+p) Γℝ(s+q).

So the factor 2 and the 2π are right.

(e) Plausibly true:
- Mellin convergence on one vertical line Re s = σ means t^{σ−1}f(t) is in L¹(dt). With u = log t this is an L¹ function whose Fourier transform is determined, so the two functions agree a.e. Continuity of both on (0, ∞) upgrades a.e. equality to equality everywhere.
- Pick a line with Re s > max(σ₀, −Re p, −Re q) so that both functions converge there.

Caveat: σ₀ is unconstrained. If σ₀ < max(−Re p, −Re q), then hM demands convergence where the true f diverges, and it demands mellin f s = 0 where s+p or s+q hits a pole (Mathlib's Γ is 0 there). In that regime the hypothesis can only hold with A = 0, where f = 0 and the conclusion is still true. This is harmless; the statement is not false.

(f)
- It does not assert the converse: it does not prove that the Whittaker function's Mellin transform is the Γℝ product.
- It says nothing about t ≤ 0.
- It does not require or give a strip of convergence for f.

## 3. `exists_besselKernel_ne_zero`

(a) `theorem ... (ν : ℂ) : ∃ x : ℝ, 0 < x ∧ besselKernel ν x ≠ 0`

(b) Hypotheses: ν is any complex number.

(c) Conclusion: some x > 0 has B_ν(x) ≠ 0.

(d) Paraphrase: K_ν is not identically zero on (0, ∞).

(e) True. For example, by statement 7 its Mellin transform 2^{s−1}Γ((s+ν)/2)Γ((s−ν)/2) is nonzero, since Γ has no zeros. Alternatively use the asymptotics K_ν ~ √(π/2x) e^{−x}. For real ν, B_ν > 0 everywhere.

(f) It is not positivity. For imaginary ν, K_ν has zeros on (0, ∞). It does not say B_ν is nonzero for large x.

## 4. `hasDerivAt_besselKernel`

(a)
```lean
theorem ... (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => besselKernel ν x)
      (-(besselKernel (ν - 1) x + besselKernel (ν + 1) x) / 2) x
```

(b) Hypotheses: x > 0.

(c) Conclusion: x ↦ B_ν(x) is differentiable at x with derivative −(B_{ν−1}(x) + B_{ν+1}(x))/2.

(d) Paraphrase: the classical K_ν′ = −(K_{ν−1} + K_{ν+1})/2. The relation is linear, so the factor 2 is irrelevant. Proof: differentiate under the integral. ∂ₓ e^{−x(t+1/t)/2} = −½(t + t⁻¹) e^{…}, and multiplying by t^{ν−1} gives −½(t^ν + t^{ν−2}).

(e) True. Domination is fine locally around any x > 0.

(f) It does not say B_ν is smooth, and it says nothing at x ≤ 0. At x = 0 the function jumps from 0 to the blow-up of K.

## 5. `hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel`

(a)
```lean
theorem ... (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => besselKernel ν x) (-besselKernel (ν + 1) x + ν / (x : ℂ) * besselKernel ν x) x ∧
      HasDerivAt (deriv fun x : ℝ => besselKernel ν x)
        ((1 + ν ^ 2 / (x : ℂ) ^ 2) * besselKernel ν x - (deriv (fun x : ℝ => besselKernel ν x) x) / (x : ℂ)) x
```

(b) Hypotheses: x > 0.

(c) Conclusion, two parts:
1. B_ν′(x) = −B_{ν+1}(x) + (ν/x) B_ν(x).
2. The function `deriv B_ν` (Mathlib's derivative, defined everywhere and 0 where not differentiable) is differentiable at x with derivative (1 + ν²/x²) B_ν(x) − B_ν′(x)/x.

(d) Paraphrase:
- Part 1 is the recurrence K_ν′ = −K_{ν+1} + (ν/x) K_ν.
- Part 2 is the modified Bessel equation x²y″ + xy′ − (x² + ν²)y = 0, solved for y″.

(e) True. Part 1 is equivalent to statement 4 combined with statement 9. Part 2: (0, ∞) is open, so `deriv B_ν` agrees with the true derivative near x, and its derivative there is the true y″.

(f) It does not name the ODE as such. It does not state uniqueness or that K_ν is the decaying solution.

## 6. `integrableOn_exp_neg_mul_add_inv_mul_cpow`

(a)
```lean
theorem ... (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ => (Real.exp (-(x * (t + t⁻¹) / 2)) : ℂ) * ((t : ℂ) ^ (ν - 1))) (Set.Ioi 0)
```

(b) Hypotheses: x > 0, any ν.

(c) Conclusion: the defining integrand of B_ν(x) is Lebesgue-integrable on (0, ∞).

(d) Paraphrase: the integral defining K_ν converges absolutely for x > 0.

(e) True. Near 0, e^{−x/(2t)} kills t^{Re ν − 1}. Near ∞, e^{−xt/2} decays.

(f) It does not mention `besselKernel` by name, only its integrand. It gives no bound.

## 7. `mellin_besselKernel_eq_mul_Gamma_mul_Gamma`

(a)
```lean
theorem ... (ν s : ℂ) (hs : |ν.re| < s.re) :
    MellinConvergent (fun x : ℝ => besselKernel ν x) s ∧
      mellin (fun x : ℝ => besselKernel ν x) s =
        (2 : ℂ) ^ (s - 1) * Complex.Gamma ((s + ν) / 2) * Complex.Gamma ((s - ν) / 2)
```

(b) Hypotheses: |Re ν| < Re s, the correct strip of convergence.

(c) Conclusion: ∫₀^∞ x^{s−1} B_ν(x) dx converges absolutely and equals 2^{s−1} Γ((s+ν)/2) Γ((s−ν)/2).

(d) Paraphrase: the classical ∫₀^∞ x^{s−1} K_ν(x) dx = 2^{s−2} Γ((s+ν)/2) Γ((s−ν)/2), doubled.

Check by Fubini: ∫ x^{s−1} e^{−x(t+1/t)/2} dx = Γ(s) (2t/(1+t²))^s. Then substitute u = t² to get Γ(s) 2^{s−1} B((s+ν)/2, (s−ν)/2), and Γ(s) · B(a, b) with a + b = s gives the product of Gammas.

(e) True.
- Convergence: near 0, |K_ν| ≍ x^{−|Re ν|}, with only a log when ν = 0.
- The hypothesis is exactly what is needed, and it implies Re s > 0.
- The factor 2^{s−1}, rather than 2^{s−2}, correctly reflects B = 2K.

(f)
- It says nothing outside the strip. Outside it the Mathlib `mellin` is a junk 0 or a divergent value, not the continuation.
- It does not state the convergence strip is sharp.

## 8. `mellin_besselKernel_mul_besselKernel_eq`

(a)
```lean
theorem ... (μ ν s : ℂ) (hs : |μ.re| + |ν.re| < s.re) :
    MellinConvergent (fun x : ℝ => besselKernel μ x * besselKernel ν x) s ∧
      mellin (fun x : ℝ => besselKernel μ x * besselKernel ν x) s =
        (2 : ℂ) ^ (s - 1) *
          (Complex.Gamma ((s + μ + ν) / 2) * Complex.Gamma ((s + μ - ν) / 2) *
            Complex.Gamma ((s - μ + ν) / 2) * Complex.Gamma ((s - μ - ν) / 2)) / Complex.Gamma s
```

(b) Hypotheses: |Re μ| + |Re ν| < Re s.

(c) Conclusion: ∫₀^∞ x^{s−1} B_μ(x) B_ν(x) dx converges absolutely and equals 2^{s−1} Γ((s±μ±ν)/2) / Γ(s), where Γ((s±μ±ν)/2) means the product over all four sign choices.

(d) Paraphrase: the classical formula ∫₀^∞ x^{s−1} K_μ K_ν dx = 2^{s−3} Γ((s±μ±ν)/2) / Γ(s), for example Gradshteyn–Ryzhik 6.576.4 with a = b, multiplied by 4. This is the Rankin–Selberg archimedean integral.

Spot check at μ = ν = ½, where K_{1/2} = √(π/2x) e^{−x}:
- Left side: ∫ x^{s−1} (π/2x) e^{−2x} dx = π 2^{−s} Γ(s−1).
- Right side: duplication twice gives π 2^{−s} Γ(s−1). ✓

(e) True. The hypothesis is the exact strip, since near 0 the product is ≍ x^{−|Re μ|−|Re ν|}.

(f) Nothing outside the strip. It is not specialised to μ = ν̄ (statement 14 does that implicitly).

## 9. `mul_besselKernel_eq_mul_sub`

(a)
```lean
theorem ... (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    ν * besselKernel ν x = (x : ℂ) / 2 * (besselKernel (ν + 1) x - besselKernel (ν - 1) x)
```

(b) Hypotheses: x > 0.

(c) Conclusion: ν B_ν(x) = (x/2)(B_{ν+1}(x) − B_{ν−1}(x)).

(d) Paraphrase: the three-term recurrence K_{ν+1} − K_{ν−1} = (2ν/x) K_ν. Proof: integrate d/dt[e^{−x(t+1/t)/2} t^ν] over (0, ∞). The boundary terms vanish.

(e) True. The sign and the x/2 are right, and the relation is linear, so the factor 2 is irrelevant. At x ≤ 0 it would be 0 = 0 anyway.

(f) Nothing beyond the recurrence.

## 10. `sq_eq_sq_of_whittakerODE_pair_of_add_eq_mul_besselKernel_of_sub_eq_mul_besselKernel`

(a)
```lean
theorem ... (ν μ c C₀ C₁ : ℂ) (P Q : ℝ → ℂ)
    (hP : DifferentiableOn ℝ P (Set.Ioi 0)) (hP' : DifferentiableOn ℝ (deriv P) (Set.Ioi 0))
    (hPode : ∀ y : ℝ, 0 < y →
      (y : ℂ) ^ 2 * deriv (deriv P) y
        + (1 / 4 - ν ^ 2 + 2 * (Real.pi : ℂ) * c * (y : ℂ) - 4 * (Real.pi : ℂ) ^ 2 * (y : ℂ) ^ 2) * P y = 0)
    (hQ : DifferentiableOn ℝ Q (Set.Ioi 0)) (hQ' : DifferentiableOn ℝ (deriv Q) (Set.Ioi 0))
    (hQode : ∀ y : ℝ, 0 < y →
      (y : ℂ) ^ 2 * deriv (deriv Q) y
        + (1 / 4 - ν ^ 2 - 2 * (Real.pi : ℂ) * c * (y : ℂ) - 4 * (Real.pi : ℂ) ^ 2 * (y : ℂ) ^ 2) * Q y = 0)
    (hC₀ : C₀ ≠ 0) (hC₁ : C₁ ≠ 0)
    (hadd : ∀ y : ℝ, 0 < y → P y + Q y = C₀ * (y : ℂ) * besselKernel μ (2 * Real.pi * y))
    (hsub : ∀ y : ℝ, 0 < y → P y - Q y = C₁ * (y : ℂ) * besselKernel (μ + 1) (2 * Real.pi * y)) :
    (μ + 1 / 2) ^ 2 = ν ^ 2
```

(b) Hypotheses:
- P and Q are twice differentiable on (0, ∞).
- P solves y²P″ + (¼ − ν² + 2πc·y − 4π²y²)P = 0 for y > 0.
- Q solves the same equation with −2πc·y.
- C₀ and C₁ are nonzero.
- For y > 0: P + Q = C₀ · y · B_μ(2πy) and P − Q = C₁ · y · B_{μ+1}(2πy).

The ODE is written inline; there is no separate `whittakerODE` definition. With z = 4πy it is the Whittaker equation W″ + (−¼ + κ/z + (¼ − ν²)/z²) W = 0 with κ = ±c/2 and m = ν.

(c) Conclusion: (μ + ½)² = ν².

(d) Paraphrase: the Whittaker functions W_{±c/2, ν}(4πy) of a pair (the n > 0 and n < 0 coefficients of an odd-weight form) can have sum and difference equal to y K_μ and y K_{μ+1} only if the Bessel index is μ = ±ν − ½.

Check, with x = 2πy and L₀ = x²∂² + ¼ − ν² − x²:
- L₀[x K_μ] = −x² K_{μ+1} + x D K_μ.
- L₀[x K_{μ+1}] = −x² K_μ + x D K_{μ+1}.
- Here D = (μ+½)² − ν².

The two ODEs become (bc − a) x K_{μ+1} + a D K_μ = 0 and (ac − b) x K_μ + b D K_{μ+1} = 0, where a ∝ C₀ and b ∝ C₁. Because x K_{μ+1} / K_μ ~ x, the functions x K_{μ+1} and K_μ are independent, so a D = 0 and therefore D = 0.

(e) True and not vacuous. The hypotheses are satisfiable when c = ±1, C₀ = c·C₁ and μ + ½ = ±ν.

Notes:
- P and Q are completely determined on (0, ∞) by hadd and hsub, so hP, hP′, hQ, hQ′ are redundant.
- hC₁ is redundant: with C₁ = 0 the hypotheses are inconsistent.
- The hypotheses silently force c² = 1.

(f) It does not conclude c = ±1. It does not identify P and Q as Whittaker W-functions. It says nothing for y ≤ 0. It does not determine the sign of μ + ½ relative to ν.

## 11. `sq_eq_sq_of_whittakerODE_pair_of_add_mul_eq_mul_cpow_mul_besselKernel`

(a)
```lean
theorem ... (ν μ c ε C a : ℂ) (P Q : ℝ → ℂ)
    (hP ...) (hP' ...) (hPode : ... same as 10, +2πc y ...)
    (hQ ...) (hQ' ...) (hQode : ... same as 10, −2πc y ...)
    (hC : C ≠ 0) (ha : a = 1 / 2 ∨ a = 3 / 2)
    (hH : ∀ y : ℝ, 0 < y → P y + ε * Q y = C * (y : ℂ) ^ a * besselKernel μ (2 * Real.pi * y)) :
    μ ^ 2 = ν ^ 2
```
The P, Q, ODE and differentiability hypotheses are verbatim as in statement 10.

(b) Hypotheses:
- P and Q satisfy the Whittaker ODEs with +2πc·y and −2πc·y respectively.
- c and ε are arbitrary complex numbers. ε may be 0.
- C ≠ 0 and a ∈ {½, 3/2}.
- For y > 0: P + εQ = C · y^a · B_μ(2πy).

(c) Conclusion: μ² = ν².

(d) Paraphrase: if some combination of a κ = c/2 and a κ = −c/2 Whittaker solution with index ν equals y^{1/2} K_μ(2πy) or y^{3/2} K_μ(2πy), then μ = ±ν. This is the even-weight analogue of statement 10 (weight 0 ↔ a = ½, weight 2 ↔ a = 3/2).

(e) Plausibly true, but I am unsure of how hard it is to prove. My check:
- H := y^a K_μ(2πy) decays like e^{−2πy}. The growing solutions of the two equations have leading behaviour x^{∓c/2} e^{x}. These cannot cancel unless c = 0, so P and Q must be multiples of the decaying solutions W_{±c/2, ν}(4πy).
- Matching the leading power x^{a−½} then forces c = 0 when a = ½, and c = ±2 when a = 3/2.
- For a = ½: L₀[√x K_μ] = (μ² − ν²) √x K_μ, so μ² = ν².
- For a = 3/2 and c = ±2: the decaying solutions are x(h′ ∓ h) with h = √x K_ν. Matching the 1/x term of the asymptotic expansion gives 4μ² = 4ν². The edge case ν = ±½ also works out.

So I find no counterexample. However, the proof needs the theory of the irregular singular point at ∞: uniqueness of the decaying solution and the asymptotic expansions. That is substantially more than statement 10 needs.

(f)
- It does not say what c must be.
- It does not exclude ε = 0.
- It does not handle a = 1, the odd-weight case covered by statement 10.
- It does not identify P and Q.

## 12. `Complex.integrableOn_and_integral_Ioi_cpow_mul_one_add_cpow_neg_eq_Gamma_mul_Gamma_div`

(a)
```lean
theorem RH.Bessel.Complex.integrableOn_and_integral_Ioi_cpow_mul_one_add_cpow_neg_eq_Gamma_mul_Gamma_div
    (a b : ℂ) (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (fun v : ℝ => (v : ℂ) ^ (a - 1) * (((1 + v : ℝ)) : ℂ) ^ (-(a + b))) (Set.Ioi 0) ∧
      ∫ v in Set.Ioi (0 : ℝ), (v : ℂ) ^ (a - 1) * (((1 + v : ℝ)) : ℂ) ^ (-(a + b)) =
        Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a + b)
```

(b) Hypotheses: Re a > 0 and Re b > 0.

(c) Conclusion: v^{a−1}(1+v)^{−(a+b)} is integrable on (0, ∞), and its integral is Γ(a)Γ(b)/Γ(a+b).

(d) Paraphrase: the Beta integral of the second kind, B(a, b) = ∫₀^∞ v^{a−1}(1+v)^{−a−b} dv.

(e) True. The hypotheses are exact, and all bases are positive reals. It is not a restatement of Mathlib: Mathlib has only the [0, 1] form (`Complex.betaIntegral`, `Gamma_mul_Gamma_eq_betaIntegral`, `betaIntegral_eq_Gamma_mul_div`). The Ioi form follows from it by substituting v = u/(1−u).

(f) It makes no mention of B(a, b) as a named function.

## 13. `Complex.integrable_and_integral_prod_Ioi_exp_neg_add_mul_cpow_mul_cpow_mul_add_cpow_neg`

(a)
```lean
theorem ... (α β γ : ℂ) (hα : 0 < α.re) (hβ : 0 < β.re) (hγ : 0 < (α + β - γ).re) :
    Integrable (fun p : ℝ × ℝ => Complex.exp (-(((p.1 + p.2 : ℝ)) : ℂ)) * (p.1 : ℂ) ^ (α - 1) *
        (p.2 : ℂ) ^ (β - 1) * (((p.1 + p.2 : ℝ)) : ℂ) ^ (-γ))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) ∧
      ∫ p, (same) ∂(same measure) =
        Complex.Gamma (α + β - γ) * Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β)
```

(b) Hypotheses: Re α > 0, Re β > 0 and Re(α + β − γ) > 0.

(c) Conclusion: on (0, ∞)² with Lebesgue product measure, e^{−(u+v)} u^{α−1} v^{β−1} (u+v)^{−γ} is integrable, and its integral is Γ(α+β−γ) Γ(α) Γ(β) / Γ(α+β).

(d) Paraphrase: a Dirichlet-type double integral. Substituting u = rτ, v = r(1−τ) factors it as ∫₀^∞ e^{−r} r^{α+β−γ−1} dr · B(α, β).

(e) True. The hypotheses are exactly those needed for absolute convergence.

(f) It is stated as a Bochner integral over the product measure, not as an iterated integral.

## 14. `RankinSelberg.exists_entire_apply_zero_eq_zero_mul_Gamma_mul_mellin_besselProfile_eq_one`

(a)
```lean
theorem RH.Bessel.RankinSelberg.exists_entire_apply_zero_eq_zero_mul_Gamma_mul_mellin_besselProfile_eq_one
    (C : ℝ) (hC : 0 < C) (a : ℕ) (ha : 1 ≤ a) (ν : ℂ) (hν : a = 1 → ν.re = 0 ∨ ν.im = 0) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ H 0 = 0 ∧
      ∀ s : ℂ, 1 - (a : ℝ) + 2 * |ν.re| < s.re → 0 < s.re →
        H s * ((1 / 2 : ℂ) * (Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
          ∫ y : ℝ, (((C * |y| ^ a * ‖besselKernel ν (2 * Real.pi * |y|)‖ ^ 2 : ℝ) : ℝ) : ℂ) *
            ((|y| : ℝ) : ℂ) ^ (s - 2)) = 1
```

(b) Hypotheses:
- C > 0 is real.
- a is a natural number with a ≥ 1.
- ν is complex, and if a = 1 then ν is purely imaginary or real.

(c) Conclusion: there is an entire function H with H(0) = 0 such that, for every s with Re s > max(0, 1 − a + 2|Re ν|), H(s) · E(s) = 1. Here E(s) = ½ π^{−s} Γ(s) · ∫_ℝ C |y|^a |B_ν(2π|y|)|² |y|^{s−2} dy, a Bochner integral over all of ℝ, even in y.

(d) Paraphrase: the archimedean Rankin–Selberg factor (the Mellin transform of |Whittaker|² times ½π^{−s}Γ(s)) has no zeros in its half-plane of convergence. Its reciprocal continues to an entire function that vanishes at s = 0.

Computation: |B_ν|² = B_ν B_ν̄. Statement 8 with w = s + a − 1 gives
E(s) = (C/2) π^{1−a−2s} · Γ(s)/Γ(s+a−1) · Γ(w/2 ± Re ν) Γ(w/2 ± i Im ν),
where each ± means the product over both signs.

So 1/E = (2/C) π^{a−1+2s} · s(s+1)…(s+a−2) · ∏ 1/Γ(…), which is entire.
- For a ≥ 2 the factor s gives H(0) = 0.
- For a = 1 the polynomial is empty, and H(0) = 0 requires one of 1/Γ(±Re ν), 1/Γ(±i Im ν) to vanish. This holds if Re ν = 0 or Im ν = 0, which is exactly hν.

(e) True:
- The hypothesis 1 − a + 2|Re ν| < Re s is the exact convergence strip, so the Bochner integral is not a silent 0.
- E is nonzero there because every Γ argument has positive real part.
- H is unique by the identity theorem, so H(0) = 0 is genuine content.
- Without hν, for a = 1 with Re ν ∉ ℤ and Im ν ≠ 0, the statement would be false. hν is sufficient but not necessary: a nonzero integer Re ν also works.

(f)
- It does not give H explicitly.
- It does not say anything for Re s below the strip; the integral is junk there.
- It says nothing about zeros of H other than at 0.
- It does not involve a modular form; C and a are free parameters.

## 15. `mellinConvergent_and_mellin_ofReal_pos_rpow_mul_exp_neg_mul_sq_add_inv_sq`

(a)
```lean
theorem RH.Bessel.mellinConvergent_and_mellin_ofReal_pos_rpow_mul_exp_neg_mul_sq_add_inv_sq (b : ℝ) (hb : 0 < b) (N : ℝ) :
    (∀ s : ℂ, MellinConvergent (fun w : ℝ => ((w ^ N * Real.exp (-(b * (w ^ 2 + (w ^ 2)⁻¹))) : ℝ) : ℂ)) s) ∧
    ∀ x : ℝ, ∃ r : ℝ, 0 < r ∧
      mellin (fun w : ℝ => ((w ^ N * Real.exp (-(b * (w ^ 2 + (w ^ 2)⁻¹))) : ℝ) : ℂ)) (x : ℂ) = (r : ℂ)
```

(b) Hypotheses: b > 0 and N any real number. w^N is `Real.rpow`; only w > 0 matters.

(c) Conclusion: g(w) = w^N e^{−b(w² + w^{−2})}, cast to ℂ, has an absolutely convergent Mellin transform at every complex s. At every real x, mellin g(x) is a strictly positive real number.

(d) Paraphrase: g decays faster than any power at both 0 and ∞, so its Mellin transform is entire. On the real axis it is the integral of a positive function. Substituting u = w² shows mellin g(s) = ½ B_{(s+N)/2}(2b) = K_{(s+N)/2}(2b), but the statement does not use `besselKernel`.

(e) True.

(f) It does not identify the value with K. It does not claim analyticity in s. It says nothing about complex s beyond convergence.

---

## Summary table

| id | reads as | plausibility | issue to raise |
|---|---|---|---|
| Def `besselKernel` | ∫₀^∞ e^{−x(t+1/t)/2} t^{ν−1} dt = 2K_ν(x) for x>0; junk 0 for x ≤ 0 | correct | Factor 2 relative to K_ν; value 0 for x ≤ 0 (never used at x ≤ 0 except a null set in 14) |
| 1 besselKernel_eq_cpow_mul_integral… | B_ν(x) = (2/x)^ν ∫ e^{−τ−x²/4τ} τ^{ν−1} dτ (Basset/Schläfli, t = 2τ/x) | true | none (it is the ν ↦ −ν mirror of the usual form, fine since K_{−ν}=K_ν) |
| 2 eq_mul_cpow_mul_besselKernel_of_…GammaR | Mellin = AΓℝ(s+p)Γℝ(s+q) on a half-plane, f continuous ⇒ f(t) = 2A t^{(p+q)/2} B_{(p−q)/2}(2πt) | true | σ₀ unconstrained: below max(−Re p, −Re q) hM is satisfiable only with A = 0 (harmless). Needs Mellin uniqueness, which Mathlib does not package directly |
| 3 exists_besselKernel_ne_zero | K_ν not identically 0 on (0,∞) | true | none |
| 4 hasDerivAt_besselKernel | B_ν′ = −(B_{ν−1}+B_{ν+1})/2 | true | none |
| 5 hasDerivAt_…_and_hasDerivAt_deriv… | B_ν′ = −B_{ν+1} + (ν/x)B_ν, and y″ = (1+ν²/x²)y − y′/x (modified Bessel ODE) | true | none |
| 6 integrableOn_exp_neg_mul_add_inv_mul_cpow | defining integrand integrable for x>0 | true | none |
| 7 mellin_besselKernel_eq_mul_Gamma_mul_Gamma | M[2K_ν](s) = 2^{s−1}Γ((s+ν)/2)Γ((s−ν)/2), \|Re ν\| < Re s | true | none (strip exact, factor 2 accounted) |
| 8 mellin_besselKernel_mul_besselKernel_eq | M[4K_μK_ν](s) = 2^{s−1}∏Γ((s±μ±ν)/2)/Γ(s), \|Re μ\|+\|Re ν\| < Re s | true | none (checked at μ=ν=½) |
| 9 mul_besselKernel_eq_mul_sub | νK_ν = (x/2)(K_{ν+1} − K_{ν−1}) | true | none |
| 10 sq_eq_sq_of_whittakerODE_pair_of_add…_of_sub… | W_{±c/2,ν} pair with P±Q = C·y·K_μ, C′·y·K_{μ+1} ⇒ (μ+½)² = ν² | true | Differentiability hypotheses and hC₁ redundant (P, Q fixed by hadd/hsub). Hypotheses silently force c = ±1 and C₀ = cC₁. Not vacuous |
| 11 sq_eq_sq_of_whittakerODE_pair_of_add_mul… | P + εQ = C y^a K_μ(2πy), a ∈ {½, 3/2} ⇒ μ² = ν² | true (unsure) | Strongest statement: c, ε free (ε = 0 allowed). Proof needs decaying-solution uniqueness and asymptotics at the irregular singular point ∞. I found no counterexample |
| 12 Complex.integrableOn_and_integral_Ioi_…Gamma_div | Beta integral of the second kind on (0,∞) | true | Not in Mathlib in this form (Mathlib has the [0,1] form) |
| 13 Complex.integrable_and_integral_prod_Ioi_… | ∫∫ e^{−(u+v)}u^{α−1}v^{β−1}(u+v)^{−γ} = Γ(α+β−γ)B(α,β) | true | none |
| 14 RankinSelberg.exists_entire_…_eq_one | ½π^{−s}Γ(s)·∫_ℝ C\|y\|^a\|B_ν(2π\|y\|)\|²\|y\|^{s−2}dy has an entire reciprocal vanishing at 0 | true | hν is needed only for a = 1 (sufficient, not necessary). H is determined by the identity theorem, so H(0) = 0 has content |
| 15 mellinConvergent_and_mellin_ofReal_pos_… | Mellin of w^N e^{−b(w²+w⁻²)} converges for all s and is real positive at real s | true | Does not mention besselKernel (it equals K_{(s+N)/2}(2b)) |

No statement is vacuous. None is false as written.

## Dependencies (by constants used, and by the evident proof route)

- Uses `besselKernel`: 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 14.
  - 6 restates only its integrand.
  - 12, 13 and 15 do not import the bundle.
- Uses `mellin` / `MellinConvergent`: 2, 7, 8, 15. Uses `Gammaℝ`: 2. Uses `Complex.Gamma`: 7, 8, 12, 13, 14.
- Natural proof route (not forced by the Lean):
  - 6 underlies everything about B_ν.
  - 4 and 9 come from 6 (differentiation and integration by parts under the integral). 5 follows from 4 and 9.
  - 7 comes from 6 together with 12 (Fubini plus the second-kind Beta integral). 8 comes from 13 and 12, or from 7 by Mellin convolution.
  - 2 comes from 7 together with Mellin uniqueness. 3 comes from 7, or from asymptotics.
  - 14 comes from 8 (with μ = ν, ν̄).
  - 10 and 11 come from 5 and 9; 11 also needs Whittaker asymptotics.
  - 1 is a standalone substitution. 15 is standalone and equals ½B_{(s+N)/2}(2b) by u = w².

## Restatements of Mathlib

None. Mathlib (0df444a) has no Bessel K function. The Beta integral appears only on [0, 1] (`Complex.betaIntegral`, `betaIntegral_eq_Gamma_mul_div`), so statement 12 is a variant of it but not a restatement. Mathlib has `Mathlib/Analysis/MellinInversion.lean`, but no direct Mellin-uniqueness lemma of the shape statement 2 needs.

## 2. Comparison with the port's intent (orchestrator, 2026-10-26)

The intent is the Prove2me statements verbatim under the rename `LanglandsTunnell.*` → `RH.Bessel.*`, with the platform's option lines
and broad imports dropped (dag/plans/2026-10-26_unit6_bessel.md). The auditor's readings match that intent on all 15 and on the bundle:
`besselKernel ν x = 2K_ν(x)` for x > 0 (its derivation agrees with the P2M docstring's claim, which it did not see); the Mellin transform
with its exact strip and the factor 2^{s−1} (statement 7); the recurrences and the modified Bessel ODE (4, 5, 9); the Basset form (1);
the two Beta-type integrals (12, 13); the Rankin–Selberg archimedean factor's entire reciprocal (14); the two Whittaker-pair statements
(10, 11); the standalone Mellin positivity (15). None vacuous, none false, none a Mathlib restatement.

The auditor's three concerns are about proof difficulty, not statement truth: (2) needs Mellin uniqueness that Mathlib does not package;
(11) needs the asymptotic theory at the irregular singular point; (10) carries redundant hypotheses and silently forces c = ±1. All three
are moot for Gate B: the ported solutions of all 15 compile at the default heartbeat budget in the dry run on `node/unit6-bessel-dry`
(61cce7e), so the proofs exist and are kernel-checked at the pin. The redundancy in (10) is inherited from the source statement and is
left as is (a statement is frozen as ported). The junk value `besselKernel ν x = 0` for x ≤ 0 is never used except on a null set (14).

No statement changed after the read-back.
