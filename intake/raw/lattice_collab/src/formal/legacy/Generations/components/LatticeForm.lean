import Mathlib

/-!
# The de Branges function in lattice form

`E_c = ξ' + cξ` is the de Branges function of the counting carry: its zeros right of the line are exactly the
points where the wall is violated to depth `c` (`Re (ξ'/ξ) = -c`), and the clock synchronization theorem needs it
zero-free there. This file writes it in the language of the integers.

* `lens s = Γℝ'(s)/Γℝ(s) + 1/s + 1/(s - 1)`: the archimedean lens (`Re lens ≈ ½ log(t/2π)`).
* **`deBranges_zeta_form`**: for `Re s > 0`, `s ≠ 1`,
  `ξ'(s) + c ξ(s) = s(s-1)Γℝ(s) · ((c + lens s) ζ(s) + ζ'(s))`.
* **`deBranges_lattice_form`**: for `Re s > 1`,
  `(c + lens s) ζ(s) + ζ'(s) = (c + lens s) Σ n^{-s} - Σ (log n) n^{-s}`: a lattice sum whose `n`-th coefficient is
  `c + lens s - log n`. Each integer is weighted by its distance in `log` from the lens level `c + lens s`.

Reading [not formalized here]: since `lens s ≈ log √(t/2π)`, the weight is `≈ log(X/n)` with `X = e^c √(t/2π)`.
In the strip, by Euler–Maclaurin, `(log X)ζ + ζ'` is the Riesz-smoothed lattice sum `Σ_{n ≤ X} log(X/n) n^{-s}`
minus `X^{1-s}/(1-s)²`, up to `O(X^{-σ})`, as soon as `X ≥ t/2π`. So the last inequality reads: the Riesz-smoothed
lattice sum at the lens length has no zeros right of the critical line.
-/

open Complex Real Filter Topology ArithmeticFunction LSeries

namespace Generations

/-- The archimedean lens `L(s) = Γℝ'/Γℝ + 1/s + 1/(s - 1)`. -/
noncomputable def lens (s : ℂ) : ℂ := deriv Gammaℝ s / Gammaℝ s + 1 / s + 1 / (s - 1)

/-- **The de Branges function in ζ-form.** -/
theorem deBranges_zeta_form (c : ℂ) {s : ℂ} (h0 : 0 < s.re) (h1 : s ≠ 1) :
    deriv riemannXi s + c * riemannXi s =
      s * (s - 1) * Gammaℝ s * ((c + lens s) * riemannZeta s + deriv riemannZeta s) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos h0
  have hU : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have hev : riemannXi =ᶠ[𝓝 s] fun z => z * (z - 1) * Gammaℝ z * riemannZeta z := by
    filter_upwards [hU.mem_nhds ⟨h0, h1⟩] with z hz
    exact riemannXi_eq_strip hz.1 hz.2
  have hGd := (loop_analyticAt_Gammaℝ h0).differentiableAt
  have hZd := (loop_analyticAt_zeta h1).differentiableAt
  have hd : HasDerivAt (fun z => z * (z - 1) * Gammaℝ z * riemannZeta z)
      ((1 * (s - 1) + s * 1) * Gammaℝ s * riemannZeta s + s * (s - 1) * deriv Gammaℝ s * riemannZeta s
        + s * (s - 1) * Gammaℝ s * deriv riemannZeta s) s := by
    have := (((hasDerivAt_id' s).fun_mul ((hasDerivAt_id' s).sub_const 1)).fun_mul hGd.hasDerivAt).fun_mul
      hZd.hasDerivAt
    convert this using 1
    ring
  rw [hev.deriv_eq, hd.deriv, riemannXi_eq_strip h0 h1, lens]
  field_simp
  ring

/-- **The de Branges function in lattice form** (absolute convergence, `Re s > 1`). -/
theorem deBranges_lattice_form (c : ℂ) {s : ℂ} (hs : 1 < s.re) :
    (c + lens s) * riemannZeta s + deriv riemannZeta s =
      (c + lens s) * LSeries (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) s
        - LSeries (logMul (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ))) s := by
  have hζ : LSeries (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) s = riemannZeta s :=
    ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs
  have hev : LSeries (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) =ᶠ[𝓝 s] riemannZeta := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz
  have habs : abscissaOfAbsConv (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) < s.re := by
    rw [ArithmeticFunction.abscissaOfAbsConv_zeta]
    exact_mod_cast hs
  have hderiv :
      deriv riemannZeta s = -LSeries (logMul (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ))) s := by
    rw [← hev.deriv_eq]
    exact LSeries_deriv habs
  rw [hζ, hderiv]
  ring

end Generations
