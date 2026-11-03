-- VENDORED from intake/raw/plans_2026-11-02/berrykeating/BerryKeating.lean@a5dbafdd (whole file; commit a5dbafdd, Berry-Keating on the throat: the generator, the Mellin spectrum, the semiclassical count): the module laid out at Gate A as Plans.Nov02.BerryKeating, minus the
-- declarations frozen in ['Def_RH_BerryKeating'], namespaces {'RH.Plans.BerryKeating': 'RH.BerryKeating', 'RH.Plans.LaxMilgram': 'RH.LaxMilgram', 'RH.Plans.LPMargin': 'RH.LPMargin'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit30. Do not edit; regenerate.
import Mathlib
import Vendor.Nov01.Throat
import Definitions.Def_RH_BerryKeating

/-!
# Berry–Keating: `H = ½(xp + px)` on the throat (2026-11-02)
Tom: "okay let's pick up on berry keating we should have more to formalize here".

The sealed throat (unit 25, `Vendor/Nov01/Throat.lean`) has the dilation flow `(U_x f)(u) = e^{x/2} f(eˣu)`, its group law,
its unitarity and Lemma A. This file adds the Berry–Keating layer on top of it, Mathlib only, pure trio:

* `hasDerivAt_dilate_vendored`: `d/dx U_x f = U_x (A f)` with `A f = u f′ + f/2`, so `H = −iA = ½(xp + px)` GENERATES the throat flow;
* `bk_skew_vendored`: `⟨A f, g⟩ = −⟨f, A g⟩` on `C¹` compactly supported functions, i.e. `H` is symmetric;
* `mellin_dilate_vendored`: the Mellin transform diagonalises the flow, `𝓜(U_x f)(s) = e^{x(½ − s)} 𝓜f(s)`;
  `eigen_unitary_iff_vendored`: the multiplier has modulus one for every `x` EXACTLY on `Re s = ½`
  (the critical line is the real spectrum of `H`, eigenvalue `E = Im s`);
* `mellin_gaussian_vendored`, `mellin_xi_vendored`: the throat's ground state has Mellin spectrum `2^{1/4} Γℝ(s)/2`, the archimedean factor;
* `tsum_mellin_xi_periodized_vendored`: summing the dilated ground states over the integers, `∑ₙ 𝓜(ξ(n·))(s) = 2^{1/4}/2 · Λ(s)`
  for `Re s > 1` — the completed zeta is the Mellin spectrum of the ground state seen by the lattice `ℤ`;
* `bk_area_vendored`, `bk_count_vendored`, `bk_density_vendored`: the Berry–Keating semiclassical count. The phase-space region
  `{x ≥ ℓ, p ≥ ℓ′, xp ≤ E}` has area `E log(E/ℓℓ′) − E + ℓℓ′`; with `ℓℓ′ = 2π` (one Planck cell) the state count is
  `(E/2π)(log(E/2π) − 1) + 1`, density `log(E/2π)/2π`, the smooth Riemann–von Mangoldt term.

Not here (what is still missing): the Berry–Keating boundary condition that would make the spectrum discrete and equal to the
zeros (the open problem; with it, `RH` follows from the existing Hilbert–Pólya lemma
`intake/processed/plans_2026-10-29/closing_shot/S03_Operator.lean`); the analytic continuation of the periodized sum into the
strip (Mathlib has it via the theta kernel, not linked here); the match `archKernel/2π ~ log(τ/2π)/2π` with
`counting/Counting.lean` (needs complex Stirling for digamma, not at the pin); Mellin–Plancherel, which would give the
throat's spectral side `1/√cosh x ↔ |Γℝ(½ + it)|²`.
-/

namespace RH.BerryKeating

open Real MeasureTheory RH.Thesis.Throat




/-- `H` generates the throat flow: `d/dx (U_x f)(u) = (U_x (A f))(u)`. -/
theorem hasDerivAt_dilate_vendored {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x u : ℝ) :
    HasDerivAt (fun y => dilate y f u) (dilate x (bk f) u) x := by
  have h1 : HasDerivAt (fun y => exp (y / 2)) (exp (x / 2) * (1 / 2)) x :=
    ((hasDerivAt_id x).div_const 2).exp
  have h2 : HasDerivAt (fun y => f (exp y * u)) (deriv f (exp x * u) * (exp x * u)) x :=
    (hf (exp x * u)).hasDerivAt.comp x ((Real.hasDerivAt_exp x).mul_const u)
  exact (h1.mul h2).congr_deriv (by simp only [dilate, bk]; ring)

/-- The Mellin transform diagonalises the dilation flow: `𝓜(U_x f)(s) = e^{x(½ − s)} 𝓜f(s)`. -/
theorem mellin_dilate_vendored (x : ℝ) (f : ℝ → ℝ) (s : ℂ) :
    mellin (fun u => ((dilate x f u : ℝ) : ℂ)) s =
      Complex.exp (x * (1 / 2 - s)) * mellin (fun u => ((f u : ℝ) : ℂ)) s := by
  have h1 : (fun u => ((dilate x f u : ℝ) : ℂ)) =
      fun u => ((exp (x / 2) : ℝ) : ℂ) • (fun t => ((f t : ℝ) : ℂ)) (exp x * u) := by
    funext u; simp [dilate]
  have hc : ((exp x : ℝ) : ℂ) ^ (-s) = Complex.exp (x * -s) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (exp_pos x).ne'),
      ← Complex.ofReal_log (exp_pos x).le, Real.log_exp]
  rw [h1, mellin_const_smul, mellin_comp_mul_left (fun t => ((f t : ℝ) : ℂ)) s (exp_pos x), hc, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- `|e^{x(½ − s)}| = e^{x(½ − Re s)}`. -/
theorem norm_exp_eigen_vendored (x : ℝ) (s : ℂ) :
    ‖Complex.exp (x * (1 / 2 - s))‖ = Real.exp (x * (1 / 2 - s.re)) := by
  rw [Complex.norm_exp]; congr 1; simp

/-- The Mellin multiplier of the flow is unitary for every `x` exactly on the critical line. -/
theorem eigen_unitary_iff_vendored (s : ℂ) :
    (∀ x : ℝ, ‖Complex.exp (x * (1 / 2 - s))‖ = 1) ↔ s.re = 1 / 2 := by
  constructor
  · intro h
    have := h 1
    rw [norm_exp_eigen_vendored, Real.exp_eq_one_iff] at this
    linarith
  · intro h x
    rw [norm_exp_eigen_vendored, h]; simp

/-- `∫₀^∞ e^{−πu²} u^{s−1} du = Γℝ(s)/2`. -/
theorem mellin_gaussian_vendored {s : ℂ} (hs : 0 < s.re) :
    mellin (fun u : ℝ => ((exp (-π * u ^ 2) : ℝ) : ℂ)) s = Complex.Gammaℝ s / 2 := by
  have h1 : (fun u : ℝ => ((exp (-π * u ^ 2) : ℝ) : ℂ)) =
      fun u => (fun t : ℝ => ((exp (-π * t) : ℝ) : ℂ)) (u ^ (2 : ℝ)) := by
    funext u; simp
  have hs2 : 0 < (s / 2).re := by simpa using hs
  have h2 : mellin (fun t : ℝ => ((exp (-π * t) : ℝ) : ℂ)) (s / 2) =
      (1 / (π : ℂ)) ^ (s / 2) * Complex.Gamma (s / 2) := by
    rw [← Complex.integral_cpow_mul_exp_neg_mul_Ioi hs2 pi_pos]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp [smul_eq_mul, Complex.ofReal_exp]
  have h3 : (1 / (π : ℂ)) ^ (s / 2) = (π : ℂ) ^ (-s / 2) := by
    rw [one_div, Complex.inv_cpow _ _ (by simp [Complex.arg_ofReal_of_nonneg pi_pos.le, pi_pos.ne]),
      ← Complex.cpow_neg, neg_div]
  rw [h1, mellin_comp_rpow (fun t : ℝ => ((exp (-π * t) : ℝ) : ℂ)) s 2,
    show (s / ((2 : ℝ) : ℂ)) = s / 2 by push_cast; rfl, h2, h3, Complex.Gammaℝ_def]
  simp; ring

/-- The throat's ground state `ξ` has Mellin spectrum `2^{1/4} Γℝ(s)/2`. -/
theorem mellin_xi_vendored {s : ℂ} (hs : 0 < s.re) :
    mellin (fun u => ((xi u : ℝ) : ℂ)) s = ((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Complex.Gammaℝ s / 2) := by
  have h : (fun u => ((xi u : ℝ) : ℂ)) =
      fun u => ((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) • ((exp (-π * u ^ 2) : ℝ) : ℂ) := by
    funext u; simp [xi]
  rw [h, mellin_const_smul, mellin_gaussian_vendored hs, smul_eq_mul]

/-- The ground state dilated by every positive integer: `∑ₙ 𝓜(ξ(n·))(s) = 2^{1/4}/2 · Λ(s)` for `Re s > 1`. -/
theorem tsum_mellin_xi_periodized_vendored {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, mellin (fun u => ((xi (((n : ℝ) + 1) * u) : ℝ) : ℂ)) s =
      ((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) / 2 * completedRiemannZeta s := by
  have hs0 : 0 < s.re := by linarith
  have hterm : ∀ n : ℕ, mellin (fun u => ((xi (((n : ℝ) + 1) * u) : ℝ) : ℂ)) s =
      1 / ((n : ℂ) + 1) ^ s * mellin (fun u => ((xi u : ℝ) : ℂ)) s := by
    intro n
    rw [mellin_comp_mul_left (fun t => ((xi t : ℝ) : ℂ)) s (by positivity : (0 : ℝ) < n + 1),
      smul_eq_mul, Complex.cpow_neg, one_div]
    push_cast; rfl
  simp_rw [hterm]
  rw [tsum_mul_right, ← zeta_eq_tsum_one_div_nat_add_one_cpow hs, mellin_xi_vendored hs0,
    riemannZeta_def_of_ne_zero (by rintro rfl; simp at hs; linarith)]
  field_simp [Complex.Gammaℝ_ne_zero_of_re_pos hs0]

/-- Area of the Berry–Keating phase-space region `{x ≥ ℓ, p ≥ ℓ′, xp ≤ E}`. -/
theorem bk_area_vendored {l l' E : ℝ} (hl : 0 < l) (hl' : 0 < l') (hE : 0 < E) :
    ∫ x in l..E / l', (E / x - l') = E * log (E / (l * l')) - E + l * l' := by
  have hb : 0 < E / l' := div_pos hE hl'
  have hint : IntervalIntegrable (fun x : ℝ => E / x) volume l (E / l') := by
    refine (ContinuousOn.div continuousOn_const continuousOn_id ?_).intervalIntegrable
    intro x hx
    have : 0 < x := by
      rcases Set.mem_uIcc.mp hx with h | h <;> linarith [h.1]
    exact this.ne'
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const, intervalIntegral.integral_const]
  rw [show (∫ x in l..E / l', E / x) = E * ∫ x in l..E / l', x⁻¹ by
    rw [← intervalIntegral.integral_const_mul]; rfl]
  rw [integral_inv_of_pos hl hb, smul_eq_mul]
  rw [show E / l' / l = E / (l * l') by field_simp]
  field_simp
  ring

/-- With `ℓ = 1`, `ℓ′ = 2π` (one Planck cell `ℓℓ′ = 2π`), the semiclassical count `(E/2π)(log(E/2π) − 1) + 1`. -/
theorem bk_count_vendored {E : ℝ} (hE : 0 < E) :
    (∫ x in (1 : ℝ)..E / (2 * π), (E / x - 2 * π)) / (2 * π) =
      E / (2 * π) * (log (E / (2 * π)) - 1) + 1 := by
  rw [bk_area_vendored one_pos (by positivity) hE]
  field_simp

/-- The Berry–Keating density of states `log(E/2π)/2π`. -/
theorem bk_density_vendored (E : ℝ) (hE : 0 < E) :
    HasDerivAt (fun E => E / (2 * π) * (log (E / (2 * π)) - 1) + 1)
      (log (E / (2 * π)) / (2 * π)) E := by
  have hE' : E / (2 * π) ≠ 0 := by positivity
  have h := (((hasDerivAt_id E).div_const (2 * π)).mul
    ((((hasDerivAt_id E).div_const (2 * π)).log hE').sub_const 1)).add_const 1
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- `A` is skew, so `H = −iA` is symmetric: `⟨A f, g⟩ = −⟨f, A g⟩` for `C¹` compactly supported `f`, `g`. -/
theorem bk_skew_vendored {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    ∫ u, bk f u * g u = -∫ u, f u * bk g u := by
  have hf1 : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hg1 : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hg' : Continuous (deriv g) := hg.continuous_deriv le_rfl
  set v : ℝ → ℝ := fun u => u * g u
  have hvd : ∀ u, HasDerivAt v (g u + u * deriv g u) u := fun u => by
    have h := (hasDerivAt_id' u).mul (hg1 u).hasDerivAt
    simp only [one_mul] at h
    exact h
  have hvc : HasCompactSupport v := hgc.mul_left
  have i1 : Integrable (fun u => u * deriv f u * g u) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact hgc.mul_left
  have i2 : Integrable (fun u => f u * g u) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hgc.mul_left
  have i3 : Integrable (fun u => f u * (u * deriv g u)) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hfc.mul_right
  have ibp : ∫ u, v u * deriv f u = -∫ u, (g u + u * deriv g u) * f u :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (fun u _ => hvd u)
      (fun u _ => (hf1 u).hasDerivAt)
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) hvc.mul_right)
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) hfc.mul_left)
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) hvc.mul_right)
  have e1 : ∫ u, bk f u * g u = ∫ u, v u * deriv f u + (1 / 2) * (f u * g u) := by
    congr 1; funext u; simp only [bk, v]; ring
  have e2 : ∫ u, f u * bk g u = ∫ u, f u * (u * deriv g u) + (1 / 2) * (f u * g u) := by
    congr 1; funext u; simp only [bk]; ring
  have e3 : ∫ u, (g u + u * deriv g u) * f u = ∫ u, f u * g u + f u * (u * deriv g u) := by
    congr 1; funext u; ring
  have iv : Integrable (fun u => v u * deriv f u) := by
    refine i1.congr (Filter.Eventually.of_forall fun u => ?_); simp only [v]; ring
  rw [e1, e2, integral_add iv (i2.const_mul _), integral_add i3 (i2.const_mul _), ibp, e3,
    integral_add i2 i3, integral_const_mul]
  ring

end RH.BerryKeating
