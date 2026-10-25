import RiemannHypothesis.GuinandWeil
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace RiemannHypothesis.GuinandWeil

open MeasureTheory Complex Real
open scoped FourierTransform RealInnerProductSpace
open RiemannHypothesis RiemannHypothesis.ExplicitFormulaWindows RiemannHypothesis.GuinandWeil

/-- **W3 stage 3a — the right-line atom.** Vertical Fourier inversion of the window
transform: recovering the dressed window `g(u)·e^{(σ-½)u}` from the vertical integral of
`mellinWindow` against `e^{-iτu}`.  Convention: Mathlib `𝓕 f w = ∫ v, e^{-2πi⟨v,w⟩} f v`,
so `mellinWindow g (σ+iτ) = 𝓕 h (-τ/2π)` with `h w = g(w) e^{(σ-½)w}`, and the change of
variable `ξ = -τ/2π` produces the `1/(2π)` and the `e^{-iτu}` kernel. -/
theorem mellinWindow_inversion (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ u : ℝ) :
    (1 / (2 * Real.pi)) * ∫ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) *
        Complex.exp (-(τ : ℂ) * (u : ℂ) * Complex.I)
      = (g u : ℂ) * (Real.exp ((σ - 1 / 2) * u) : ℂ) := by
  classical
  set h : ℝ → ℂ := fun w => (g w : ℂ) * Complex.exp (((σ - 1/2 : ℝ) : ℂ) * (w : ℂ)) with hh
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hg_cont : Continuous g := hg.smooth.continuous
  -- compact support of g
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    simp only [Function.mem_support] at hw
    rw [Set.mem_Icc, ← abs_le]
    exact not_lt.mp (fun hlt => hw (hg.support w hlt))
  -- the map identity
  have hmap : ∀ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) = 𝓕 h (-τ / (2 * π)) := by
    intro τ
    rw [Real.fourier_eq']
    unfold mellinWindow
    congr 1
    funext w
    simp only [hh, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    rw [show cexp (↑(-2 * π * (-τ / (2 * π) * w)) * I) * (↑(g w) * cexp (↑(σ - 1 / 2) * ↑w))
          = ↑(g w) * (cexp (↑(-2 * π * (-τ / (2 * π) * w)) * I) * cexp (↑(σ - 1 / 2) * ↑w)) from by
        ring]
    rw [← Complex.exp_add]
    congr 1
    congr 1
    push_cast
    field_simp
    ring
  -- h continuous
  have h_cont : Continuous h := by
    rw [hh]
    exact (Complex.continuous_ofReal.comp hg_cont).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  -- h compact support
  have h_cs : HasCompactSupport h := by
    rw [hh]
    exact (hgcs.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).mul_right
  -- h integrable
  have h_int : Integrable h := h_cont.integrable_of_hasCompactSupport h_cs
  -- 𝓕 h continuous
  have Fh_cont : Continuous (𝓕 h) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h_int
  -- M := mellinWindow along vertical line, continuous
  have M_cont : Continuous (fun τ : ℝ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
    have : (fun τ : ℝ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I))
        = fun τ : ℝ => 𝓕 h (-τ / (2 * π)) := by funext τ; exact hmap τ
    rw [this]
    exact Fh_cont.comp (by fun_prop)
  -- M integrable via decay
  have M_int : Integrable (fun τ : ℝ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
    obtain ⟨C, hC⟩ := mellinWindow_decay x hx g hg σ
    apply Integrable.mono' (g := fun τ : ℝ => C / (1 + τ^2)) ?_ M_cont.aestronglyMeasurable
      (ae_of_all _ hC)
    have : (fun τ : ℝ => C / (1 + τ^2)) = fun τ : ℝ => C * (1 + τ^2)⁻¹ := by
      funext τ; rw [div_eq_mul_inv]
    rw [this]
    exact integrable_inv_one_add_sq.const_mul C
  -- 𝓕 h integrable via comp with linear map
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  have Fh_int : Integrable (𝓕 h) := by
    have key : (𝓕 h) = fun ξ : ℝ => mellinWindow g ((σ : ℂ) + (((-2 * π) * ξ : ℝ) : ℂ) * I) := by
      funext ξ
      rw [hmap ((-2 * π) * ξ)]
      field_simp
    rw [key]
    exact M_int.comp_mul_left'
      (show (-2 * π : ℝ) ≠ 0 from mul_ne_zero (by norm_num) Real.pi_ne_zero)
  -- apply inversion
  have hinv : 𝓕⁻ (𝓕 h) u = h u := h_int.fourierInv_fourier_eq Fh_int h_cont.continuousAt
  -- RHS target equals `h u`
  have hRHS : (g u : ℂ) * (Real.exp ((σ - 1 / 2) * u) : ℂ) = h u := by
    rw [hh]; simp only; rw [Complex.ofReal_exp]; push_cast; ring
  -- pointwise: the `𝓕⁻` integrand at `-τ/(2π)` is exactly the target integrand
  have hGpt : ∀ τ : ℝ,
      Complex.exp ((↑(2 * π * (u * (-τ / (2 * π)))) : ℂ) * Complex.I) • 𝓕 h (-τ / (2 * π))
        = mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)
            * Complex.exp (-(τ : ℂ) * (u : ℂ) * Complex.I) := by
    intro τ
    rw [← hmap τ, smul_eq_mul, mul_comm]
    congr 1
    rw [show (↑(2 * π * (u * (-τ / (2 * π)))) : ℂ) * Complex.I
          = -(τ : ℂ) * (u : ℂ) * Complex.I from by
      rw [show (2 * π * (u * (-τ / (2 * π))) : ℝ) = -(τ * u) from by field_simp]
      push_cast; ring]
  -- `𝓕⁻ (𝓕 h) u` as the vertical integral
  have hFI : 𝓕⁻ (𝓕 h) u
      = ∫ ξ : ℝ, Complex.exp ((↑(2 * π * (u * ξ)) : ℂ) * Complex.I) • 𝓕 h ξ := by
    rw [Real.fourierInv_eq']; simp only [RCLike.inner_apply, conj_trivial]
  -- change of variables `ξ = -τ/(2π)`
  have hcov : (∫ ξ : ℝ, Complex.exp ((↑(2 * π * (u * ξ)) : ℂ) * Complex.I) • 𝓕 h ξ)
      = (2 * π)⁻¹ • ∫ τ : ℝ,
          Complex.exp ((↑(2 * π * (u * (-τ / (2 * π)))) : ℂ) * Complex.I) • 𝓕 h (-τ / (2 * π)) := by
    have key := MeasureTheory.Measure.integral_comp_mul_left
      (fun ξ : ℝ => Complex.exp ((↑(2 * π * (u * ξ)) : ℂ) * Complex.I) • 𝓕 h ξ) (-1 / (2 * π))
    have he : (fun x => (fun ξ : ℝ =>
          Complex.exp ((↑(2 * π * (u * ξ)) : ℂ) * Complex.I) • 𝓕 h ξ) ((-1 / (2 * π)) * x))
        = fun τ : ℝ =>
          Complex.exp ((↑(2 * π * (u * (-τ / (2 * π)))) : ℂ) * Complex.I) • 𝓕 h (-τ / (2 * π)) := by
      funext τ; simp only; rw [show ((-1 / (2 * π)) * τ : ℝ) = -τ / (2 * π) from by ring]
    rw [he] at key
    have hval : ((-1 / (2 * π))⁻¹) = -(2 * π) := by field_simp
    rw [hval, abs_neg, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)] at key
    rw [key, smul_smul, inv_mul_cancel₀ h2pi, one_smul]
  -- combine into `𝓕⁻ (𝓕 h) u = (2π)⁻¹ • (target integral)`
  have hpt2 : (∫ τ : ℝ,
        Complex.exp ((↑(2 * π * (u * (-τ / (2 * π)))) : ℂ) * Complex.I) • 𝓕 h (-τ / (2 * π)))
      = ∫ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)
          * Complex.exp (-(τ : ℂ) * (u : ℂ) * Complex.I) := by
    apply MeasureTheory.integral_congr_ae; filter_upwards with τ; exact hGpt τ
  have hmain : 𝓕⁻ (𝓕 h) u = (2 * π)⁻¹ • ∫ τ : ℝ,
      mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)
        * Complex.exp (-(τ : ℂ) * (u : ℂ) * Complex.I) := by
    rw [hFI, hcov, hpt2]
  -- final scalar bookkeeping
  rw [hRHS, ← hinv, hmain, Complex.real_smul]
  push_cast
  ring


end RiemannHypothesis.GuinandWeil