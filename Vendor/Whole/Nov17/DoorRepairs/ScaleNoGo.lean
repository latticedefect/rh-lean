-- MOVED from intake/raw/plans_2026-11-17/door_repairs/ScaleNoGo.lean@b75b7a677 (whole file, raw).
/-
`RH.ConnesVSQuad.ScaleNoGo` — with a constant prefactor, the whole-plane ground-state doors' convergence hypothesis forces
their scale to zero.
For coefficients that are even in the index, the series transform satisfies `ftl2 ξ z = e^(−iz) · ftl2 ξ (−z)`, term by
term. Read at `z = ±(3/2) i`, where `xiLine` takes the same nonzero value `ξ(2)`, convergence of
`c k · ftOn01 (g k) (σ k · z)` to `xiLine` makes `e^(−(3/2) σ_k)` tend to `1`.
-/
import Vendor.Whole.Nov12.GroundStateDoor
import Theorems.Thm_RH_ConnesVSQuad_ftOn01_eq_ftl2
import Theorems.Thm_RH_Thesis_Reflection_xi_one_sub

namespace RH.ConnesVSQuad.ScaleNoGo

open MeasureTheory Filter Topology RH.ConnesVS Complex

/-- The kernel of the series transform at `−k` is `e^(−iz)` times the kernel at `−z` and `k`:
`hk z (−k) = e^(−iz) · hk (−z) k`. On the Connes–van Suijlekom route: the reflection that ties the transform on `[0, 1]`
at `z` to its value at `−z`. -/
theorem hk_neg (z : ℂ) (k : ℤ) : hk z (-k) = cexp (-(I * z)) * hk (-z) k := by
  unfold hk
  have hD : I * (2 * (Real.pi : ℂ) * (((-k : ℤ) : ℂ)) - z) = -(I * (2 * (Real.pi : ℂ) * (k : ℂ) - -z)) := by
    push_cast; ring
  have hN : -(cexp (-(I * z)) - 1) = cexp (-(I * z)) * (cexp (-(I * -z)) - 1) := by
    have : cexp (-(I * z)) * cexp (-(I * -z)) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
    linear_combination -this
  rw [hD, div_neg, ← neg_div, hN, mul_div_assoc]

/-- For coefficients even in the index, `ftl2 ξ z = e^(−iz) · ftl2 ξ (−z)` at every `z`. On the Connes–van Suijlekom
route: the transform on `[0, 1]` of an even ground state is `e^(−iz/2)` times an even function, not an even function. -/
theorem ftl2_even (ξ : ℤ → ℝ) (hev : ∀ j, ξ (-j) = ξ j) (z : ℂ) :
    ftl2 ξ z = cexp (-(I * z)) * ftl2 ξ (-z) := by
  unfold ftl2
  rw [← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]
  congr 1
  funext k
  simp only [Equiv.neg_apply, hev, hk_neg]
  ring

/-- A nonzero purely imaginary number `i y` is not in `2πℤ`. Used to apply `ftOn01_eq_ftl2` there. -/
theorem imag_ne_two_pi_int {y : ℝ} (hy : y ≠ 0) (m : ℤ) : I * (y : ℂ) ≠ 2 * Real.pi * m := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hy this

/-- `xiLine (i r) = ξ(½ − r)` for real `r`. Places the points where the no-go reads the limit on the real axis of `ξ`. -/
theorem xiLine_at (r : ℝ) : RH.ConnectLeeYang.xiLine (I * r) = RH.Thesis.Xi.xi (1 / 2 - r) := by
  unfold RH.ConnectLeeYang.xiLine
  congr 1
  ring_nf
  simp [Complex.I_sq]
  ring

/-- If the coefficients `ξ k` of `g k` on `(0, 1]` are even in the index, `σ k ≠ 0`, and `c k · ftOn01 (g k) (σ k · z)`
converges locally uniformly to `xiLine` (the convergence hypothesis of the sealed whole-plane ground-state doors
`riemannHypothesis_of_specialQ_ground_states`, `riemannHypothesis_of_weil_ground_states`,
`riemannHypothesis_of_weil_pairing_ground_states` when their prefactor is the constant `c k`), then `σ k → 0`. On the Connes–van Suijlekom route: with a constant
prefactor those doors can be entered only at a scale tending to zero, not at one growing with the level. -/
theorem sigma_tendsto_zero (g : ℕ → ℝ → ℂ) (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Set.Ioc 0 1)))
    (ξ : ℕ → ℤ → ℝ) (hcoef : ∀ k j, fourierCoeffOn zero_lt_one (g k) j = ξ k j)
    (hev : ∀ k j, ξ k (-j) = ξ k j) (c : ℕ → ℂ) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (hconv : TendstoLocallyUniformly (fun k z => c k * ftOn01 (g k) ((σ k : ℂ) * z))
      RH.ConnectLeeYang.xiLine atTop) :
    Tendsto σ atTop (𝓝 0) := by
  have hconv' := tendstoLocallyUniformlyOn_univ.mpr hconv
  set r : ℝ := -3 / 2 with hr
  have hr0 : r ≠ 0 := by rw [hr]; norm_num
  set F : ℕ → ℂ → ℂ := fun k z => c k * ftOn01 (g k) ((σ k : ℂ) * z) with hF
  have hxp : RH.ConnectLeeYang.xiLine (I * r) = RH.Thesis.Xi.xi 2 := by
    rw [xiLine_at]; congr 1; rw [hr]; push_cast; norm_num
  have hxm : RH.ConnectLeeYang.xiLine (-(I * r)) = RH.Thesis.Xi.xi 2 := by
    have : -(I * (r : ℂ)) = I * ((-r : ℝ) : ℂ) := by push_cast; ring
    rw [this, xiLine_at, show (1 : ℂ) / 2 - ((-r : ℝ) : ℂ) = 1 - 2 by rw [hr]; push_cast; norm_num,
      RH.Thesis.Reflection.xi_one_sub]
  have h2 := RH.ConnesVSQuad.GroundLimit.xi_two_ne_zero
  have tp : Tendsto (fun k => F k (I * r)) atTop (𝓝 (RH.Thesis.Xi.xi 2)) :=
    hxp ▸ hconv'.tendsto_at (Set.mem_univ _)
  have tm : Tendsto (fun k => F k (-(I * r))) atTop (𝓝 (RH.Thesis.Xi.xi 2)) :=
    hxm ▸ hconv'.tendsto_at (Set.mem_univ _)
  have hsym : ∀ k, F k (I * r) = cexp (((r * σ k : ℝ)) : ℂ) * F k (-(I * r)) := by
    intro k
    have hy : σ k * r ≠ 0 := mul_ne_zero (hσ k) hr0
    have e1 : (σ k : ℂ) * (I * r) = I * ((σ k * r : ℝ) : ℂ) := by push_cast; try ring
    have e2 : (σ k : ℂ) * (-(I * r)) = I * ((-(σ k * r) : ℝ) : ℂ) := by push_cast; try ring
    simp only [hF]
    rw [e1, e2, RH.ConnesVSQuad.ftOn01_eq_ftl2 (g k) (hg k) (ξ k) (hcoef k) _ (imag_ne_two_pi_int hy),
      RH.ConnesVSQuad.ftOn01_eq_ftl2 (g k) (hg k) (ξ k) (hcoef k) _ (imag_ne_two_pi_int (neg_ne_zero.mpr hy)),
      ftl2_even (ξ k) (hev k) (I * ((σ k * r : ℝ) : ℂ))]
    have e3 : -(I * ((σ k * r : ℝ) : ℂ)) = I * ((-(σ k * r) : ℝ) : ℂ) := by push_cast; try ring
    have e4 : -(I * (I * ((σ k * r : ℝ) : ℂ))) = ((r * σ k : ℝ) : ℂ) := by
      push_cast; ring_nf; simp [Complex.I_sq]; try ring
    rw [e3, e4]; ring
  have hne : ∀ᶠ k in atTop, F k (-(I * r)) ≠ 0 := tm.eventually_ne h2
  have texp : Tendsto (fun k => cexp (((r * σ k : ℝ)) : ℂ)) atTop (𝓝 1) := by
    have := tp.div tm h2
    rw [div_self h2] at this
    refine this.congr' ?_
    filter_upwards [hne] with k hk
    show F k (I * r) / F k (-(I * r)) = _
    rw [hsym k, mul_div_assoc, div_self hk, mul_one]
  have treal : Tendsto (fun k => Real.exp (r * σ k)) atTop (𝓝 1) := by
    have := (Complex.continuous_re.tendsto 1).comp texp
    simp only [Function.comp_def, Complex.exp_ofReal_re, Complex.one_re] at this
    exact this
  have tlog : Tendsto (fun k => r * σ k) atTop (𝓝 0) := by
    have := ((Real.continuousAt_log one_ne_zero).tendsto).comp treal
    simpa [Function.comp_def, Real.log_exp] using this
  have := tlog.const_mul (1 / r)
  simp only [mul_zero] at this
  refine this.congr fun k => ?_
  field_simp

end RH.ConnesVSQuad.ScaleNoGo

#print axioms RH.ConnesVSQuad.ScaleNoGo.hk_neg
#print axioms RH.ConnesVSQuad.ScaleNoGo.ftl2_even
#print axioms RH.ConnesVSQuad.ScaleNoGo.imag_ne_two_pi_int
#print axioms RH.ConnesVSQuad.ScaleNoGo.xiLine_at
#print axioms RH.ConnesVSQuad.ScaleNoGo.sigma_tendsto_zero
