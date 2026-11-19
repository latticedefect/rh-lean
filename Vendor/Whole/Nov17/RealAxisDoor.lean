-- VENDORED from intake/raw/plans_2026-11-17/real_axis_door/RealAxisDoor.lean@c44ec74e4 (whole file, sealed as it is; source sha256 910c031536999fa97bfb914ed6053a76c1c3fc59b202691c45ca1ad6ddd2a67b): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
The ground-state door of the Connes–van Suijlekom route with every analytic input on the real axis.

The sealed Vitali door `RH.VitaliLeeYang.riemannHypothesis_of_zeroFree_limit_vitali` asks for a local bound at every point
of `Re s > ½` (`hbd`) and convergence on a real segment (`hseg`). Here the bound is taken on real intervals only: a family
whose norm at `s` is at most its norm at `Re s` is locally bounded on the half plane as soon as it is bounded on real
intervals. The transform of a ground state that is a non-negative function has that property, and so do the prefactors
`const`, `exp(α (s − ½))` and `exp(β (s − ½)²)` with `β ≥ 0`.
-/
import Vendor.Whole.Nov12.GroundStateDoor
import Theorems.Thm_RH_VitaliLeeYang_riemannHypothesis_of_zeroFree_limit_vitali
import Theorems.Thm_RH_VitaliLeeYang_tendstoLocallyUniformlyOn_of_segment
import Theorems.Thm_RH_Hurwitz_hurwitz_ne_zero
import Theorems.Thm_RH_Shot_riemannZeta_ne_zero_of_real
import Theorems.Thm_RH_FoldOrbits_rh_iff_strip
import Theorems.Thm_RH_Thesis_Reflection_xi_one_sub

/-!
# The ground-state door with its analytic inputs on the real axis

The Vitali door `RH.VitaliLeeYang.riemannHypothesis_of_zeroFree_limit_vitali` asks for a local bound at every point of
`Re s > ½` and for convergence on a real segment. A family whose norm at `s` is at most its norm at the real point
`Re s` is locally bounded on the half plane as soon as it is bounded on real intervals (`hbd_of_real_axis`). The
transform on `[0, 1]` of a non-negative function has that property (`norm_ftOn01_le_re`), and so do the prefactors
`exp(α (s − ½))` and `exp(β (s − ½)²)` with `β ≥ 0` (`norm_expLin_le_re`, `norm_gauss_le_re`).

The doors of the Connes–van Suijlekom route here take ground states of the Weil kernel `qWeil (x k)` at levels
`x k > 1`, with a gap above the ground state (`H2`), even unit trial vectors close to it (`H3`) and non-negative
ground states (`hpos`):
* `riemannHypothesis_of_weil_ground_states_real_axis`, with a prefactor and convergence to `L` on one real segment;
* `riemannHypothesis_of_weil_ground_states_real_axis_envelope`, with the limit `E · ξ`;
* `riemannHypothesis_of_weil_ground_states_real_points`, with the pinned prefactor `C_k e^{α_k (s − ½)}` and bounds at
  single real points, through the exponential moments `realMoment` (`realMoment_le_endpoints`);
* `riemannHypothesis_of_weil_ground_states_two_points`, on the half strip `½ < Re s < 1`, with bounds at the two real
  points `t = ½` and `t = 1` and convergence to `ξ` on one real segment, through
  `RH.VitaliLeeYang.tendstoLocallyUniformlyOn_of_segment` and `RH.Hurwitz.hurwitz_ne_zero`.
-/

namespace RH.ConnesVSQuad.GroundLimit

open MeasureTheory Filter Topology Metric Set Matrix RH.ConnesVS
open scoped ArithmeticFunction ComplexOrder

/-- A family on `Re s > ½` whose norm at `s` is at most its norm at the real point `Re s`, and which is eventually
bounded on every real interval `[a, b]` with `½ < a`, is eventually bounded on a ball around every point of the half
plane. On the Connes–van Suijlekom route: the local bounds of the Vitali door, from the real axis. -/
theorem hbd_of_real_axis (F : ℕ → ℂ → ℂ)
    (hmaj : ∀ k (s : ℂ), 1 / 2 < s.re → ‖F k s‖ ≤ ‖F k (s.re : ℂ)‖)
    (hbdR : ∀ a b : ℝ, 1 / 2 < a → a ≤ b → ∃ C : ℝ, ∀ᶠ k in atTop, ∀ t ∈ Icc a b, ‖F k (t : ℂ)‖ ≤ C) :
    ∀ x ∈ {s : ℂ | 1 / 2 < s.re}, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r, ‖F k z‖ ≤ C := by
  intro x hx
  have hx' : 1 / 2 < x.re := hx
  have hr0 : 0 < (x.re - 1 / 2) / 2 := by linarith
  obtain ⟨C, hC⟩ := hbdR (x.re - (x.re - 1 / 2) / 2) (x.re + (x.re - 1 / 2) / 2) (by linarith) (by linarith)
  refine ⟨(x.re - 1 / 2) / 2, hr0, C, hC.mono fun k hk z hz => ?_⟩
  have hre : |z.re - x.re| < (x.re - 1 / 2) / 2 := by
    have h1 := Complex.abs_re_le_norm (z - x)
    rw [Complex.sub_re] at h1
    rw [mem_ball, dist_eq_norm] at hz
    exact lt_of_le_of_lt h1 hz
  have h2 := abs_lt.mp hre
  have hzre : 1 / 2 < z.re := by linarith [h2.1]
  exact (hmaj k z hzre).trans (hk z.re ⟨by linarith [h2.1], by linarith [h2.2]⟩)

/-- Let `F k` be differentiable and without zeros on `Re s > ½`, with norm at `s` at most the norm at `Re s`,
eventually bounded on real intervals `[a, b]` with `½ < a`, and converging at every point of a real segment `(u, v)`,
`½ < u`, to `L`, analytic on `Re s > ½` with `L 2 ≠ 0` and vanishing at the zeros of `ζ` there other than `s = 1`.
Then Mathlib's `RiemannHypothesis` holds. On the Connes–van Suijlekom route: the Vitali door
`RH.VitaliLeeYang.riemannHypothesis_of_zeroFree_limit_vitali` with both of its analytic inputs on the real axis. -/
theorem riemannHypothesis_of_zeroFree_limit_real_axis (L : ℂ → ℂ)
    (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (F : ℕ → ℂ → ℂ) (hF : ∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re})
    (hFne : ∀ k, ∀ s : ℂ, 1 / 2 < s.re → F k s ≠ 0)
    (hmaj : ∀ k (s : ℂ), 1 / 2 < s.re → ‖F k s‖ ≤ ‖F k (s.re : ℂ)‖)
    (hbdR : ∀ a b : ℝ, 1 / 2 < a → a ≤ b → ∃ C : ℝ, ∀ᶠ k in atTop, ∀ t ∈ Icc a b, ‖F k (t : ℂ)‖ ≤ C)
    {u v : ℝ} (hu : 1 / 2 < u) (huv : u < v)
    (hseg : ∀ t ∈ Ioo u v, Tendsto (fun k => F k t) atTop (𝓝 (L t))) :
    _root_.RiemannHypothesis :=
  RH.VitaliLeeYang.riemannHypothesis_of_zeroFree_limit_vitali L hL hL2 hLζ F hF hFne
    (hbd_of_real_axis F hmaj hbdR) hu huv hseg

/-- In the variable `s` the transform on `[0, 1]` is a Laplace transform: `ĝ(σ · (−i (s − ½))) = ∫₀¹ g(t) e^{−σ (s −
½) t} dt`. On the Connes–van Suijlekom route: the form in which the ground state's transform is bounded by its real
values. -/
theorem ftOn01_laplace (g : ℝ → ℂ) (σ : ℝ) (s : ℂ) :
    ftOn01 g ((σ : ℂ) * (-Complex.I * (s - 1 / 2))) =
      ∫ t in (0 : ℝ)..1, g t * Complex.exp (-((σ : ℂ) * (s - 1 / 2) * (t : ℂ))) := by
  unfold ftOn01
  refine intervalIntegral.integral_congr fun t _ => ?_
  have e : Complex.I * ((σ : ℂ) * (-Complex.I * (s - 1 / 2))) * (t : ℂ) = (σ : ℂ) * (s - 1 / 2) * (t : ℂ) := by
    have h : Complex.I * ((σ : ℂ) * (-Complex.I * (s - 1 / 2))) * (t : ℂ)
        = -(Complex.I * Complex.I) * ((σ : ℂ) * (s - 1 / 2) * (t : ℂ)) := by ring
    rw [h, Complex.I_mul_I]; ring
  simp only [e]

/-- If `g t` is a non-negative real for `t ∈ (0, 1]`, the norm of `ĝ(σ · (−i (s − ½)))` is at most its norm at the
real point `Re s`. On the Connes–van Suijlekom route: the ground state's transform is controlled at every height by
its real values. -/
theorem norm_ftOn01_le_re {g : ℝ → ℂ}
    (hpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, g t = ((‖g t‖ : ℝ) : ℂ)) (σ : ℝ) (s : ℂ) :
    ‖ftOn01 g ((σ : ℂ) * (-Complex.I * (s - 1 / 2)))‖ ≤
      ‖ftOn01 g ((σ : ℂ) * (-Complex.I * ((s.re : ℂ) - 1 / 2)))‖ := by
  rw [ftOn01_laplace, ftOn01_laplace]
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  -- the real integrand
  set f : ℝ → ℝ := fun t => ‖g t‖ * Real.exp (-(σ * (s.re - 1 / 2) * t)) with hf
  have hnorm : ∀ t : ℝ, ‖g t * Complex.exp (-((σ : ℂ) * (s - 1 / 2) * (t : ℂ)))‖ = f t := by
    intro t
    rw [norm_mul, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re, Complex.sub_re]
  have hreal : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      g t * Complex.exp (-((σ : ℂ) * ((s.re : ℂ) - 1 / 2) * (t : ℂ))) = ((f t : ℝ) : ℂ) := by
    intro t ht
    rw [hf]
    simp only
    rw [Complex.ofReal_mul, ← hpos t ht, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  have hL : ‖∫ t in (0 : ℝ)..1, g t * Complex.exp (-((σ : ℂ) * (s - 1 / 2) * (t : ℂ)))‖ ≤ ∫ t in (0 : ℝ)..1, f t := by
    refine (intervalIntegral.norm_integral_le_integral_norm h01).trans (le_of_eq ?_)
    exact intervalIntegral.integral_congr fun t _ => hnorm t
  have hR : (∫ t in (0 : ℝ)..1, g t * Complex.exp (-((σ : ℂ) * ((s.re : ℂ) - 1 / 2) * (t : ℂ))))
      = ((∫ t in (0 : ℝ)..1, f t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_of_le h01, intervalIntegral.integral_of_le h01]
    exact setIntegral_congr_fun measurableSet_Ioc hreal
  rw [hR, Complex.norm_real, Real.norm_eq_abs]
  exact hL.trans (le_abs_self _)

/-- For `β ≥ 0` the Gaussian prefactor `exp(β (s − ½)²)` has norm at `s` at most its norm at `Re s`. On the Connes–van
Suijlekom route: an admissible prefactor of the real-axis door. -/
theorem norm_gauss_le_re {β : ℝ} (hβ : 0 ≤ β) (s : ℂ) :
    ‖Complex.exp ((β : ℂ) * (s - 1 / 2) ^ 2)‖ ≤ ‖Complex.exp ((β : ℂ) * (((s.re : ℝ) : ℂ) - 1 / 2) ^ 2)‖ := by
  rw [Complex.norm_exp, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have e1 : ((β : ℂ) * (s - 1 / 2) ^ 2).re = β * ((s.re - 1 / 2) ^ 2 - s.im ^ 2) := by
    simp [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im]
  have e2 : ((β : ℂ) * (((s.re : ℝ) : ℂ) - 1 / 2) ^ 2).re = β * (s.re - 1 / 2) ^ 2 := by
    simp [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im]
  rw [e1, e2]
  nlinarith [mul_nonneg hβ (sq_nonneg s.im)]

/-- For real `α` the exponential prefactor `exp(α (s − ½))` has norm at `s` at most its norm at `Re s`. On the
Connes–van Suijlekom route: an admissible prefactor of the real-axis door. -/
theorem norm_expLin_le_re (α : ℝ) (s : ℂ) :
    ‖Complex.exp ((α : ℂ) * (s - 1 / 2))‖ ≤ ‖Complex.exp ((α : ℂ) * (((s.re : ℝ) : ℂ) - 1 / 2))‖ := by
  rw [Complex.norm_exp, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp [Complex.mul_re, Complex.sub_re]

/-- Mathlib's `RiemannHypothesis` follows from levels `x k > 1` with a gap `δ k > 0` above the ground state of the
Weil kernel (`H2`) and even unit trial vectors close to it (`H3`), with ground states `g k` that are non-negative
functions on `(0, 1]` with Fourier coefficients `ξ k`, and a prefactor `c k`, differentiable and without zeros on `Re
s > ½` with norm at `s` at most its norm at `Re s`, provided the functions `c k t · ĝ_k(σ_k · (−i (t − ½)))` are
eventually bounded on every real interval `[a, b]`, `½ < a`, and converge at every real `t` of one segment `(u, v)`,
`½ < u`, to `L`, analytic with `L 2 ≠ 0` and vanishing at every zero of `ζ` in `Re s > ½` other than `s = 1`. On the
Connes–van Suijlekom route: the ground states' transforms as approximants, with the convergence asked on the real axis
only. -/
theorem riemannHypothesis_of_weil_ground_states_real_axis (x : ℕ → ℝ) (hx : ∀ k, 1 < x k) (δ : ℕ → ℝ)
    (hδ : ∀ k, 0 < δ k) (g : ℕ → ℝ → ℂ) (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Set.Ioc 0 1)))
    (ξ : ℕ → ℤ → ℝ) (hcoef : ∀ k j, fourierCoeffOn zero_lt_one (g k) j = ξ k j)
    (H2 : ∀ k (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ k i.1) = 0 →
      (lamStar (x k) + δ k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (qWeil (x k)) N *ᵥ v)
    (H3 : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ k j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (qWeil (x k)) N *ᵥ u < lamStar (x k) + ε)
    (hev : ∀ k j, ξ k (-j) = ξ k j)
    (hpos : ∀ k, ∀ t ∈ Set.Ioc (0 : ℝ) 1, g k t = ((‖g k t‖ : ℝ) : ℂ))
    (c : ℕ → ℂ → ℂ) (hcd : ∀ k, DifferentiableOn ℂ (c k) {s : ℂ | 1 / 2 < s.re})
    (hc : ∀ k s, 1 / 2 < s.re → c k s ≠ 0)
    (hcmaj : ∀ k (s : ℂ), 1 / 2 < s.re → ‖c k s‖ ≤ ‖c k (s.re : ℂ)‖)
    (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (hbdR : ∀ a b : ℝ, 1 / 2 < a → a ≤ b → ∃ C : ℝ, ∀ᶠ k in atTop, ∀ t ∈ Icc a b,
      ‖c k (t : ℂ) * ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * ((t : ℂ) - 1 / 2)))‖ ≤ C)
    {u v : ℝ} (hu : 1 / 2 < u) (huv : u < v)
    (hseg : ∀ t ∈ Ioo u v, Tendsto
      (fun k => c k (t : ℂ) * ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * ((t : ℂ) - 1 / 2)))) atTop (𝓝 (L t))) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_zeroFree_limit_real_axis L hL hL2 hLζ
    (fun k s => c k s * ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * (s - 1 / 2)))) (fun k => ?_) (fun k s hs => ?_)
    (fun k s hs => ?_) hbdR hu huv hseg
  · exact (hcd k).mul (((RH.ConnesVSQuad.Wire.differentiable_ftOn01 (hg k)).comp
      ((differentiable_id.sub_const _).const_mul _ |>.const_mul _))).differentiableOn
  · intro h
    have h0 := (mul_eq_zero.mp h).resolve_left (hc k s hs)
    have him := ftOn01_zero_real (hx k) (δ k) (hδ k) (g k) (hg k) (ξ k) (hcoef k) (H2 k) (H3 k) (hev k) _ h0
    have hre : (0 : ℝ) < s.re - 1 / 2 := by linarith [show (1 : ℝ) / 2 < s.re from hs]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_im] at him
    have : σ k * (s.re - 1 / 2) = 0 := by nlinarith [him]
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hσ k h1
    · linarith
  · show ‖c k s * ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * (s - 1 / 2)))‖ ≤
      ‖c k (s.re : ℂ) * ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * ((s.re : ℂ) - 1 / 2)))‖
    rw [norm_mul, norm_mul]
    exact mul_le_mul (hcmaj k s hs) (norm_ftOn01_le_re (hpos k) (σ k) s) (norm_nonneg _) (norm_nonneg _)

/-- The same with the limit `E · ξ`, for `E` analytic on `Re s > ½` with `E 2 ≠ 0`. On the Connes–van Suijlekom route:
`ξ` times an envelope as the limit, with the convergence asked on the real axis only. -/
theorem riemannHypothesis_of_weil_ground_states_real_axis_envelope (x : ℕ → ℝ) (hx : ∀ k, 1 < x k) (δ : ℕ → ℝ)
    (hδ : ∀ k, 0 < δ k) (g : ℕ → ℝ → ℂ) (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Set.Ioc 0 1)))
    (ξ : ℕ → ℤ → ℝ) (hcoef : ∀ k j, fourierCoeffOn zero_lt_one (g k) j = ξ k j)
    (H2 : ∀ k (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ k i.1) = 0 →
      (lamStar (x k) + δ k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (qWeil (x k)) N *ᵥ v)
    (H3 : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ k j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (qWeil (x k)) N *ᵥ u < lamStar (x k) + ε)
    (hev : ∀ k j, ξ k (-j) = ξ k j)
    (hpos : ∀ k, ∀ t ∈ Set.Ioc (0 : ℝ) 1, g k t = ((‖g k t‖ : ℝ) : ℂ))
    (c : ℕ → ℂ → ℂ) (hcd : ∀ k, DifferentiableOn ℂ (c k) {s : ℂ | 1 / 2 < s.re})
    (hc : ∀ k s, 1 / 2 < s.re → c k s ≠ 0)
    (hcmaj : ∀ k (s : ℂ), 1 / 2 < s.re → ‖c k s‖ ≤ ‖c k (s.re : ℂ)‖)
    (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (E : ℂ → ℂ) (hE : AnalyticOnNhd ℂ E {s : ℂ | 1 / 2 < s.re}) (hE2 : E 2 ≠ 0)
    (hbdR : ∀ a b : ℝ, 1 / 2 < a → a ≤ b → ∃ C : ℝ, ∀ᶠ k in atTop, ∀ t ∈ Icc a b,
      ‖c k (t : ℂ) * ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * ((t : ℂ) - 1 / 2)))‖ ≤ C)
    {u v : ℝ} (hu : 1 / 2 < u) (huv : u < v)
    (hseg : ∀ t ∈ Ioo u v, Tendsto
      (fun k => c k (t : ℂ) * ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * ((t : ℂ) - 1 / 2)))) atTop
      (𝓝 (E t * RH.Thesis.Xi.xi t))) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_weil_ground_states_real_axis x hx δ hδ g hg ξ hcoef H2 H3 hev hpos c hcd hc hcmaj σ hσ
    (fun s => E s * RH.Thesis.Xi.xi s) ?_ ?_ ?_ hbdR hu huv hseg
  · exact hE.mul fun s _ => RH.Thesis.Xi.xi_differentiable.analyticAt s
  · exact mul_ne_zero hE2 xi_two_ne_zero
  · intro s hs _ hz
    simp [xi_eq_zero_of_zeta hs hz]

/-! ### The bound on real intervals from bounds at single real points -/

/-- At a real point the transform of a non-negative function is the real number `ĝ(σ · (−i (t − ½))) = ∫₀¹ ‖g u‖ e^{−σ
(t − ½) u} du`. On the Connes–van Suijlekom route: the real values of the ground state's transform as integrals. -/
theorem ftOn01_real_point {g : ℝ → ℂ} (hpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, g t = ((‖g t‖ : ℝ) : ℂ)) (σ t : ℝ) :
    ftOn01 g ((σ : ℂ) * (-Complex.I * ((t : ℂ) - 1 / 2))) =
      ((∫ u in (0 : ℝ)..1, ‖g u‖ * Real.exp (-(σ * (t - 1 / 2) * u)) : ℝ) : ℂ) := by
  rw [ftOn01_laplace, ← intervalIntegral.integral_ofReal,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  show g u * Complex.exp (-((σ : ℂ) * ((t : ℂ) - 1 / 2) * (u : ℂ))) =
    ((‖g u‖ * Real.exp (-(σ * (t - 1 / 2) * u)) : ℝ) : ℂ)
  rw [Complex.ofReal_mul, ← hpos u hu, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

/-- The exponential moment `∫₀¹ ‖g u‖ e^{(α − σ u)(t − ½)} du` of `‖g‖` at the real point `t`. On the Connes–van
Suijlekom route: the real-axis inputs of the doors are these moments of the ground states. -/
noncomputable def realMoment (g : ℝ → ℂ) (α σ t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, ‖g u‖ * Real.exp ((α - σ * u) * (t - 1 / 2))

/-- For a non-negative `g`, the norm of `e^{α (t − ½)} ĝ(σ · (−i (t − ½)))` at a real `t` is the exponential moment
`realMoment g α σ t`. On the Connes–van Suijlekom route: the real-axis inputs of the door as moments of the ground
state. -/
theorem norm_centred_real {g : ℝ → ℂ} (hpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, g t = ((‖g t‖ : ℝ) : ℂ)) (α σ t : ℝ) :
    ‖Complex.exp ((α : ℂ) * ((t : ℂ) - 1 / 2)) * ftOn01 g ((σ : ℂ) * (-Complex.I * ((t : ℂ) - 1 / 2)))‖ =
      realMoment g α σ t := by
  rw [ftOn01_real_point hpos, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  have hre : ((α : ℂ) * ((t : ℂ) - 1 / 2)).re = α * (t - 1 / 2) := by simp [Complex.mul_re, Complex.sub_re]
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..1, ‖g u‖ * Real.exp (-(σ * (t - 1 / 2) * u)) :=
    intervalIntegral.integral_nonneg zero_le_one fun u _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  rw [hre, abs_of_nonneg hnn, ← intervalIntegral.integral_const_mul]
  unfold realMoment
  refine intervalIntegral.integral_congr fun u _ => ?_
  show Real.exp (α * (t - 1 / 2)) * (‖g u‖ * Real.exp (-(σ * (t - 1 / 2) * u))) =
    ‖g u‖ * Real.exp ((α - σ * u) * (t - 1 / 2))
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- For `g` square integrable on `(0, 1]`, the integrand `‖g u‖ e^{(α − σ u)(t − ½)}` of the exponential moment is
integrable on `[0, 1]`. On the Connes–van Suijlekom route: the moments are finite, so they can be compared. -/
theorem realMoment_integrable {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 1))) (α σ t : ℝ) :
    IntervalIntegrable (fun u => ‖g u‖ * Real.exp ((α - σ * u) * (t - 1 / 2))) volume 0 1 := by
  have hgi : IntegrableOn g (Set.Ioc 0 1) := hg.integrable one_le_two
  have h1 : IntervalIntegrable (fun u => ‖g u‖) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hgi.norm
  exact h1.mul_continuousOn (by fun_prop)

/-- For `g` square integrable on `(0, 1]` and `a ≤ t ≤ b`, the exponential moment at `t` is at most the sum of its
values at `a` and `b`. On the Connes–van Suijlekom route: a bound on a real interval from bounds at its end points. -/
theorem realMoment_le_endpoints {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 1))) (α σ : ℝ)
    {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    realMoment g α σ t ≤ realMoment g α σ a + realMoment g α σ b := by
  unfold realMoment
  rw [← intervalIntegral.integral_add (realMoment_integrable hg α σ a) (realMoment_integrable hg α σ b)]
  refine intervalIntegral.integral_mono_on zero_le_one (realMoment_integrable hg α σ t)
    ((realMoment_integrable hg α σ a).add (realMoment_integrable hg α σ b)) fun u _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases le_total 0 (α - σ * u) with hc | hc
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hc)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) hc)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)

/-- For a non-negative `g`, the norm of `C e^{α (t − ½)} ĝ(σ · (−i (t − ½)))` at a real `t` is `|C|` times the
exponential moment. On the Connes–van Suijlekom route: the pinned prefactor's approximants as moments. -/
theorem norm_pinned_real {g : ℝ → ℂ} (hpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, g t = ((‖g t‖ : ℝ) : ℂ)) (C α σ t : ℝ) :
    ‖(C : ℂ) * Complex.exp ((α : ℂ) * ((t : ℂ) - 1 / 2)) *
        ftOn01 g ((σ : ℂ) * (-Complex.I * ((t : ℂ) - 1 / 2)))‖ = |C| * realMoment g α σ t := by
  rw [mul_assoc, norm_mul, norm_centred_real hpos, Complex.norm_real, Real.norm_eq_abs]

/-- Mathlib's `RiemannHypothesis` follows from the gap `H2`, the trial vectors `H3`, even ground states that are
non-negative functions on `(0, 1]`, and the pinned prefactor `C_k e^{α_k (s − ½)}` (`C_k ≠ 0`, `α_k` real; `α_k = σ_k
/ 2` gives the centred transform), provided `C_k e^{α_k (t − ½)} ĝ_k(σ_k · (−i (t − ½)))` is eventually bounded at
each real `t > ½` and converges at every real `t` of one segment `(u, v)`, `½ < u`, to `L`, analytic with `L 2 ≠ 0`
and vanishing at the zeros of `ζ` in `Re s > ½` other than `s = 1`. On the Connes–van Suijlekom route: the convergence
input as pointwise statements about exponential moments of the ground states. -/
theorem riemannHypothesis_of_weil_ground_states_real_points (x : ℕ → ℝ) (hx : ∀ k, 1 < x k) (δ : ℕ → ℝ)
    (hδ : ∀ k, 0 < δ k) (g : ℕ → ℝ → ℂ) (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Set.Ioc 0 1)))
    (ξ : ℕ → ℤ → ℝ) (hcoef : ∀ k j, fourierCoeffOn zero_lt_one (g k) j = ξ k j)
    (H2 : ∀ k (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ k i.1) = 0 →
      (lamStar (x k) + δ k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (qWeil (x k)) N *ᵥ v)
    (H3 : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ k j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (qWeil (x k)) N *ᵥ u < lamStar (x k) + ε)
    (hev : ∀ k j, ξ k (-j) = ξ k j)
    (hpos : ∀ k, ∀ t ∈ Set.Ioc (0 : ℝ) 1, g k t = ((‖g k t‖ : ℝ) : ℂ))
    (C : ℕ → ℝ) (hC : ∀ k, C k ≠ 0) (α : ℕ → ℝ) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (hpt : ∀ t : ℝ, 1 / 2 < t → ∃ M : ℝ, ∀ᶠ k in atTop,
      ‖(C k : ℂ) * Complex.exp ((α k : ℂ) * ((t : ℂ) - 1 / 2)) *
        ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * ((t : ℂ) - 1 / 2)))‖ ≤ M)
    {u v : ℝ} (hu : 1 / 2 < u) (huv : u < v)
    (hseg : ∀ t ∈ Ioo u v, Tendsto
      (fun k => (C k : ℂ) * Complex.exp ((α k : ℂ) * ((t : ℂ) - 1 / 2)) *
        ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * ((t : ℂ) - 1 / 2)))) atTop (𝓝 (L t))) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_weil_ground_states_real_axis x hx δ hδ g hg ξ hcoef H2 H3 hev hpos
    (fun k s => (C k : ℂ) * Complex.exp ((α k : ℂ) * (s - 1 / 2))) (fun k => ?_) (fun k s _ => ?_)
    (fun k s _ => ?_) σ hσ L hL hL2 hLζ (fun a b ha hab => ?_) hu huv hseg
  · exact (((differentiable_id.sub_const _).const_mul _).cexp.const_mul _).differentiableOn
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hC k)) (Complex.exp_ne_zero _)
  · show ‖(C k : ℂ) * Complex.exp ((α k : ℂ) * (s - 1 / 2))‖ ≤
      ‖(C k : ℂ) * Complex.exp ((α k : ℂ) * (((s.re : ℝ) : ℂ) - 1 / 2))‖
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_expLin_le_re (α k) s) (norm_nonneg _)
  · obtain ⟨Ma, hMa⟩ := hpt a ha
    obtain ⟨Mb, hMb⟩ := hpt b (lt_of_lt_of_le ha hab)
    refine ⟨Ma + Mb, (hMa.and hMb).mono fun k hk t ht => ?_⟩
    have h1 := hk.1
    have h2 := hk.2
    rw [norm_pinned_real (hpos k)] at h1 h2
    show ‖(C k : ℂ) * Complex.exp ((α k : ℂ) * ((t : ℂ) - 1 / 2)) *
      ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * ((t : ℂ) - 1 / 2)))‖ ≤ Ma + Mb
    rw [norm_pinned_real (hpos k)]
    calc |C k| * realMoment (g k) (α k) (σ k) t
        ≤ |C k| * (realMoment (g k) (α k) (σ k) a + realMoment (g k) (α k) (σ k) b) :=
          mul_le_mul_of_nonneg_left (realMoment_le_endpoints (hg k) _ _ ht.1 ht.2) (abs_nonneg _)
      _ ≤ Ma + Mb := by rw [mul_add]; exact add_le_add h1 h2

/-! ### The half strip: two real points and one real segment -/

/-- The right half `½ < Re s < 1` of the critical strip. On the Connes–van Suijlekom route: the region of the
two-point door. -/
def rightStrip : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ s.re < 1}

/-- The right half of the critical strip is open. On the Connes–van Suijlekom route: a hypothesis of the Vitali and
Hurwitz steps of the two-point door. -/
theorem isOpen_rightStrip : IsOpen rightStrip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)

/-- The right half of the critical strip is preconnected. On the Connes–van Suijlekom route: a hypothesis of the
Vitali and Hurwitz steps of the two-point door. -/
theorem isPreconnected_rightStrip : IsPreconnected rightStrip :=
  ((convex_halfSpace_re_gt (1 / 2)).inter (convex_halfSpace_re_lt 1)).isPreconnected

/-- If `ξ` has no zero with `½ < Re s < 1`, Mathlib's `RiemannHypothesis` holds, by the functional equation `ξ(1 − s)
= ξ(s)`. On the Connes–van Suijlekom route: the last step of the two-point door. -/
theorem rh_of_xi_ne_zero_rightStrip (h : ∀ s ∈ rightStrip, RH.Thesis.Xi.xi s ≠ 0) : _root_.RiemannHypothesis := by
  rw [RH.FoldOrbits.rh_iff_strip]
  rintro ρ ⟨hz, h0, h1⟩
  have hx : RH.Thesis.Xi.xi ρ = 0 := (RH.Thesis.Xi.xi_zero_iff ρ).mpr ⟨hz, h0, h1⟩
  rcases lt_trichotomy ρ.re (1 / 2) with hlt | heq | hgt
  · exfalso
    refine h (1 - ρ) ⟨?_, ?_⟩ (by rw [RH.Thesis.Reflection.xi_one_sub, hx])
    · simp; linarith
    · simp; linarith
  · exact heq
  · exact absurd hx (h ρ ⟨hgt, h1⟩)

/-- Mathlib's `RiemannHypothesis` follows from the gap `H2`, the trial vectors `H3`, even ground states that are
non-negative functions on `(0, 1]`, and the pinned prefactor `C_k e^{α_k (s − ½)}`, provided the exponential moments
`|C_k| · realMoment` are eventually bounded at the two real points `t = ½` and `t = 1`, and the numbers `C_k e^{α_k (t
− ½)} ĝ_k(σ_k · (−i (t − ½)))` converge to `ξ(t)` at every real `t` of one segment `(u, v)`, `½ < u < v < 1`. On the
Connes–van Suijlekom route: the convergence input reduced to exponential moments of the ground states at real points
of the critical strip. -/
theorem riemannHypothesis_of_weil_ground_states_two_points (x : ℕ → ℝ) (hx : ∀ k, 1 < x k) (δ : ℕ → ℝ)
    (hδ : ∀ k, 0 < δ k) (g : ℕ → ℝ → ℂ) (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Set.Ioc 0 1)))
    (ξ : ℕ → ℤ → ℝ) (hcoef : ∀ k j, fourierCoeffOn zero_lt_one (g k) j = ξ k j)
    (H2 : ∀ k (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ k i.1) = 0 →
      (lamStar (x k) + δ k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (qWeil (x k)) N *ᵥ v)
    (H3 : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ k j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (qWeil (x k)) N *ᵥ u < lamStar (x k) + ε)
    (hev : ∀ k j, ξ k (-j) = ξ k j)
    (hpos : ∀ k, ∀ t ∈ Set.Ioc (0 : ℝ) 1, g k t = ((‖g k t‖ : ℝ) : ℂ))
    (C : ℕ → ℝ) (hC : ∀ k, C k ≠ 0) (α : ℕ → ℝ) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (hhalf : ∃ M : ℝ, ∀ᶠ k in atTop, |C k| * realMoment (g k) (α k) (σ k) (1 / 2) ≤ M)
    (hone : ∃ M : ℝ, ∀ᶠ k in atTop, |C k| * realMoment (g k) (α k) (σ k) 1 ≤ M)
    {u v : ℝ} (hu : 1 / 2 < u) (huv : u < v) (hv : v < 1)
    (hseg : ∀ t ∈ Ioo u v, Tendsto
      (fun k => (C k : ℂ) * Complex.exp ((α k : ℂ) * ((t : ℂ) - 1 / 2)) *
        ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * ((t : ℂ) - 1 / 2)))) atTop (𝓝 (RH.Thesis.Xi.xi t))) :
    _root_.RiemannHypothesis := by
  set F : ℕ → ℂ → ℂ := fun k s => (C k : ℂ) * Complex.exp ((α k : ℂ) * (s - 1 / 2)) *
    ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * (s - 1 / 2))) with hFdef
  have hFd : ∀ k, DifferentiableOn ℂ (F k) rightStrip := fun k =>
    ((((differentiable_id.sub_const _).const_mul _).cexp.const_mul _).mul
      ((RH.ConnesVSQuad.Wire.differentiable_ftOn01 (hg k)).comp
        ((differentiable_id.sub_const _).const_mul _ |>.const_mul _))).differentiableOn
  have hFne : ∀ k, ∀ s ∈ rightStrip, F k s ≠ 0 := by
    intro k s hs h
    have hpre : (C k : ℂ) * Complex.exp ((α k : ℂ) * (s - 1 / 2)) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (hC k)) (Complex.exp_ne_zero _)
    have h0 := (mul_eq_zero.mp h).resolve_left hpre
    have him := ftOn01_zero_real (hx k) (δ k) (hδ k) (g k) (hg k) (ξ k) (hcoef k) (H2 k) (H3 k) (hev k) _ h0
    have hre : (0 : ℝ) < s.re - 1 / 2 := by linarith [hs.1]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_im] at him
    have : σ k * (s.re - 1 / 2) = 0 := by nlinarith [him]
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hσ k h1
    · linarith
  have hmaj : ∀ k (s : ℂ), ‖F k s‖ ≤ |C k| * realMoment (g k) (α k) (σ k) s.re := by
    intro k s
    rw [← norm_pinned_real (hpos k)]
    show ‖(C k : ℂ) * Complex.exp ((α k : ℂ) * (s - 1 / 2)) *
        ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * (s - 1 / 2)))‖ ≤
      ‖(C k : ℂ) * Complex.exp ((α k : ℂ) * (((s.re : ℝ) : ℂ) - 1 / 2)) *
        ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * (((s.re : ℝ) : ℂ) - 1 / 2)))‖
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_expLin_le_re (α k) s) (norm_nonneg _))
      (norm_ftOn01_le_re (hpos k) (σ k) s) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  obtain ⟨Ma, hMa⟩ := hhalf
  obtain ⟨Mb, hMb⟩ := hone
  have hbd : ∀ z ∈ rightStrip, ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, ∀ᶠ k in atTop, ∀ w ∈ ball z r, ‖F k w‖ ≤ M := by
    intro z hz
    have hr0 : 0 < min (z.re - 1 / 2) (1 - z.re) := lt_min (by linarith [hz.1]) (by linarith [hz.2])
    refine ⟨min (z.re - 1 / 2) (1 - z.re), hr0, Ma + Mb, (hMa.and hMb).mono fun k hk w hw => ?_⟩
    have hre : |w.re - z.re| < min (z.re - 1 / 2) (1 - z.re) := by
      have h1 := Complex.abs_re_le_norm (w - z)
      rw [Complex.sub_re] at h1
      rw [mem_ball, dist_eq_norm] at hw
      exact lt_of_le_of_lt h1 hw
    have h2 := abs_lt.mp hre
    have hlo : 1 / 2 ≤ w.re := by linarith [h2.1, min_le_left (z.re - 1 / 2) (1 - z.re)]
    have hhi : w.re ≤ 1 := by linarith [h2.2, min_le_right (z.re - 1 / 2) (1 - z.re)]
    calc ‖F k w‖ ≤ |C k| * realMoment (g k) (α k) (σ k) w.re := hmaj k w
      _ ≤ |C k| * (realMoment (g k) (α k) (σ k) (1 / 2) + realMoment (g k) (α k) (σ k) 1) :=
          mul_le_mul_of_nonneg_left (realMoment_le_endpoints (hg k) _ _ hlo hhi) (abs_nonneg _)
      _ ≤ Ma + Mb := by rw [mul_add]; exact add_le_add hk.1 hk.2
  have hconv : TendstoLocallyUniformlyOn F RH.Thesis.Xi.xi atTop rightStrip :=
    RH.VitaliLeeYang.tendstoLocallyUniformlyOn_of_segment isOpen_rightStrip isPreconnected_rightStrip hFd
      RH.Thesis.Xi.xi_differentiable.differentiableOn hbd huv
      (fun t ht => ⟨by rw [Complex.ofReal_re]; linarith [ht.1], by rw [Complex.ofReal_re]; linarith [ht.2]⟩) hseg
  refine rh_of_xi_ne_zero_rightStrip
    (RH.Hurwitz.hurwitz_ne_zero isOpen_rightStrip isPreconnected_rightStrip hFd hFne hconv
      (z₁ := ((3 / 4 : ℝ) : ℂ)) ?_ ?_)
  · refine ⟨?_, ?_⟩ <;> simp <;> norm_num
  · intro h0
    exact RH.Shot.riemannZeta_ne_zero_of_real (3 / 4) (by norm_num) (by norm_num)
      ((RH.Thesis.Xi.xi_zero_iff _).mp h0).1

end RH.ConnesVSQuad.GroundLimit

#print axioms RH.ConnesVSQuad.GroundLimit.hbd_of_real_axis
#print axioms RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_zeroFree_limit_real_axis
#print axioms RH.ConnesVSQuad.GroundLimit.ftOn01_laplace
#print axioms RH.ConnesVSQuad.GroundLimit.norm_ftOn01_le_re
#print axioms RH.ConnesVSQuad.GroundLimit.norm_gauss_le_re
#print axioms RH.ConnesVSQuad.GroundLimit.norm_expLin_le_re
#print axioms RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_real_axis
#print axioms RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_real_axis_envelope
#print axioms RH.ConnesVSQuad.GroundLimit.ftOn01_real_point
#print axioms RH.ConnesVSQuad.GroundLimit.norm_centred_real
#print axioms RH.ConnesVSQuad.GroundLimit.realMoment_integrable
#print axioms RH.ConnesVSQuad.GroundLimit.realMoment_le_endpoints
#print axioms RH.ConnesVSQuad.GroundLimit.norm_pinned_real
#print axioms RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_real_points
#print axioms RH.ConnesVSQuad.GroundLimit.rh_of_xi_ne_zero_rightStrip
#print axioms RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_two_points
#print axioms RH.ConnesVSQuad.GroundLimit.isOpen_rightStrip
#print axioms RH.ConnesVSQuad.GroundLimit.isPreconnected_rightStrip
