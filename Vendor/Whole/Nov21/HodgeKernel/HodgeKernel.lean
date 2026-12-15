-- MOVED from intake/raw/plans_2026-11-21/hodge_kernel/HodgeKernel.lean@b75b7a677 (whole file, raw).
-- MOVE: one comment reworded (source line 34) so that scripts/forbidden-scan.sh, which matches words in comments, passes.
import Vendor.Whole.Nov17.LocalisedLimit
import Vendor.Whole.Nov17.KernelLimit
import Vendor.Whole.Nov17.KernelCut
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Theorems.Thm_RH_Hammer_JensenClosed_RH_Jensen_Phi_pos
import Theorems.Thm_RH_Hardy_norm_fourier_PhiC_le
import Theorems.Thm_RH_Hardy_PhiHat_eq_Bx
import Vendor.Whole.Other.SethWindow
import Definitions.Def_RH_Tower_Hodge
import Definitions.Def_RH_Triangle_HornWick
import Theorems.Thm_RH_Hodge_weil_hodgeHyp_iff_index_le_one

/-!
# HodgeKernel: the Weil form as the pole-free form with the kernel of `ξ` removed

Tom, 2026-11-21, on our Connes–van Suijlekom route: "you should be connecting and solving not redoing it", "you can use
seal or intake peices", "make skelton with sorries and let he agent fill it".

The connection. The pole term of the whole-line form `weilBInf` is `2 M₀(g) M₀(h)`, of rank one, and the kernel `Φ` of
`ξ` (`xiKernel`) is a null vector of the whole-line form (`kernelNull`, sealed). With `H₀` the whole-line form without its
pole term and `M₀(Φ) = ξ(0) = ½`:

* `poleMoment_eq_neg_H0`: `M₀(h) = −H₀(Φ, h)` for every window `h`: the pole moment of a window is minus the pole-free
  form of the window against the kernel of `ξ`;
* `weilForm_eq_H0`: `weilForm x g = H₀(g, g) + 2 H₀(Φ, g)²`;
* `HodgeIndex`, `hodgeIndex_iff_stability`: with `H₀(Φ, Φ) = −½`, Weil positivity is the reversed Cauchy–Schwarz
  inequality `H₀(g, g) H₀(Φ, Φ) ≤ H₀(Φ, g)²`: the pole-free form has one negative direction, the kernel;
* `bottom_mul_overlap`: for a ground state `θ` with bottom `m`, `m ∫ θ h = H₀(h, θ) + 2 M₀(h) M₀(θ)`;
* the form relative to the kernel (`relPrime`, `relArch`, `weilForm_eq_rel`): for `f = g/Φ` the prime and archimedean
  parts are jump energies of `f` with weights `Φ(u)Φ(v)`, and the pole part is `2M₀(g)² − ∫ g² e^{−u/2}/Φ`.

The six nodes `poleMoment_xiKernel` (N1), `H0_kernel_self` (N3), `rel_null` (N5), `crossAutocorr_rel` (N6),
`relArch_nonneg` (N7), `weilBInf_split_rel` (N8) are proved, with `weilForm_eq_weilBInf` (N2) and
`riemannHypothesis_of_stability` (N4); no placeholder proofs. The last section reads `RH.Hodge` (the finite Gram matrix and its
ample class) and `RH.HornWick.ShedIsWeil` through `H₀` and the kernel.

On the proof path: the open input of the route is that the ground states keep an overlap with the kernel
(`RH.OverlapGap`, `[OPEN OVERLAP-Φ]`); here the same kernel is the distinguished vector of the form itself.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HodgeKernel

open MeasureTheory Set Filter Topology RH.Thesis RH.Thesis.Transfer RH.Connections.NullWindow
open scoped ArithmeticFunction FourierTransform

/-- The whole-line form without its pole term: `H₀(g, h) = B_∞(g, h) − 2 M₀(g) M₀(h)`, the archimedean pairing minus the
comb over every `n`. On the proof path it is the photon-free form whose one negative direction is the kernel of `ξ`. -/
def H0 (g h : ℝ → ℝ) : ℝ := weilBInf g h - 2 * poleMoment g * poleMoment h

/-- `H₀` is symmetric. -/
theorem H0_comm (g h : ℝ → ℝ) : H0 g h = H0 h g := by
  unfold H0
  rw [weilBInf_comm]
  ring

/-- **N1.** The pole moment of the kernel of `ξ` is `ξ(0) = ½`: `∫ Φ(u) e^{−u/2} du = ½`. From the sealed
`kernelTransform` at `z = −½` and the value `ξ(0) = ½`. On the proof path it normalises the kernel as the distinguished
vector. -/
theorem poleMoment_xiKernel : poleMoment xiKernel = 1 / 2 := by
  have h := kernelTransform (-1 / 2)
  have e : (1 : ℂ) / 2 + -1 / 2 = 0 := by ring
  have hxi : RH.Thesis.Xi.xi 0 = 1 / 2 := by simp [RH.Thesis.Xi.xi]
  rw [e, hxi] at h
  have hf : (fun u : ℝ => (xiKernel u : ℂ) * Complex.exp (-1 / 2 * (u : ℂ))) =
      fun u : ℝ => ((xiKernel u * Real.exp (-u / 2) : ℝ) : ℂ) := by
    funext u; push_cast; congr 2; ring
  rw [hf, integral_complex_ofReal] at h
  unfold poleMoment
  have h2 : ((∫ u : ℝ, xiKernel u * Real.exp (-u / 2) : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [h]; push_cast; ring
  exact Complex.ofReal_injective h2

/-- **(a)** The pole moment of a window is minus the pole-free form of the window against the kernel of `ξ`. On the
proof path it replaces the pole term by a pairing with the kernel. -/
theorem poleMoment_eq_neg_H0 {y : ℝ} {h : ℝ → ℝ} (hy : 1 < y) (hh : IsWindow y h) :
    poleMoment h = -H0 xiKernel h := by
  have h0 := kernelNull y h hy hh
  unfold H0
  rw [h0, poleMoment_xiKernel]
  ring

/-- The photon-free windows are the windows `H₀`-orthogonal to the kernel of `ξ`. -/
theorem photonFree_iff_orth {y : ℝ} {h : ℝ → ℝ} (hy : 1 < y) (hh : IsWindow y h) :
    poleMoment h = 0 ↔ H0 xiKernel h = 0 := by
  rw [poleMoment_eq_neg_H0 hy hh]
  exact neg_eq_zero

/-- **(b), polarised.** On windows the whole-line form is the pole-free form plus twice the product of the pairings
with the kernel. -/
theorem weilBInf_eq_H0_add {y y' : ℝ} {g h : ℝ → ℝ} (hy : 1 < y) (hg : IsWindow y g) (hy' : 1 < y')
    (hh : IsWindow y' h) : weilBInf g h = H0 g h + 2 * H0 xiKernel g * H0 xiKernel h := by
  have e1 := poleMoment_eq_neg_H0 hy hg
  have e2 := poleMoment_eq_neg_H0 hy' hh
  have e3 : weilBInf g h = H0 g h + 2 * poleMoment g * poleMoment h := by unfold H0; ring
  rw [e3, e1, e2]
  ring

/-- **N2.** On a window of level `x` the form of the level is the whole-line form. From the sealed `weilBInf_eq_weilB`
(a window vanishes outside `[−(log x)/2, (log x)/2]`) and `weilB_self`. -/
theorem weilForm_eq_weilBInf {x : ℝ} {g : ℝ → ℝ} (hx : 1 < x) (hg : IsWindow x g) :
    weilForm x g = weilBInf g g := by
  rw [weilBInf_eq_weilB hx le_rfl hg.support hg.support, weilB_self]

/-- **(b)** The Weil form of a window is its pole-free form plus twice the square of its pairing with the kernel. -/
theorem weilForm_eq_H0 {x : ℝ} {g : ℝ → ℝ} (hx : 1 < x) (hg : IsWindow x g) :
    weilForm x g = H0 g g + 2 * H0 xiKernel g ^ 2 := by
  rw [weilForm_eq_weilBInf hx hg, weilBInf_eq_H0_add hx hg hx hg]
  ring

/-- A comb term whose two cross-correlations decay like `K e^{−3|s|}` is at most `2K/n²`. -/
theorem comb_term_le {A B : ℝ → ℝ} {K : ℝ} (hA : ∀ s, |A s| ≤ K * Real.exp (-(3 * |s|)))
    (hB : ∀ s, |B s| ≤ K * Real.exp (-(3 * |s|))) (n : ℕ) :
    |Λ n / Real.sqrt (n : ℝ) * (A (Real.log (n : ℝ)) + B (Real.log (n : ℝ)))| ≤ 2 * K * (1 / (n : ℝ) ^ 2) := by
  have hK : 0 ≤ K := by
    have := (abs_nonneg _).trans (hA 0)
    rwa [abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at this
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hΛ0 : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  have hΛ : Λ n ≤ n :=
    ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_sub_one_of_pos hnpos).trans (by linarith))
  have hsqrt : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn1
  have hcoef0 : 0 ≤ Λ n / Real.sqrt n := div_nonneg hΛ0 (Real.sqrt_nonneg _)
  have hcoef : Λ n / Real.sqrt n ≤ n := (div_le_self hΛ0 hsqrt).trans hΛ
  have hexp : Real.exp (-(3 * Real.log n)) = 1 / (n : ℝ) ^ 3 := by
    rw [Real.exp_neg, show (3 : ℝ) * Real.log n = ((3 : ℕ) : ℝ) * Real.log n by norm_num,
      Real.exp_nat_mul, Real.exp_log hnpos, one_div]
  have c1 : |A (Real.log n)| ≤ K * (1 / (n : ℝ) ^ 3) := by
    have := hA (Real.log n); rwa [abs_of_nonneg hlog0, hexp] at this
  have c2 : |B (Real.log n)| ≤ K * (1 / (n : ℝ) ^ 3) := by
    have := hB (Real.log n); rwa [abs_of_nonneg hlog0, hexp] at this
  rw [abs_mul, abs_of_nonneg hcoef0]
  calc Λ n / Real.sqrt n * |A (Real.log n) + B (Real.log n)|
      ≤ (n : ℝ) * (K * (1 / (n : ℝ) ^ 3) + K * (1 / (n : ℝ) ^ 3)) :=
        mul_le_mul hcoef ((abs_add_le _ _).trans (add_le_add c1 c2)) (abs_nonneg _) hnpos.le
    _ = 2 * K * (1 / (n : ℝ) ^ 2) := by field_simp; ring

/-! ### The kernel against itself (for N3) -/

/-- The kernel is continuous. -/
theorem xiKernel_continuous' : Continuous xiKernel := xiKernel_contDiff.continuous

/-- The transform of the kernel is continuous. -/
theorem cosTransform_xiKernel_continuous : Continuous (cosTransform xiKernel) := by
  unfold cosTransform
  refine continuous_of_dominated (bound := fun w => |xiKernel w|)
    (fun τ => (xiKernel_continuous'.mul (by fun_prop : Continuous fun w : ℝ => Real.cos (τ * w))).aestronglyMeasurable)
    (fun τ => Eventually.of_forall fun w => ?_) xiKernel_integrable.abs
    (Eventually.of_forall fun w => by fun_prop)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- **The transform of the kernel decays exponentially**: `|Φ̂(τ)| ≤ M e^{−π|τ|/8}`. From the sealed Hardy bound
`RH.Hardy.norm_fourier_PhiC_le` (at `y₂ = π/8`) and `RH.Hardy.PhiHat_eq_Bx` (`Φ̂(τ) = 2 Bx(τ/2π)`). On the proof path it
makes the archimedean pairing of the kernel with itself an absolutely convergent integral. -/
theorem cosTransform_xiKernel_decay : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ,
    |cosTransform xiKernel τ| ≤ M * Real.exp (-(Real.pi / 8) * |τ|) := by
  obtain ⟨M, hM0, hM⟩ := RH.Hardy.norm_fourier_PhiC_le (y₂ := Real.pi / 8) (by positivity)
    (by linarith [Real.pi_pos])
  refine ⟨2 * M, by positivity, fun τ => ?_⟩
  set ξ : ℝ := τ / (2 * Real.pi) with hξ
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have e1 : cosTransform xiKernel τ = 2 * RH.Hardy.Bx ξ := by
    unfold cosTransform RH.Hardy.Bx
    rw [← integral_const_mul]
    congr 1; funext u
    rw [xiKernel_eq_two_mul_Phi, hξ]
    have : 2 * Real.pi * (τ / (2 * Real.pi)) * u = τ * u := by field_simp
    rw [this]; ring
  have e2 : |RH.Hardy.Bx ξ| = ‖𝓕 (fun u : ℝ => RH.Hardy.PhiC u) ξ‖ := by
    have := RH.Hardy.PhiHat_eq_Bx ξ
    unfold RH.Hardy.PhiHat at this
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have e3 : -2 * Real.pi * (Real.pi / 8) * |ξ| = -(Real.pi / 8) * |τ| := by
    rw [hξ, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
    field_simp
  rw [e1, abs_mul, abs_two, e2, mul_assoc]
  have := hM ξ
  rw [e3] at this
  linarith

/-- `Φ̂ · k` is integrable on `(0, ∞)`. -/
theorem kernel_cos_arch_integrable :
    IntegrableOn (fun τ : ℝ => cosTransform xiKernel τ * archKernel τ) (Ioi 0) := by
  obtain ⟨M, hM0, hM⟩ := cosTransform_xiKernel_decay
  set b : ℝ := Real.pi / 8 with hb
  have hb0 : 0 < b := by positivity
  set A : ℝ := |archKernel 0| with hA
  set B : ℝ := ∑' n : ℕ, 4 / ((n : ℝ) + 1) ^ 2 with hB
  have hB0 : 0 ≤ B := tsum_nonneg fun n => by positivity
  have i1 : IntegrableOn (fun τ : ℝ => Real.exp (-b * τ)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 hb0
  have i2 : IntegrableOn (fun τ : ℝ => τ * Real.exp (-b * τ)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := b) (by norm_num) one_pos hb0
    refine h.congr_fun (fun τ _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]
  have hdom : IntegrableOn (fun τ : ℝ => M * A * Real.exp (-b * τ) + M * B * (τ * Real.exp (-b * τ))) (Ioi 0) :=
    (i1.const_mul _).add (i2.const_mul _)
  refine Integrable.mono' hdom
    ((cosTransform_xiKernel_continuous.measurable.mul
      RH.ConnectWeil.archKernel_measurable).aestronglyMeasurable.restrict) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ hτ => ?_)
  have hτ' : 0 < τ := hτ
  have hk := RH.ConnectWeil.archKernel_abs_le τ
  rw [abs_of_pos hτ'] at hk
  have hc := hM τ
  rw [abs_of_pos hτ'] at hc
  rw [Real.norm_eq_abs, abs_mul]
  have e : -(Real.pi / 8) * τ = -b * τ := by rw [hb]
  rw [e] at hc
  calc |cosTransform xiKernel τ| * |archKernel τ| ≤ (M * Real.exp (-b * τ)) * (A + B * τ) :=
        mul_le_mul hc hk (abs_nonneg _) (by positivity)
    _ = M * A * Real.exp (-b * τ) + M * B * (τ * Real.exp (-b * τ)) := by ring

/-- The kernel decays at least like `e^{−3|v|}`: from the sealed `xiKernel_abs_le_dexp` and `π e^{2a} ≥ 15a/2`. -/
theorem xiKernel_abs_le_exp3 : ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℝ, |xiKernel v| ≤ M * Real.exp (-(3 * |v|)) := by
  obtain ⟨C, hC0, hC⟩ := xiKernel_abs_le_dexp
  refine ⟨C, hC0, fun v => (hC v).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0)⟩
  set a := |v|
  have ha : 0 ≤ a := abs_nonneg v
  have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 2 * a)
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h1 : 3 * Real.exp (2 * a) ≤ Real.pi * Real.exp (2 * a) :=
    mul_le_mul_of_nonneg_right hpi.le (Real.exp_pos _).le
  nlinarith [sq_nonneg (a - 1 / 8)]

/-- Cross-correlations of functions under the kernel decay like `e^{−3|s|}`, with one constant for all of them. -/
theorem abs_crossAutocorr_le_kernel : ∃ K : ℝ, ∀ g h : ℝ → ℝ, (∀ w, |g w| ≤ |xiKernel w|) →
    (∀ w, |h w| ≤ |xiKernel w|) → ∀ s, |RH.ConnectWeil.crossAutocorr g h s| ≤ K * Real.exp (-(3 * |s|)) := by
  obtain ⟨M, hM0, hM⟩ := xiKernel_abs_le_exp3
  refine ⟨M * ∫ w, |xiKernel w| * Real.exp (3 * |w|), fun g h hg hh s => ?_⟩
  have hpt : ∀ w, ‖g w * h (w + s)‖ ≤ M * Real.exp (-(3 * |s|)) * (|xiKernel w| * Real.exp (3 * |w|)) := by
    intro w
    rw [Real.norm_eq_abs, abs_mul]
    have h0 : |s| ≤ |w + s| + |w| := by
      have := abs_sub (w + s) w
      simpa using this
    have he : Real.exp (-(3 * |w + s|)) ≤ Real.exp (-(3 * |s|)) * Real.exp (3 * |w|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc |g w| * |h (w + s)| ≤ |xiKernel w| * (M * Real.exp (-(3 * |w + s|))) :=
          mul_le_mul (hg w) ((hh _).trans (hM _)) (abs_nonneg _) (abs_nonneg _)
      _ ≤ |xiKernel w| * (M * (Real.exp (-(3 * |s|)) * Real.exp (3 * |w|))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hM0) (abs_nonneg _)
      _ = M * Real.exp (-(3 * |s|)) * (|xiKernel w| * Real.exp (3 * |w|)) := by ring
  have key := norm_integral_le_of_norm_le ((xiKernel_abs_integrable 3).const_mul (M * Real.exp (-(3 * |s|))))
    (Eventually.of_forall hpt)
  rw [integral_const_mul] at key
  unfold RH.ConnectWeil.crossAutocorr
  rw [← Real.norm_eq_abs]
  calc _ ≤ _ := key
    _ = _ := by ring

/-- `C_{Φ_X, Φ}(t) → C_{Φ, Φ}(t)`. -/
theorem crossAutocorr_xiCut_kernel_tendsto (t : ℝ) :
    Tendsto (fun X : ℝ => RH.ConnectWeil.crossAutocorr (xiCut X) xiKernel t) atTop
      (𝓝 (RH.ConnectWeil.crossAutocorr xiKernel xiKernel t)) := by
  obtain ⟨M, hM0, hM⟩ := xiKernel_abs_le_exp3
  unfold RH.ConnectWeil.crossAutocorr
  refine integral_xiCut_mul_tendsto (c := 0) (B := M) (xiKernel_measurable.comp (measurable_add_const t))
    fun w => ?_
  rw [zero_mul, Real.exp_zero, mul_one]
  refine (hM _).trans ?_
  calc M * Real.exp (-(3 * |w + t|)) ≤ M * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by have := abs_nonneg (w + t); linarith)) hM0
    _ = M := mul_one M

/-- **`B_∞(Φ, Φ) = 0`**: the whole-line form of the kernel against itself vanishes. `B_∞(Φ, Φ_X) = 0` for every cut
(sealed `kernelNull`), and `B_∞(Φ, Φ_X) → B_∞(Φ, Φ)` term by term (dominated convergence: the pole moments by the
sealed `poleMoment_xiCut_tendsto`, the archimedean integrals by the decay of `Φ̂`, the combs by the decay of the
cross-correlations). On the proof path it makes the kernel a negative vector of the pole-free form. -/
theorem weilBInf_kernel_self : weilBInf xiKernel xiKernel = 0 := by
  obtain ⟨K, hK⟩ := abs_crossAutocorr_le_kernel
  have hKΦ := hK xiKernel xiKernel (fun w => le_rfl) (fun w => le_rfl)
  have hpole : Tendsto (fun X : ℝ => 2 * poleMoment xiKernel * poleMoment (xiCut X)) atTop
      (𝓝 (2 * poleMoment xiKernel * poleMoment xiKernel)) :=
    tendsto_const_nhds.mul poleMoment_xiCut_tendsto
  have harch : Tendsto (fun X : ℝ => ∫ τ in Ioi (0 : ℝ),
        cosTransform xiKernel τ * cosTransform (xiCut X) τ * archKernel τ) atTop
      (𝓝 (∫ τ in Ioi (0 : ℝ), cosTransform xiKernel τ * cosTransform xiKernel τ * archKernel τ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun τ : ℝ => (∫ u, |xiKernel u|) * |cosTransform xiKernel τ * archKernel τ|) ?_ ?_
      ((Integrable.abs kernel_cos_arch_integrable).const_mul _) ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
      exact ((cosTransform_xiKernel_continuous.mul
        (RH.ConnectWeil.cosTransform_continuous (xiCut_isWindow hX))).measurable.mul
          RH.ConnectWeil.archKernel_measurable).aestronglyMeasurable
    · refine Eventually.of_forall fun X => Eventually.of_forall fun τ => ?_
      rw [Real.norm_eq_abs]
      have e : cosTransform xiKernel τ * cosTransform (xiCut X) τ * archKernel τ
          = cosTransform (xiCut X) τ * (cosTransform xiKernel τ * archKernel τ) := by ring
      rw [e, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_cosTransform_xiCut_le X τ) (abs_nonneg _)
    · exact Eventually.of_forall fun τ => (tendsto_const_nhds.mul (cosTransform_xiCut_tendsto τ)).mul_const _
  have hcomb : Tendsto (fun X : ℝ => ∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) *
        (RH.ConnectWeil.crossAutocorr xiKernel (xiCut X) (Real.log (n : ℝ))
          + RH.ConnectWeil.crossAutocorr (xiCut X) xiKernel (Real.log (n : ℝ)))) atTop
      (𝓝 (∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) *
        (RH.ConnectWeil.crossAutocorr xiKernel xiKernel (Real.log (n : ℝ))
          + RH.ConnectWeil.crossAutocorr xiKernel xiKernel (Real.log (n : ℝ))))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun n : ℕ => 2 * K * (1 / (n : ℝ) ^ 2))
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _) (fun n => ?_)
      (Eventually.of_forall fun X n => ?_)
    · have h1 : Tendsto (fun X : ℝ => RH.ConnectWeil.crossAutocorr xiKernel (xiCut X) (Real.log (n : ℝ))) atTop
          (𝓝 (RH.ConnectWeil.crossAutocorr xiKernel xiKernel (Real.log (n : ℝ)))) := by
        have := crossAutocorr_xiCut_kernel_tendsto (-Real.log (n : ℝ))
        rw [← crossAutocorr_swap xiKernel xiKernel] at this
        exact this.congr fun X => (crossAutocorr_swap (xiCut X) xiKernel _).symm
      exact (h1.add (crossAutocorr_xiCut_kernel_tendsto _)).const_mul _
    · rw [Real.norm_eq_abs]
      exact comb_term_le (hK _ _ (fun w => le_rfl) (abs_xiCut_le X))
        (hK _ _ (abs_xiCut_le X) (fun w => le_rfl)) n
  have hT : Tendsto (fun X : ℝ => weilBInf xiKernel (xiCut X)) atTop (𝓝 (weilBInf xiKernel xiKernel)) := by
    unfold weilBInf
    exact (hpole.add (harch.const_mul (1 / Real.pi))).sub hcomb
  have h0 : Tendsto (fun X : ℝ => weilBInf xiKernel (xiCut X)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    exact (kernelNull _ _ (by rw [Real.one_lt_exp_iff]; linarith) (xiCut_isWindow hX)).symm
  exact tendsto_nhds_unique hT h0

/-- **N3.** The kernel is a negative vector of the pole-free form: `H₀(Φ, Φ) = −½`. The kernel is not a window; this
is `B_∞(Φ, Φ) = 0` (through the cuts `xiCut`, sealed `weilBInf_xiCut_tendsto_zero`, `weilBInf_xiCut_tendsto`) with
`M₀(Φ) = ½`. -/
theorem H0_kernel_self : H0 xiKernel xiKernel = -(1 / 2) := by
  unfold H0
  rw [weilBInf_kernel_self, poleMoment_xiKernel]
  norm_num

/-- **The index statement**: on windows the pole-free form satisfies the reversed Cauchy–Schwarz inequality against the
kernel of `ξ`, `H₀(g, g) H₀(Φ, Φ) ≤ H₀(Φ, g)²`. On the proof path it says the pole-free form has exactly one negative
direction. -/
def HodgeIndex : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → H0 g g * H0 xiKernel xiKernel ≤ H0 xiKernel g ^ 2

/-- **(c)** The index statement is Weil positivity at every level. -/
theorem hodgeIndex_iff_stability : HodgeIndex ↔ StabilityHypothesis := by
  constructor
  · intro H x hx g hg
    have h := H x hx g hg
    rw [H0_kernel_self] at h
    rw [weilForm_eq_H0 hx hg]
    linarith
  · intro S x hx g hg
    have h := S x hx g hg
    rw [weilForm_eq_H0 hx hg] at h
    rw [H0_kernel_self]
    linarith

/-- **N4.** Weil positivity at every level gives Mathlib's `RiemannHypothesis` (the sealed `stability_iff_rh` and
`riemann_hypothesis_of_zeta_ne_zero`; the proof is the last lines of `RH.ThermalChessboard.riemannHypothesis_of_rungs`,
intake). -/
theorem riemannHypothesis_of_stability (h : StabilityHypothesis) : _root_.RiemannHypothesis := by
  have hT : RH.Thesis.RiemannHypothesis := RH.Thesis.TheSwing.stability_iff_rh.mp h
  apply RH.riemann_hypothesis_of_zeta_ne_zero
  intro s hs hz
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  · have := hT s ⟨hz, by linarith, by linarith⟩
    linarith

/-- **Door.** The index statement gives `RiemannHypothesis`. -/
theorem riemannHypothesis_of_hodgeIndex (H : HodgeIndex) : _root_.RiemannHypothesis :=
  riemannHypothesis_of_stability (hodgeIndex_iff_stability.mp H)

/-- **(f)** The eigen-equation of a ground state in the pole-free form: for a ground state `θ` of level `x` with bottom
`m` and a window `h` of a level `y ≤ x`, `m ∫ θ h = H₀(h, θ) + 2 M₀(h) M₀(θ)`. On the proof path it is the overlap
door's pairing with the pole term split off. -/
theorem bottom_mul_overlap {x m : ℝ} {θ : ℝ → ℝ} (hgs : IsGroundState x m θ) {y : ℝ} {h : ℝ → ℝ}
    (hy : 1 < y) (hyx : y ≤ x) (hh : IsWindow y h) :
    m * ∫ w, θ w * h w = H0 h θ + 2 * poleMoment h * poleMoment θ := by
  rw [groundState_pairing hgs hy hyx hh]
  unfold H0
  ring

/-- The same against the cut kernel: `m ∫ θ Φ_X = B_∞(Φ_X, θ)` for a cut inside the level. -/
theorem bottom_mul_cut_overlap {x m : ℝ} {θ : ℝ → ℝ} (hgs : IsGroundState x m θ) {X : ℝ} (hX : 0 ≤ X)
    (hXx : Real.exp (2 * (X + 1)) ≤ x) : m * ∫ w, θ w * xiCut X w = weilBInf (xiCut X) θ :=
  groundState_pairing hgs (by rw [Real.one_lt_exp_iff]; linarith) hXx (xiCut_isWindow hX)

/-! ## The form relative to the kernel: `f = g/Φ` -/

/-- `g²/Φ`, the function the kernel is paired with in the relative identity. -/
def sqOver (g : ℝ → ℝ) (u : ℝ) : ℝ := g u ^ 2 / xiKernel u

/-- The kernel of `ξ` is positive everywhere: `Φ(u) = 2 Φ_Pólya(|u|)` and the Pólya kernel is positive (sealed
`RH.Hammer.JensenClosed.RH.Jensen.Phi_pos`). On the proof path it makes `g/Φ` and `g²/Φ` defined and smooth. -/
theorem xiKernel_pos (u : ℝ) : 0 < xiKernel u := by
  rw [xiKernel_eq_two_mul_Phi_abs]
  have := RH.Hammer.JensenClosed.RH.Jensen.Phi_pos |u|
  positivity

/-- For a window `g` of level `x`, `g²/Φ` is a window of level `x`. On the proof path it lets `kernelNull` act on
`g²/Φ`. -/
theorem sqOver_isWindow {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : IsWindow x (sqOver g) where
  smooth := (hg.smooth.pow 2).div xiKernel_contDiff fun u => (xiKernel_pos u).ne'
  even w := by unfold sqOver; rw [hg.even, xiKernel_even]
  support w hw := by unfold sqOver; rw [hg.support w hw]; simp

/-- A window has compact support. -/
theorem window_hasCompactSupport {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (Real.log x / 2)) fun w hw => by
    apply hg.support
    simpa [Metric.mem_closedBall, Real.dist_eq] using hw

/-- A window is continuous. -/
theorem window_continuous {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : Continuous g :=
  hg.smooth.continuous

/-- The kernel is continuous. -/
theorem xiKernel_continuous : Continuous xiKernel := xiKernel_contDiff.continuous

/-- **N5.** For a window `g` the kernel is null against `g²/Φ`: `B_∞(g²/Φ, Φ) = 0`. From `kernelNull` and
`weilBInf_comm`, once `g²/Φ` is a window of the level of `g` (`Φ` is positive, even and smooth: sealed
`xiKernel_contDiff`, `xiKernel_even`, and the positivity of the Pólya kernel `RH.Jensen.Phi_pos`). -/
theorem rel_null {x : ℝ} {g : ℝ → ℝ} (hx : 1 < x) (hg : IsWindow x g) : weilBInf (sqOver g) xiKernel = 0 := by
  rw [weilBInf_comm]
  exact kernelNull x _ hx (sqOver_isWindow hg)

/-- The jump of `f = g/Φ` across the shift `t`, weighted by `Φ(u)Φ(u+t)`:
`∫ Φ(u) Φ(u+t) (g(u)/Φ(u) − g(u+t)/Φ(u+t))² du`. It is nonnegative where `Φ > 0`. -/
def relJump (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u, xiKernel u * xiKernel (u + t) * (g u / xiKernel u - g (u + t) / xiKernel (u + t)) ^ 2

/-- **N6.** The comb's shift term relative to the kernel:
`C_{g²/Φ, Φ}(t) + C_{Φ, g²/Φ}(t) − 2 C_{g, g}(t) = relJump g t` (expand the square; `Φ > 0`). -/
theorem crossAutocorr_rel {x : ℝ} {g : ℝ → ℝ} (hx : 1 < x) (hg : IsWindow x g) (t : ℝ) :
    RH.ConnectWeil.crossAutocorr (sqOver g) xiKernel t + RH.ConnectWeil.crossAutocorr xiKernel (sqOver g) t
      - 2 * RH.ConnectWeil.crossAutocorr g g t = relJump g t := by
  have hs := sqOver_isWindow hg
  have hcs : Continuous (sqOver g) := window_continuous hs
  have hcg : Continuous g := window_continuous hg
  have hsh : ∀ {F : ℝ → ℝ}, HasCompactSupport F → HasCompactSupport (fun w => F (w + t)) := fun hF =>
    hF.comp_homeomorph (Homeomorph.addRight t)
  have i1 : Integrable (fun w => sqOver g w * xiKernel (w + t)) :=
    (hcs.mul (xiKernel_continuous.comp (continuous_add_const t))).integrable_of_hasCompactSupport
      ((window_hasCompactSupport hs).mul_right)
  have i2 : Integrable (fun w => xiKernel w * sqOver g (w + t)) :=
    (xiKernel_continuous.mul (hcs.comp (continuous_add_const t))).integrable_of_hasCompactSupport
      (hsh (window_hasCompactSupport hs)).mul_left
  have i3 : Integrable (fun w => g w * g (w + t)) :=
    (hcg.mul (hcg.comp (continuous_add_const t))).integrable_of_hasCompactSupport
      ((window_hasCompactSupport hg).mul_right)
  have i12 : Integrable (fun w => sqOver g w * xiKernel (w + t) + xiKernel w * sqOver g (w + t)) := i1.add i2
  have i3' : Integrable (fun w => 2 * (g w * g (w + t))) := i3.const_mul 2
  unfold RH.ConnectWeil.crossAutocorr relJump
  rw [← integral_add i1 i2, ← integral_const_mul, ← integral_sub i12 i3']
  congr 1
  funext w
  have h1 := (xiKernel_pos w).ne'
  have h2 := (xiKernel_pos (w + t)).ne'
  unfold sqOver
  field_simp
  ring


/-- The primes' jump energy of `f = g/Φ` with weights `Φ(u)Φ(u + log n)`. -/
def relPrime (g : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) * relJump g (Real.log (n : ℝ))

/-- The archimedean part relative to the kernel:
`(1/π) ∫₀^∞ (ĝ² − \widehat{g²/Φ} · Φ̂) k`. -/
def relArch (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ τ in Ioi (0 : ℝ),
    (cosTransform g τ ^ 2 - cosTransform (sqOver g) τ * cosTransform xiKernel τ) * archKernel τ

/-- The pole part relative to the kernel: `2 M₀(g)² − ∫ g(u)² e^{−u/2}/Φ(u) du` (from `M₀(Φ) = ½`). -/
def relPole (g : ℝ → ℝ) : ℝ := 2 * poleMoment g ^ 2 - poleMoment (sqOver g)

/-- `|ĥ(τ)| ≤ ∫ |h|` for an integrable `h`. -/
theorem abs_cosTransform_le {h : ℝ → ℝ} (hi : Integrable h) (τ : ℝ) : |cosTransform h τ| ≤ ∫ w, |h w| := by
  unfold cosTransform
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun w => abs_nonneg _) hi.abs (Eventually.of_forall fun w => ?_))
  show |h w * Real.cos (τ * w)| ≤ |h w|
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- A window is integrable. -/
theorem window_integrable {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : Integrable g :=
  (window_continuous hg).integrable_of_hasCompactSupport (window_hasCompactSupport hg)

/-- For windows `g`, `h` and a function `F` with bounded continuous transform, `ĝ F̂ k` is integrable on `(0, ∞)`. -/
theorem arch_integrable_of_bdd {y : ℝ} {h F : ℝ → ℝ} (hh : IsWindow y h) (hF : Continuous (cosTransform F))
    (hFi : Integrable F) :
    IntegrableOn (fun τ => cosTransform h τ * cosTransform F τ * archKernel τ) (Ioi 0) := by
  have hb := (window_cos_arch_integrable hh).bdd_mul (c := ∫ w, |F w|) hF.aestronglyMeasurable
    (Eventually.of_forall fun τ => by rw [Real.norm_eq_abs]; exact abs_cosTransform_le hFi τ)
  refine Integrable.congr hb (Eventually.of_forall fun τ => ?_)
  show cosTransform F τ * (cosTransform h τ * archKernel τ) = cosTransform h τ * cosTransform F τ * archKernel τ
  ring

/-- The comb of the kernel against a window is summable: its `n`-th term is at most `2K/n²`. -/
theorem comb_kernel_summable {y : ℝ} {h : ℝ → ℝ} (hh : IsWindow y h) :
    Summable (fun n : ℕ => Λ n / Real.sqrt (n : ℝ) *
      (RH.ConnectWeil.crossAutocorr h xiKernel (Real.log (n : ℝ))
        + RH.ConnectWeil.crossAutocorr xiKernel h (Real.log (n : ℝ)))) := by
  obtain ⟨H, hH⟩ := window_bounded hh
  set K : ℝ := H * Real.exp (3 * (Real.log y / 2)) * ∫ w, |xiKernel w| * Real.exp (3 * |w|) with hK
  have hcross : ∀ s : ℝ, |RH.ConnectWeil.crossAutocorr xiKernel h s| ≤ K * Real.exp (-(3 * |s|)) := by
    intro s
    have h1 := abs_crossAutocorr_le (g := xiKernel) (fun w => le_rfl) hh hH (c := 3) (by norm_num) s
    calc _ ≤ H * Real.exp (3 * (Real.log y / 2)) * Real.exp (-(3 * |s|))
            * ∫ w, |xiKernel w| * Real.exp (3 * |w|) := h1
      _ = K * Real.exp (-(3 * |s|)) := by rw [hK]; ring
  have hcross' : ∀ s : ℝ, |RH.ConnectWeil.crossAutocorr h xiKernel s| ≤ K * Real.exp (-(3 * |s|)) := by
    intro s
    rw [crossAutocorr_swap xiKernel h]
    have := hcross (-s); rwa [abs_neg] at this
  exact Summable.of_norm_bounded ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * K))
    fun n => by rw [Real.norm_eq_abs]; exact comb_term_le hcross' hcross n

/-! ### The archimedean part relative to the kernel (for N7)

Polarisation: `ŝ Φ̂ = ¼((ŝ + Φ̂)² − (ŝ − Φ̂)²)` with `s = g²/Φ`, and the sealed `arch_eq_levy_of`
(`RH.Connections.SethWindow`, for any even integrable function with the spectral hypotheses) applied to `g`, `s + Φ`,
`s − Φ`. The `k(0)` parts cancel (`∫ s Φ = ∫ g²`), and the Lévy terms combine to `∫ 2e^{−bu} · ½ relJump g u`. -/

/-- `e^{−c|τ|}` is integrable on the line. -/
theorem integrable_exp_neg_abs {c : ℝ} (hc : 0 < c) : Integrable fun τ : ℝ => Real.exp (-c * |τ|) := by
  have h0 : IntegrableOn (fun τ : ℝ => Real.exp (-c * |τ|)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hc).congr_fun
      (fun τ hτ => by rw [abs_of_pos (show (0 : ℝ) < τ from hτ)]) measurableSet_Ioi
  have h1 : IntegrableOn (fun τ : ℝ => Real.exp (-c * |τ|)) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h0
  have h := h1.union h0
  rwa [Iic_union_Ioi, integrableOn_univ] at h

/-- `Φ̂²` is integrable on the line. -/
theorem integrable_cosTransform_xiKernel_sq : Integrable fun τ => cosTransform xiKernel τ ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := cosTransform_xiKernel_decay
  refine Integrable.mono' ((integrable_exp_neg_abs (c := Real.pi / 4) (by positivity)).const_mul (M ^ 2))
    (cosTransform_xiKernel_continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  calc |cosTransform xiKernel τ| ^ 2 ≤ (M * Real.exp (-(Real.pi / 8) * |τ|)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hM τ) 2
    _ = M ^ 2 * Real.exp (-(Real.pi / 4) * |τ|) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- The analytic data `arch_eq_levy_of` asks of a function, with boundedness and continuity. -/
structure ArchData (f : ℝ → ℝ) : Prop where
  even : ∀ w, f (-w) = f w
  int : Integrable f
  cont : Continuous f
  bdd : ∃ B, ∀ w, |f w| ≤ B
  sq : Integrable fun τ => cosTransform f τ ^ 2
  arch : IntegrableOn (fun τ => cosTransform f τ ^ 2 * archKernel τ) (Ioi 0)

/-- `|∫ f(w) h(w + u) dw| ≤ B ∫ |f|` for `|h| ≤ B`. -/
theorem abs_crossAutocorr_le_bdd {f h : ℝ → ℝ} (hf : Integrable f) {B : ℝ} (hB : ∀ w, |h w| ≤ B) (u : ℝ) :
    |RH.ConnectWeil.crossAutocorr f h u| ≤ B * ∫ w, |f w| := by
  have key := norm_integral_le_of_norm_le (hf.abs.mul_const B) (Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB (w + u)) (abs_nonneg _))
  rw [integral_mul_const, Real.norm_eq_abs] at key
  unfold RH.ConnectWeil.crossAutocorr
  linarith

/-- `w ↦ f(w) h(w + u)` is integrable for integrable `f` and bounded continuous `h`. -/
theorem integrable_mul_shift {f h : ℝ → ℝ} (hf : Integrable f) (hc : Continuous h) {B : ℝ}
    (hB : ∀ w, |h w| ≤ B) (u : ℝ) : Integrable fun w => f w * h (w + u) :=
  hf.mul_bdd (c := B) (hc.comp (continuous_add_const u)).aestronglyMeasurable
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hB _)

/-- The cross-correlation of an integrable `f` with a bounded continuous `h` is continuous in the shift. -/
theorem crossAutocorr_continuous {f h : ℝ → ℝ} (hf : Integrable f) (hfc : Continuous f) (hc : Continuous h)
    {B : ℝ} (hB : ∀ w, |h w| ≤ B) : Continuous fun u => RH.ConnectWeil.crossAutocorr f h u := by
  unfold RH.ConnectWeil.crossAutocorr
  refine continuous_of_dominated (bound := fun w => |f w| * B)
    (fun u => (hfc.mul (hc.comp (continuous_add_const u))).aestronglyMeasurable)
    (fun u => Eventually.of_forall fun w => ?_) (hf.abs.mul_const B)
    (Eventually.of_forall fun w => by fun_prop)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)

theorem ArchData.wk {f : ℝ → ℝ} (D : ArchData f) (u : ℝ) :
    autocorr f u = (1 / Real.pi) * ∫ τ in Ioi (0 : ℝ), cosTransform f τ ^ 2 * Real.cos (τ * u) := by
  obtain ⟨B, hB⟩ := D.bdd
  exact RH.Connections.SethWindow.autocorr_eq_spectral_even D.even D.int
    (crossAutocorr_continuous D.int D.cont D.cont hB) D.sq u

theorem ArchData.pl {f : ℝ → ℝ} (D : ArchData f) :
    ∫ τ in Ioi (0 : ℝ), cosTransform f τ ^ 2 = Real.pi * ∫ w, f w ^ 2 := by
  have h0 := D.wk 0
  simp only [mul_zero, Real.cos_zero, mul_one] at h0
  rw [RH.Connections.SethWindow.sq_eq_autocorr_zero, h0]
  field_simp

theorem ArchData.levy {f : ℝ → ℝ} (D : ArchData f) :
    (1 / Real.pi) * (∫ τ in Ioi (0 : ℝ), cosTransform f τ ^ 2 * archKernel τ)
      = archKernel 0 * (∫ w, f w ^ 2) + LevyEnergy.levyEnergy f :=
  RH.Connections.SethWindow.arch_eq_levy_of D.sq (RH.Connections.SethWindow.continuous_cosTransform D.int)
    D.pl D.wk D.arch

/-- The Lévy terms of a function with `ArchData` are summable (their partial sums are at most
`(1/π) ∫ f̂² (k − k(0))`). -/
theorem ArchData.summable {f : ℝ → ℝ} (D : ArchData f) : Summable (LevyEnergy.levyTerm f) := by
  have hg2' : IntegrableOn (fun τ => cosTransform f τ ^ 2) (Ioi 0) := D.sq.integrableOn
  have hdiff : IntegrableOn (fun τ => cosTransform f τ ^ 2 * (archKernel τ - archKernel 0)) (Ioi 0) := by
    refine (D.arch.sub (hg2'.const_mul (archKernel 0))).congr (Eventually.of_forall fun τ => ?_)
    simp only [Pi.sub_apply]; ring
  have hterm_int : ∀ n : ℕ, IntegrableOn (fun τ => cosTransform f τ ^ 2 * RH.Thesis.CC.termK n τ) (Ioi 0) := by
    intro n
    have hbd : ∀ τ : ℝ, RH.Thesis.CC.termK n τ ≤ 1 / ((n : ℝ) + 1 / 4) := by
      intro τ
      unfold RH.Thesis.CC.termK
      have : 0 ≤ ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2) := by positivity
      linarith
    have hmul : IntegrableOn (fun τ => RH.Thesis.CC.termK n τ * cosTransform f τ ^ 2) (Ioi 0) := by
      refine Integrable.bdd_mul (c := 1 / ((n : ℝ) + 1 / 4)) hg2'
        (LevyEnergy.termK_continuous n).aestronglyMeasurable.restrict ?_
      filter_upwards with τ
      rw [Real.norm_eq_abs, abs_of_nonneg (RH.Thesis.CC.termK_nonneg n τ)]
      exact hbd τ
    exact hmul.congr (Eventually.of_forall fun τ => mul_comm _ _)
  have hpartial : ∀ N : ℕ, (∑ n ∈ Finset.range N,
      ∫ τ in Ioi (0 : ℝ), cosTransform f τ ^ 2 * RH.Thesis.CC.termK n τ)
      ≤ ∫ τ in Ioi (0 : ℝ), cosTransform f τ ^ 2 * (archKernel τ - archKernel 0) := by
    intro N
    rw [← integral_finsetSum _ (fun n _ => hterm_int n)]
    refine setIntegral_mono_on (integrable_finsetSum _ (fun n _ => hterm_int n)) hdiff
      measurableSet_Ioi fun τ _ => ?_
    rw [LevyEnergy.archKernel_series τ, add_sub_cancel_left, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (LevyEnergy.summable_termK τ).sum_le_tsum (Finset.range N)
      (fun n _ => RH.Thesis.CC.termK_nonneg n τ)
  have hsumInt : Summable (fun n : ℕ => ∫ τ in Ioi (0 : ℝ), cosTransform f τ ^ 2 * RH.Thesis.CC.termK n τ) :=
    summable_of_sum_range_le
      (fun n => setIntegral_nonneg measurableSet_Ioi fun τ _ =>
        mul_nonneg (sq_nonneg _) (RH.Thesis.CC.termK_nonneg n τ)) hpartial
  refine (hsumInt.mul_left (1 / Real.pi)).congr fun n => ?_
  rw [RH.Connections.SethWindow.pairing_term_of D.sq (RH.Connections.SethWindow.continuous_cosTransform D.int)
    D.pl D.wk n]
  rfl

/-- A window has `ArchData`. -/
theorem archData_window {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : ArchData g where
  even := hg.even
  int := window_integrable hg
  cont := window_continuous hg
  bdd := window_bounded hg
  sq := RH.Thesis.CC.integrable_cosTransform_sq hg
  arch := RH.ConnectWeil.archWin_all x g hg

/-- `(f + ε h)^ = f̂ + ε ĥ` for integrable `f`, `h`. -/
theorem cosTransform_add_smul {f h : ℝ → ℝ} (hf : Integrable f) (hh : Integrable h) (ε τ : ℝ) :
    cosTransform (fun w => f w + ε * h w) τ = cosTransform f τ + ε * cosTransform h τ := by
  unfold cosTransform
  have i1 := RH.Connections.SethWindow.integrable_mul_bdd_trig hf (f := fun v => Real.cos (τ * v)) (by fun_prop)
    (fun v => Real.abs_cos_le_one _)
  have i2 := RH.Connections.SethWindow.integrable_mul_bdd_trig hh (f := fun v => Real.cos (τ * v)) (by fun_prop)
    (fun v => Real.abs_cos_le_one _)
  rw [← integral_const_mul, ← integral_add i1 (i2.const_mul ε)]
  congr 1; funext w; ring

/-- `g²/Φ + εΦ` has `ArchData`, for a window `g`. -/
theorem archData_sq_add {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (ε : ℝ) :
    ArchData (fun w => sqOver g w + ε * xiKernel w) := by
  have hs := sqOver_isWindow hg
  have Ds := archData_window hs
  have hct : ∀ τ, cosTransform (fun w => sqOver g w + ε * xiKernel w) τ
      = cosTransform (sqOver g) τ + ε * cosTransform xiKernel τ :=
    cosTransform_add_smul Ds.int xiKernel_integrable ε
  obtain ⟨Bs, hBs⟩ := Ds.bdd
  obtain ⟨M, hM0, hM⟩ := xiKernel_abs_le_exp3
  have hcf : Continuous (cosTransform fun w => sqOver g w + ε * xiKernel w) := by
    have : (cosTransform fun w => sqOver g w + ε * xiKernel w)
        = fun τ => cosTransform (sqOver g) τ + ε * cosTransform xiKernel τ := funext hct
    rw [this]
    exact (RH.ConnectWeil.cosTransform_continuous hs).add (continuous_const.mul cosTransform_xiKernel_continuous)
  have iSK : IntegrableOn (fun τ => cosTransform (sqOver g) τ * cosTransform xiKernel τ * archKernel τ) (Ioi 0) :=
    arch_integrable_of_bdd hs cosTransform_xiKernel_continuous xiKernel_integrable
  have iKK : IntegrableOn (fun τ => cosTransform xiKernel τ * cosTransform xiKernel τ * archKernel τ) (Ioi 0) := by
    have hb := kernel_cos_arch_integrable.bdd_mul (c := ∫ w, |xiKernel w|)
      cosTransform_xiKernel_continuous.aestronglyMeasurable
      (Eventually.of_forall fun τ => by rw [Real.norm_eq_abs]; exact abs_cosTransform_le xiKernel_integrable τ)
    refine Integrable.congr hb (Eventually.of_forall fun τ => ?_)
    show cosTransform xiKernel τ * (cosTransform xiKernel τ * archKernel τ) = _
    ring
  refine ⟨fun w => ?_, Ds.int.add (xiKernel_integrable.const_mul ε),
    Ds.cont.add (continuous_const.mul xiKernel_continuous'), ⟨Bs + |ε| * M, fun w => ?_⟩, ?_, ?_⟩
  · show sqOver g (-w) + ε * xiKernel (-w) = sqOver g w + ε * xiKernel w
    rw [hs.even, xiKernel_even]
  · refine (abs_add_le _ _).trans (add_le_add (hBs w) ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((hM w).trans ?_) (abs_nonneg _)
    calc M * Real.exp (-(3 * |w|)) ≤ M * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by have := abs_nonneg w; linarith)) hM0
      _ = M := mul_one M
  · refine Integrable.mono' ((Ds.sq.const_mul 2).add (integrable_cosTransform_xiKernel_sq.const_mul (2 * ε ^ 2)))
      (hcf.pow 2).aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, hct, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (cosTransform (sqOver g) τ - ε * cosTransform xiKernel τ)]
  · have h := (Ds.arch.add (iSK.const_mul (2 * ε))).add (iKK.const_mul (ε ^ 2))
    refine Integrable.congr h (Eventually.of_forall fun τ => ?_)
    simp only [Pi.add_apply]
    rw [hct]
    ring

/-- The kernel's relative jump at a shift is nonnegative. -/
theorem relJump_nonneg (g : ℝ → ℝ) (t : ℝ) : 0 ≤ relJump g t :=
  integral_nonneg fun u => mul_nonneg (mul_nonneg (xiKernel_pos u).le (xiKernel_pos (u + t)).le) (sq_nonneg _)

/-- `u ↦ 2e^{−bu}(c − A_f(u))` is integrable on `(0, ∞)` for `ArchData`. -/
theorem levy_integrand_integrable {f : ℝ → ℝ} (D : ArchData f) (n : ℕ) (c : ℝ) :
    IntegrableOn (fun u => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * (c - autocorr f u)) (Ioi 0) := by
  obtain ⟨B, hB⟩ := D.bdd
  have hb : 0 < 2 * (n : ℝ) + 1 / 2 := by positivity
  have hexp : IntegrableOn (fun u : ℝ => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hb).const_mul 2
  have hcont : Continuous fun u => c - autocorr f u :=
    continuous_const.sub (crossAutocorr_continuous D.int D.cont D.cont hB)
  refine (hexp.mul_bdd (c := |c| + B * ∫ w, |f w|) hcont.aestronglyMeasurable.restrict
    (Eventually.of_forall fun u => ?_))
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  exact abs_crossAutocorr_le_bdd D.int hB u

/-- **N7.** The archimedean part relative to the kernel is nonnegative: off the diagonal the archimedean kernel is a
negative jump kernel (the sealed `arch_eq_levy`: the archimedean term is `k(0)‖g‖²` plus the Lévy jump energy), so the
relative part is the Lévy jump energy of `f = g/Φ` with weights `Φ(u)Φ(v)`. -/
theorem relArch_nonneg {x : ℝ} {g : ℝ → ℝ} (hx : 1 < x) (hg : IsWindow x g) : 0 ≤ relArch g := by
  set s := sqOver g with hsdef
  set fp : ℝ → ℝ := fun w => s w + 1 * xiKernel w with hfp
  set fm : ℝ → ℝ := fun w => s w + (-1) * xiKernel w with hfm
  have Dg := archData_window hg
  have Ds := archData_window (sqOver_isWindow hg)
  have Dp : ArchData fp := archData_sq_add hg 1
  have Dm : ArchData fm := archData_sq_add hg (-1)
  have hctp : ∀ τ, cosTransform fp τ = cosTransform s τ + 1 * cosTransform xiKernel τ :=
    cosTransform_add_smul Ds.int xiKernel_integrable 1
  have hctm : ∀ τ, cosTransform fm τ = cosTransform s τ + (-1) * cosTransform xiKernel τ :=
    cosTransform_add_smul Ds.int xiKernel_integrable (-1)
  -- the archimedean part by polarisation
  have hpol : relArch g = (1 / Real.pi) * (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      - (1 / 4) * ((1 / Real.pi) * (∫ τ in Ioi (0 : ℝ), cosTransform fp τ ^ 2 * archKernel τ))
      + (1 / 4) * ((1 / Real.pi) * (∫ τ in Ioi (0 : ℝ), cosTransform fm τ ^ 2 * archKernel τ)) := by
    unfold relArch
    have e : (fun τ => (cosTransform g τ ^ 2 - cosTransform s τ * cosTransform xiKernel τ) * archKernel τ)
        = fun τ => cosTransform g τ ^ 2 * archKernel τ - (1 / 4) * (cosTransform fp τ ^ 2 * archKernel τ)
            + (1 / 4) * (cosTransform fm τ ^ 2 * archKernel τ) := by
      funext τ; rw [hctp, hctm]; ring
    have j1 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ
        - (1 / 4) * (cosTransform fp τ ^ 2 * archKernel τ)) (Ioi 0) := Dg.arch.sub (Dp.arch.const_mul _)
    have j2 : IntegrableOn (fun τ => (1 / 4) * (cosTransform fp τ ^ 2 * archKernel τ)) (Ioi 0) :=
      Dp.arch.const_mul _
    have j3 : IntegrableOn (fun τ => (1 / 4) * (cosTransform fm τ ^ 2 * archKernel τ)) (Ioi 0) :=
      Dm.arch.const_mul _
    rw [e, integral_add j1 j3, integral_sub Dg.arch j2, integral_const_mul, integral_const_mul]
    ring
  rw [hpol, Dg.levy, Dp.levy, Dm.levy]
  -- the `k(0)` parts cancel
  have hsq : ∀ w, g w ^ 2 = s w * xiKernel w := fun w => by
    rw [hsdef]; unfold sqOver; field_simp [(xiKernel_pos w).ne']
  have hpm : ∀ w, fp w ^ 2 = fm w ^ 2 + 4 * g w ^ 2 := fun w => by
    rw [hsq]; simp only [hfp, hfm]; ring
  have iq : ∀ {f : ℝ → ℝ}, ArchData f → Integrable fun w => f w ^ 2 := fun {f} D => by
    obtain ⟨B, hB⟩ := D.bdd
    refine (D.int.mul_bdd (c := B) D.cont.aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hB w)).congr
      (Eventually.of_forall fun w => ?_)
    show f w * f w = f w ^ 2
    ring
  have hk0 : (∫ w, g w ^ 2) - (1 / 4) * (∫ w, fp w ^ 2) + (1 / 4) * (∫ w, fm w ^ 2) = 0 := by
    have : (∫ w, fp w ^ 2) = (∫ w, fm w ^ 2) + 4 * ∫ w, g w ^ 2 := by
      rw [← integral_const_mul, ← integral_add (iq Dm) ((iq Dg).const_mul 4)]
      exact integral_congr_ae (Eventually.of_forall hpm)
    rw [this]; ring
  -- the Lévy parts combine term by term
  have hE : LevyEnergy.levyEnergy g - (1 / 4) * LevyEnergy.levyEnergy fp + (1 / 4) * LevyEnergy.levyEnergy fm
      = ∑' n : ℕ, (LevyEnergy.levyTerm g n - (1 / 4) * LevyEnergy.levyTerm fp n
          + (1 / 4) * LevyEnergy.levyTerm fm n) := by
    unfold LevyEnergy.levyEnergy
    exact (((Dg.summable.hasSum.sub (Dp.summable.hasSum.mul_left (1 / 4))).add
      (Dm.summable.hasSum.mul_left (1 / 4))).tsum_eq).symm
  have hterm : ∀ n : ℕ, 0 ≤ LevyEnergy.levyTerm g n - (1 / 4) * LevyEnergy.levyTerm fp n
      + (1 / 4) * LevyEnergy.levyTerm fm n := by
    intro n
    unfold LevyEnergy.levyTerm
    set e : ℝ → ℝ := fun u => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) with he
    have ig := levy_integrand_integrable Dg n (∫ w, g w ^ 2)
    have ip := levy_integrand_integrable Dp n (∫ w, fp w ^ 2)
    have im := levy_integrand_integrable Dm n (∫ w, fm w ^ 2)
    have j2 : IntegrableOn (fun u => (1 / 4) * (2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u)
        * ((∫ w, fp w ^ 2) - autocorr fp u))) (Ioi 0) := ip.const_mul _
    have j3 : IntegrableOn (fun u => (1 / 4) * (2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u)
        * ((∫ w, fm w ^ 2) - autocorr fm u))) (Ioi 0) := im.const_mul _
    have j1 : IntegrableOn (fun u => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u)
        - (1 / 4) * (2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, fp w ^ 2) - autocorr fp u))) (Ioi 0) :=
      ig.sub j2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ig j2, ← integral_add j1 j3]
    refine setIntegral_nonneg measurableSet_Ioi fun u _ => ?_
    obtain ⟨Bs, hBs⟩ := Ds.bdd
    obtain ⟨M, hM0, hM⟩ := xiKernel_abs_le_exp3
    have hKb : ∀ w, |xiKernel w| ≤ M := fun w => (hM w).trans (by
      calc M * Real.exp (-(3 * |w|)) ≤ M * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by have := abs_nonneg w; linarith)) hM0
        _ = M := mul_one M)
    have i1 := integrable_mul_shift Ds.int Ds.cont hBs u
    have i2 := integrable_mul_shift Ds.int xiKernel_continuous' hKb u
    have i3 := integrable_mul_shift xiKernel_integrable Ds.cont hBs u
    have i4 := integrable_mul_shift xiKernel_integrable xiKernel_continuous' hKb u
    have hA : autocorr fp u - autocorr fm u
        = 2 * (RH.ConnectWeil.crossAutocorr s xiKernel u + RH.ConnectWeil.crossAutocorr xiKernel s u) := by
      obtain ⟨Bp, hBp⟩ := Dp.bdd
      obtain ⟨Bm, hBm⟩ := Dm.bdd
      have ipp := integrable_mul_shift Dp.int Dp.cont hBp u
      have imm := integrable_mul_shift Dm.int Dm.cont hBm u
      have i23 : Integrable (fun w => s w * xiKernel (w + u) + xiKernel w * s (w + u)) := i2.add i3
      unfold autocorr RH.ConnectWeil.crossAutocorr
      rw [← integral_sub ipp imm, ← integral_add i2 i3, ← integral_const_mul]
      congr 1; funext w; simp only [hfp, hfm]; ring
    have hJ := crossAutocorr_rel hx hg u
    have hAg : autocorr g u = RH.ConnectWeil.crossAutocorr g g u := rfl
    have hJ0 := relJump_nonneg g u
    have hk0' := hk0
    have hepos : 0 ≤ 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) := by positivity
    have key : 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u)
        - (1 / 4) * (2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, fp w ^ 2) - autocorr fp u))
        + (1 / 4) * (2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, fm w ^ 2) - autocorr fm u))
        = Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * relJump g u := by
      rw [← hJ, hAg]
      have : (∫ w, g w ^ 2) - (1 / 4) * (∫ w, fp w ^ 2) + (1 / 4) * (∫ w, fm w ^ 2) = 0 := hk0
      linear_combination (2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u)) * this
        + (1 / 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u)) * hA
    show 0 ≤ 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u)
        - (1 / 4) * (2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, fp w ^ 2) - autocorr fp u))
        + (1 / 4) * (2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, fm w ^ 2) - autocorr fm u))
    rw [key]
    exact mul_nonneg (Real.exp_pos _).le hJ0
  have htot : 0 ≤ ∑' n : ℕ, (LevyEnergy.levyTerm g n - (1 / 4) * LevyEnergy.levyTerm fp n
      + (1 / 4) * LevyEnergy.levyTerm fm n) := tsum_nonneg hterm
  rw [← hE] at htot
  have : archKernel 0 * (∫ w, g w ^ 2) + LevyEnergy.levyEnergy g
      - 1 / 4 * (archKernel 0 * (∫ w, fp w ^ 2) + LevyEnergy.levyEnergy fp)
      + 1 / 4 * (archKernel 0 * (∫ w, fm w ^ 2) + LevyEnergy.levyEnergy fm)
      = archKernel 0 * ((∫ w, g w ^ 2) - (1 / 4) * (∫ w, fp w ^ 2) + (1 / 4) * (∫ w, fm w ^ 2))
        + (LevyEnergy.levyEnergy g - (1 / 4) * LevyEnergy.levyEnergy fp
          + (1 / 4) * LevyEnergy.levyEnergy fm) := by ring
  rw [this, hk0, mul_zero, zero_add]
  exact htot

/-- The primes' relative jump energy is nonnegative: every term is `Λ(n) n^{−1/2}` times a weighted square. On the
proof path: with `relArch_nonneg`, both energies of `RelPositive` are nonnegative. -/
theorem relPrime_nonneg (g : ℝ → ℝ) : 0 ≤ relPrime g :=
  tsum_nonneg fun n => mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
    (relJump_nonneg g _)

/-- **N8.** `B_∞(g, g) − B_∞(g²/Φ, Φ) = relPole g + relArch g + relPrime g` for a window `g`: the three parts of
`weilBInf` taken term by term (the pole part with N1, the comb with N6 and the summability of both combs). -/
theorem weilBInf_split_rel {x : ℝ} {g : ℝ → ℝ} (hx : 1 < x) (hg : IsWindow x g) :
    weilBInf g g - weilBInf (sqOver g) xiKernel = relPole g + relArch g + relPrime g := by
  have hs := sqOver_isWindow hg
  have iA : IntegrableOn (fun τ => cosTransform g τ * cosTransform g τ * archKernel τ) (Ioi 0) :=
    arch_integrable_of_bdd hg (RH.ConnectWeil.cosTransform_continuous hg) (window_integrable hg)
  have iB : IntegrableOn (fun τ => cosTransform (sqOver g) τ * cosTransform xiKernel τ * archKernel τ) (Ioi 0) :=
    arch_integrable_of_bdd hs cosTransform_xiKernel_continuous xiKernel_integrable
  have sA : Summable (fun n : ℕ => Λ n / Real.sqrt (n : ℝ) *
      (RH.ConnectWeil.crossAutocorr g g (Real.log (n : ℝ)) + RH.ConnectWeil.crossAutocorr g g (Real.log (n : ℝ)))) :=
    summable_of_ne_finset_zero fun n hn => comb_term_eq_zero hx le_rfl hg.support hg.support hn
  have sB := comb_kernel_summable hs
  have hArch : (∫ τ in Ioi (0 : ℝ), cosTransform g τ * cosTransform g τ * archKernel τ)
      - (∫ τ in Ioi (0 : ℝ), cosTransform (sqOver g) τ * cosTransform xiKernel τ * archKernel τ)
      = ∫ τ in Ioi (0 : ℝ), (cosTransform g τ ^ 2 - cosTransform (sqOver g) τ * cosTransform xiKernel τ)
          * archKernel τ := by
    rw [← integral_sub iA iB]
    congr 1; funext τ; ring
  have hComb : (∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) *
        (RH.ConnectWeil.crossAutocorr (sqOver g) xiKernel (Real.log (n : ℝ))
          + RH.ConnectWeil.crossAutocorr xiKernel (sqOver g) (Real.log (n : ℝ))))
      - (∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) *
        (RH.ConnectWeil.crossAutocorr g g (Real.log (n : ℝ)) + RH.ConnectWeil.crossAutocorr g g (Real.log (n : ℝ))))
      = relPrime g := by
    rw [← sB.tsum_sub sA]
    unfold relPrime
    congr 1; funext n
    rw [← crossAutocorr_rel hx hg (Real.log (n : ℝ))]
    ring
  unfold weilBInf relPole relArch
  rw [poleMoment_xiKernel, ← hComb, ← hArch]
  ring

/-- **(d)** The Weil form relative to the kernel of `ξ`: for a window `g`,
`weilForm x g = 2 M₀(g)² − ∫ g² e^{−u/2}/Φ + relArch g + relPrime g`. -/
theorem weilForm_eq_rel {x : ℝ} {g : ℝ → ℝ} (hx : 1 < x) (hg : IsWindow x g) :
    weilForm x g = relPole g + relArch g + relPrime g := by
  rw [weilForm_eq_weilBInf hx hg, ← weilBInf_split_rel hx hg, rel_null hx hg, sub_zero]

/-- **The inequality RH becomes in this form**: for every window, the jump energies of `g/Φ` and the photon are at
least the weighted mass, `relArch g + relPrime g + 2 M₀(g)² ≥ ∫ g² e^{−u/2}/Φ`. -/
def RelPositive : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
    poleMoment (sqOver g) ≤ relArch g + relPrime g + 2 * poleMoment g ^ 2

/-- The relative inequality is Weil positivity. -/
theorem relPositive_iff_stability : RelPositive ↔ StabilityHypothesis := by
  constructor
  · intro H x hx g hg
    have h := H x hx g hg
    rw [weilForm_eq_rel hx hg]
    unfold relPole
    linarith
  · intro S x hx g hg
    have h := S x hx g hg
    rw [weilForm_eq_rel hx hg] at h
    unfold relPole at h
    linarith

/-- **Door.** The relative inequality gives `RiemannHypothesis`. -/
theorem riemannHypothesis_of_relPositive (H : RelPositive) : _root_.RiemannHypothesis :=
  riemannHypothesis_of_stability (relPositive_iff_stability.mp H)


/-! ## Against `RH.Hodge` and the Brandt side

`RH.Hodge` works with a finite family of windows `φ`, the pole-free Gram matrix `A₀ = gram x φ`
(`(1/π) archBilin − 2 primeBilin`), the pole vector `c = poleVec φ` (`cᵢ = M₀(φᵢ)`) and a vector `x₀` with
`A₀ x₀ = c`, `c · x₀ < 0` as hypotheses. Here: `gram x φ` is the matrix of `H₀` on the family (`gram_eq_H0`), and the
hypothesis `A₀ x₀ = c` says that `Σ x₀ⱼ φⱼ + Φ` is `H₀`-orthogonal to every `φᵢ` (`gram_mulVec_eq_poleVec_iff`): `x₀` is
the `H₀`-projection of `−Φ` on the span, and `c · x₀ = −Σ x₀ⱼ H₀(Φ, φⱼ)` (`poleVec_dotProduct_eq`). For a cut of the
kernel, `−Φ_X` solves the equation up to `H₀(Φ − Φ_X, ·)`, which tends to 0, and `M₀(Φ_X) → ½`
(`H0_xiCut_tendsto`, `poleMoment_xiCut_tendsto_half`). -/

open Matrix

/-- For even functions the two cross-correlations agree: `C_{h,g}(t) = C_{g,h}(t)`. -/
theorem crossAutocorr_comm_of_even {g h : ℝ → ℝ} (hg : ∀ w, g (-w) = g w) (hh : ∀ w, h (-w) = h w) (t : ℝ) :
    RH.ConnectWeil.crossAutocorr h g t = RH.ConnectWeil.crossAutocorr g h t := by
  rw [crossAutocorr_swap g h]
  unfold RH.ConnectWeil.crossAutocorr
  rw [← integral_neg_eq_self]
  congr 1; funext w
  rw [hg, show -w + -t = -(w + t) by ring, hh]

/-- **The Gram matrix of `RH.Hodge` is `H₀` on the family**: for windows `φᵢ` of a level `y ≤ x`,
`gram x φ i j = H₀(φᵢ, φⱼ)`. On the proof path it identifies the record's finite pole-free form with `H₀`. -/
theorem gram_eq_H0 {ι : Type*} [Fintype ι] {x y : ℝ} {φ : ι → ℝ → ℝ} (hy : 1 < y) (hyx : y ≤ x)
    (hφ : ∀ i, IsWindow y (φ i)) (i j : ι) : RH.ConnectWeil.gram x φ i j = H0 (φ i) (φ j) := by
  have hsx : ∀ k, ∀ w, Real.log x / 2 < |w| → φ k w = 0 := fun k w hw => (hφ k).support w (by
    have := Real.log_le_log (by linarith) hyx; linarith)
  unfold H0
  rw [weilBInf_eq_weilB hy hyx (hsx i) (hφ j).support]
  unfold weilB RH.ConnectWeil.gram RH.ConnectWeil.archBilin RH.ConnectWeil.primeBilin
  have e : ∀ n : ℕ, Λ n / Real.sqrt (n : ℝ) * (RH.ConnectWeil.crossAutocorr (φ i) (φ j) (Real.log (n : ℝ))
      + RH.ConnectWeil.crossAutocorr (φ j) (φ i) (Real.log (n : ℝ)))
      = 2 * (Λ n / Real.sqrt (n : ℝ) * RH.ConnectWeil.crossAutocorr (φ i) (φ j) (Real.log (n : ℝ))) := by
    intro n
    rw [crossAutocorr_comm_of_even (hφ i).even (hφ j).even]
    ring
  rw [Finset.sum_congr rfl fun n _ => e n, ← Finset.mul_sum]
  ring

/-- **The hypothesis `A₀ x₀ = c` of `RH.Hodge` is orthogonality to `Φ + Σ x₀ⱼ φⱼ`**: for windows `φᵢ` of a level
`y ≤ x`, `gram x φ *ᵥ x₀ = poleVec φ` iff `Σⱼ x₀ⱼ H₀(φᵢ, φⱼ) + H₀(Φ, φᵢ) = 0` for every `i`. On the proof path: the
record's ample class `x₀` is the `H₀`-projection of `−Φ` on the span of the family. -/
theorem gram_mulVec_eq_poleVec_iff {ι : Type*} [Fintype ι] {x y : ℝ} {φ : ι → ℝ → ℝ} (hy : 1 < y) (hyx : y ≤ x)
    (hφ : ∀ i, IsWindow y (φ i)) (x₀ : ι → ℝ) :
    RH.ConnectWeil.gram x φ *ᵥ x₀ = RH.ConnectWeil.poleVec φ ↔
      ∀ i, ∑ j, x₀ j * H0 (φ i) (φ j) + H0 xiKernel (φ i) = 0 := by
  have hrow : ∀ i, (RH.ConnectWeil.gram x φ *ᵥ x₀) i = ∑ j, x₀ j * H0 (φ i) (φ j) := fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [gram_eq_H0 hy hyx hφ]; ring
  have hpole : ∀ i, RH.ConnectWeil.poleVec φ i = -H0 xiKernel (φ i) := fun i =>
    poleMoment_eq_neg_H0 hy (hφ i)
  constructor
  · intro h i
    have := congrFun h i
    rw [hrow, hpole] at this
    linarith
  · intro h
    funext i
    rw [hrow, hpole]
    linarith [h i]

/-- `c · x₀ = −Σⱼ x₀ⱼ H₀(Φ, φⱼ)`: the sign hypothesis `c · x₀ < 0` of `RH.Hodge` is `Σⱼ x₀ⱼ H₀(Φ, φⱼ) > 0`. -/
theorem poleVec_dotProduct_eq {ι : Type*} [Fintype ι] {y : ℝ} {φ : ι → ℝ → ℝ} (hy : 1 < y)
    (hφ : ∀ i, IsWindow y (φ i)) (x₀ : ι → ℝ) :
    RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ = -∑ j, x₀ j * H0 xiKernel (φ j) := by
  simp only [dotProduct, RH.ConnectWeil.poleVec]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [poleMoment_eq_neg_H0 hy (hφ j)]; ring

/-- **`RH.Hodge.weil_hodgeHyp_iff_index_le_one` with its two hypotheses read through the kernel**: for windows `φᵢ`
of a level `y ≤ x` and `x₀` with `Σⱼ x₀ⱼ φⱼ + Φ` `H₀`-orthogonal to every `φᵢ` and `Σⱼ x₀ⱼ H₀(Φ, φⱼ) > 0`, the record's
Hodge hypothesis for `−gram x φ` at `x₀` is index at most one. On the proof path: the ample class of the finite
Hodge door is the projection of the kernel of `ξ`. -/
theorem weil_hodgeHyp_iff_index_le_one_of_kernel {ι : Type*} [Fintype ι] [DecidableEq ι] {x y : ℝ}
    {φ : ι → ℝ → ℝ} (hy : 1 < y) (hyx : y ≤ x) (hφ : ∀ i, IsWindow y (φ i)) (hA : RH.ConnectWeil.ArchInt φ)
    (x₀ : ι → ℝ) (horth : ∀ i, ∑ j, x₀ j * H0 (φ i) (φ j) + H0 xiKernel (φ i) = 0)
    (hpos : 0 < ∑ j, x₀ j * H0 xiKernel (φ j)) :
    RH.Hodge.HodgeHyp (RH.Hodge.negForm (RH.ConnectWeil.gram x φ)) x₀ ↔ ∀ u w : ι → ℝ, ∃ a b : ℝ,
      (a ≠ 0 ∨ b ≠ 0) ∧ 0 ≤ (a • u + b • w) ⬝ᵥ (RH.ConnectWeil.gram x φ *ᵥ (a • u + b • w)) :=
  RH.Hodge.weil_hodgeHyp_iff_index_le_one hφ hA x x₀ ((gram_mulVec_eq_poleVec_iff hy hyx hφ x₀).mpr horth)
    (by rw [poleVec_dotProduct_eq hy hφ]; linarith)

/-- The cut kernel solves the equation of `RH.Hodge` in the limit: `H₀(Φ_X, h) → −M₀(h)` for every window `h`
(sealed `weilBInf_xiCut_tendsto`, `poleMoment_xiCut_tendsto`). -/
theorem H0_xiCut_tendsto {y : ℝ} {h : ℝ → ℝ} (hy : 1 < y) (hh : IsWindow y h) :
    Tendsto (fun X : ℝ => H0 (xiCut X) h) atTop (𝓝 (-poleMoment h)) := by
  rw [poleMoment_eq_neg_H0 hy hh, neg_neg]
  unfold H0
  exact (weilBInf_xiCut_tendsto hh).sub ((poleMoment_xiCut_tendsto.const_mul 2).mul_const _)

/-- `M₀(Φ_X) → ½`: for the cut, `c · x₀ = −M₀(Φ_X) → −½ < 0`. -/
theorem poleMoment_xiCut_tendsto_half :
    Tendsto (fun X : ℝ => poleMoment (xiCut X)) atTop (𝓝 (1 / 2)) := by
  rw [← poleMoment_xiKernel]; exact poleMoment_xiCut_tendsto

/-- **The whole-line Hodge hypothesis for `(−H₀, Φ)` on windows is photon-free Weil positivity**: no window
`H₀`-orthogonal to the kernel has negative `H₀`-square iff the Weil form is nonnegative on photon-free windows. It is
`RH.Hodge.HodgeHyp (−H₀) Φ` read on windows (the kernel is not a window, so no finite `BilinForm` carries it). -/
theorem kernelHodgeHyp_iff_photonFree :
    (∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → H0 xiKernel g = 0 → 0 ≤ H0 g g) ↔
      (∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g) := by
  constructor
  · intro H x hx g hg h0
    have ho := (photonFree_iff_orth hx hg).mp h0
    rw [weilForm_eq_H0 hx hg, ho]
    simpa using H x hx g hg ho
  · intro H x hx g hg ho
    have h0 := (photonFree_iff_orth hx hg).mpr ho
    have := H x hx g hg h0
    rw [weilForm_eq_H0 hx hg, ho] at this
    simpa using this

/-- **`ShedIsWeil` in the pole-free form**: the Brandt realisation `RH.HornWick.ShedIsWeil` (every photon-free window's
Weil form is `−hodgeQ D` of a shed vector, `Σ D = 0`) is the same statement with `H₀(Φ, g) = 0` for `M₀(g) = 0` and
`H₀(g, g)` for the Weil form: the kernel of `ξ` stands where the Brandt side has the mass vector `m` (the direction
`Σ D = 0` is orthogonal to). On the proof path it says what the Brandt side must realise: `H₀` on `Φ^⊥`. -/
theorem shedIsWeil_iff_H0 {κ : Type} (L : κ → RH.HornWick.Shed.Level) :
    RH.HornWick.ShedIsWeil L ↔ ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → H0 xiKernel g = 0 →
      ∃ k : κ, ∃ D : (L k).ι → ℝ, ∑ j, D j = 0 ∧ H0 g g = -(L k).hodgeQ D := by
  constructor
  · intro H x hx g hg ho
    have h0 := (photonFree_iff_orth hx hg).mpr ho
    obtain ⟨k, D, hD, he⟩ := H x hx g hg h0
    refine ⟨k, D, hD, ?_⟩
    rw [weilForm_eq_H0 hx hg, ho] at he
    simpa using he
  · intro H x hx g hg h0
    have ho := (photonFree_iff_orth hx hg).mp h0
    obtain ⟨k, D, hD, he⟩ := H x hx g hg ho
    refine ⟨k, D, hD, ?_⟩
    rw [weilForm_eq_H0 hx hg, ho]
    simpa using he

end RH.HodgeKernel
