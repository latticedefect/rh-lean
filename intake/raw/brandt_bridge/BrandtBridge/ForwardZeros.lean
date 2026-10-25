import Mathlib
import BrandtBridge.StripLevel
import BrandtBridge.StripTendsto
import BrandtBridge.Hurwitz

/-!
# The zeros of `T.L` in the strip are the zeros of the forward levels (clean port, work package C6)

Port of `openai-math/lean/OAI/Bridge/BrandtProbe/ForwardZeros.lean` (O5.1 to O5.4). OpenAI's `LFunction η` is the
abstract `T.L` of a `StripTarget`, and `η.residue ≠ 1` is already carried by `T.strong`.

Two changes from the original, both forced by the abstraction:
* analyticity of `L` comes from `StripTarget.L_differentiableOn`, which holds on `Re s > 0` only (OpenAI's `L` is
  entire), so continuity and analyticity of `T.L` are used on the open half plane `Re s > 0`;
* OpenAI gets a point where `L ≠ 0` from `LFunction_ne_zero_of_one_lt_re`. Here that is the extra hypothesis
  `hL2 : T.L 2 ≠ 0` on `strip_zeros_light_up`, `strip_zeroFree_iff_aux`, `strip_zeroFree_iff`,
  `strip_zeroFree_iff_at`. For an L-function it holds because the Euler product converges at `2`.
  (`strip_limit_of_zeros` needs no such point.)

Items:
* O5.1 `strip_limit_of_zeros`: a limit of level zeros is a zero of `T.L`.
* O5.2 `strip_zeros_light_up`: every zero of `T.L` in `Re s > ½` is lit by level zeros within any `ε`.
* O5.3 `strip_zeroFree_iff`: `T.L` zero-free on `Re s > ½` iff the levels are eventually zero-free on compacts.
* O5.4 `strip_zeroFree_iff_at`: the same at a boundary `θ ≥ ½`.
-/

namespace BrandtBridge

noncomputable section
open Filter Topology Complex

namespace Bridge.CMStrip
open Bridge.Hurwitz

variable {T : StripTarget}

/-- The open half plane `Re s > 0` is open. -/
private lemma isOpen_re_pos : IsOpen {s : ℂ | 0 < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- `T.L` is continuous at every point of `Re s > 0`. -/
private lemma L_continuousAt (T : StripTarget) {s : ℂ} (hs : 0 < s.re) : ContinuousAt T.L s :=
  (T.L_differentiableOn.differentiableAt (isOpen_re_pos.mem_nhds hs)).continuousAt

/-- `T.L` is continuous on `Re s > 0`. -/
private lemma L_continuousOn (T : StripTarget) : ContinuousOn T.L {s : ℂ | 0 < s.re} :=
  T.L_differentiableOn.continuousOn

/-- **O5.1** Limits of level zeros are zeros of `T.L`. -/
theorem strip_limit_of_zeros (levels : ℕ → StripLevel T) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {z : ℕ → ℂ} {ρ : ℂ} (hρ : 1 / 2 < ρ.re)
    (hz : Tendsto z atTop (𝓝 ρ)) (hzero : ∀ᶠ n in atTop, (levels (φ n)).F (z n) = 0) :
    T.L ρ = 0 := by
  have hconv := strip_tendsto levels hc hq hNlog
  have hconvφ : TendstoLocallyUniformlyOn (fun n => (levels (φ n)).F) T.L atTop
      {s : ℂ | 1 / 2 < s.re} := by
    intro u hu x hx
    obtain ⟨t, ht, h⟩ := hconv u hu x hx
    exact ⟨t, ht, hφ.eventually h⟩
  have hzH : Tendsto z atTop (𝓝[{s : ℂ | 1 / 2 < s.re}] ρ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, hz.eventually
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hρ)⟩
  have hρ0 : 0 < ρ.re := by linarith
  have h1 : Tendsto (fun n => (levels (φ n)).F (z n)) atTop (𝓝 (T.L ρ)) :=
    hconvφ.tendsto_comp (L_continuousAt T hρ0).continuousWithinAt hρ hzH
  have h2 : Tendsto (fun n => (levels (φ n)).F (z n)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun n hn => hn.symm)
  exact tendsto_nhds_unique h1 h2

/-- **O5.2** Every zero of `T.L` in `Re s > ½` is lit by zeros of the levels, within any `ε`, frequently in `k`
(Hurwitz; `T.L` is not identically zero on the half-plane since `T.L 2 ≠ 0`, the hypothesis `hL2`; for an
L-function it holds because the Euler product converges at `2`). -/
theorem strip_zeros_light_up (hL2 : T.L 2 ≠ 0) (levels : ℕ → StripLevel T) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) (hLρ : T.L ρ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, ∃ z, dist z ρ < ε ∧ (levels k).F z = 0 := by
  have hconv := strip_tendsto levels hc hq hNlog
  set r : ℝ := min ε (ρ.re - 1 / 2) with hr
  have hr0 : 0 < r := lt_min hε (by linarith)
  have hrε : r ≤ ε := min_le_left _ _
  have hrρ : r ≤ ρ.re - 1 / 2 := min_le_right _ _
  have hball : ∀ z ∈ Metric.ball ρ r, 1 / 2 < z.re := by
    intro z hz
    have hd : dist z ρ < r := hz
    have hre : |z.re - ρ.re| < r := by
      calc |z.re - ρ.re| = |(z - ρ).re| := by simp
        _ ≤ ‖z - ρ‖ := Complex.abs_re_le_norm _
        _ = dist z ρ := (dist_eq_norm z ρ).symm
        _ < r := hd
    obtain ⟨h1, _⟩ := abs_lt.mp hre
    linarith
  by_contra hnot
  rw [not_frequently] at hnot
  set U := Metric.ball ρ r
  have hU : IsOpen U := Metric.isOpen_ball
  have hUc : IsPreconnected U := (convex_ball ρ r).isPreconnected
  have hUH : U ⊆ {s : ℂ | 1 / 2 < s.re} := fun z hz => hball z hz
  have hF : ∀ k, DifferentiableOn ℂ (levels k).F U := fun k =>
    ((levels k).F_differentiableOn).mono (fun z hz => by
      simp only [Set.mem_ofPred_eq] at hz ⊢; linarith [hball z hz])
  have hFne : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).F z ≠ 0 := by
    intro K hKU _
    filter_upwards [hnot] with k hk z hz h0
    exact hk ⟨z, lt_of_lt_of_le (hKU hz) hrε, h0⟩
  have hconvU := hconv.mono hUH
  have hρU : ρ ∈ U := Metric.mem_ball_self hr0
  have hρ0 : 0 < ρ.re := by linarith
  have hLan : AnalyticOnNhd ℂ T.L {s : ℂ | 0 < s.re} :=
    T.L_differentiableOn.analyticOnNhd isOpen_re_pos
  have hLa : AnalyticAt ℂ T.L ρ := hLan ρ hρ0
  obtain ⟨z₁, hz₁U, hz₁⟩ : ∃ z₁ ∈ U, T.L z₁ ≠ 0 := by
    rcases hLa.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have h2 := hLan.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected (show ρ ∈ {s : ℂ | 0 < s.re} from hρ0) h
        (show (2 : ℂ) ∈ {s : ℂ | 0 < s.re} by simp)
      exact hL2 h2
    · obtain ⟨z₁, hz₁, hz₁U⟩ := (h.and (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hρU))).exists
      exact ⟨z₁, hz₁U, hz₁⟩
  exact hurwitz_ne_zero_local hU hUc hF hFne hconvU hz₁U hz₁ ρ hρU hLρ

/-- Shared proof of O5.3 and O5.4: the equivalence at a boundary `θ ≥ ½` (with `hL2 : T.L 2 ≠ 0`). -/
theorem strip_zeroFree_iff_aux (hL2 : T.L 2 ≠ 0) (levels : ℕ → StripLevel T)
    (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) {θ : ℝ} (hθ : 1 / 2 ≤ θ) :
    (∀ s : ℂ, θ < s.re → T.L s ≠ 0) ↔
      ∀ K ⊆ {s : ℂ | θ < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).F z ≠ 0 := by
  constructor
  · intro hL K hK hKc
    rcases K.eq_empty_or_nonempty with hK0 | hKne
    · exact Eventually.of_forall fun k z hz => by simp [hK0] at hz
    have hK0 : K ⊆ {s : ℂ | 0 < s.re} := fun z hz => by
      have := hK hz
      simp only [Set.mem_ofPred_eq] at this ⊢; linarith
    have hLc : ContinuousOn (fun z => ‖T.L z‖) K :=
      ((L_continuousOn T).mono hK0).norm
    obtain ⟨w, hw, hmin⟩ := hKc.exists_isMinOn hKne hLc
    have hm : 0 < ‖T.L w‖ := norm_pos_iff.mpr (hL w (hK hw))
    have hKH : K ⊆ {s : ℂ | 1 / 2 < s.re} := fun z hz => by
      have := hK hz
      simp only [Set.mem_ofPred_eq] at this ⊢; linarith
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact
      (isOpen_lt continuous_const Complex.continuous_re)).mp
      (strip_tendsto levels hc hq hNlog) K hKH hKc
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ hm] with k hk z hz h0
    have hd := hk z hz
    rw [dist_eq_norm, h0, sub_zero] at hd
    have hmz : ‖T.L w‖ ≤ ‖T.L z‖ := hmin hz
    linarith
  · intro hlev s hs hLs
    set ε : ℝ := (s.re - θ) / 2 with hεdef
    have hε : 0 < ε := by rw [hεdef]; linarith
    have hK : Metric.closedBall s ε ⊆ {s : ℂ | θ < s.re} := by
      intro z hz
      have hd : dist z s ≤ ε := hz
      have hre : |z.re - s.re| ≤ ε := by
        calc |z.re - s.re| = |(z - s).re| := by simp
          _ ≤ ‖z - s‖ := Complex.abs_re_le_norm _
          _ = dist z s := (dist_eq_norm z s).symm
          _ ≤ ε := hd
      obtain ⟨h1, _⟩ := abs_le.mp hre
      show θ < z.re
      rw [hεdef] at h1; linarith
    have hev := hlev _ hK (isCompact_closedBall s ε)
    have hfr := strip_zeros_light_up hL2 levels hc hq hNlog (by linarith) hLs hε
    obtain ⟨k, ⟨z, hz, hzero⟩, hk⟩ := (hfr.and_eventually hev).exists
    exact hk z (Metric.mem_closedBall.mpr hz.le) hzero

/-- **O5.3** `T.L` is zero-free on `Re s > ½` iff the forward levels are eventually zero-free on every compact of
it (with `hL2 : T.L 2 ≠ 0`). -/
theorem strip_zeroFree_iff (hL2 : T.L 2 ≠ 0) (levels : ℕ → StripLevel T) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) :
    (∀ s : ℂ, 1 / 2 < s.re → T.L s ≠ 0) ↔
      ∀ K ⊆ {s : ℂ | 1 / 2 < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).F z ≠ 0 := by
  exact strip_zeroFree_iff_aux hL2 levels hc hq hNlog le_rfl

/-- **O5.4** The same at a boundary `θ ≥ ½`: the chain's open input at `θ` is the forward levels' zero-freeness on
compacts of `Re s > θ` (with `hL2 : T.L 2 ≠ 0`). -/
theorem strip_zeroFree_iff_at (hL2 : T.L 2 ≠ 0) (levels : ℕ → StripLevel T) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) {θ : ℝ} (hθ : 1 / 2 ≤ θ) :
    (∀ s : ℂ, θ < s.re → T.L s ≠ 0) ↔
      ∀ K ⊆ {s : ℂ | θ < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).F z ≠ 0 := by
  exact strip_zeroFree_iff_aux hL2 levels hc hq hNlog hθ

end Bridge.CMStrip

end

end BrandtBridge

#print axioms BrandtBridge.Bridge.CMStrip.strip_limit_of_zeros
#print axioms BrandtBridge.Bridge.CMStrip.strip_zeros_light_up
#print axioms BrandtBridge.Bridge.CMStrip.strip_zeroFree_iff_aux
#print axioms BrandtBridge.Bridge.CMStrip.strip_zeroFree_iff
#print axioms BrandtBridge.Bridge.CMStrip.strip_zeroFree_iff_at
