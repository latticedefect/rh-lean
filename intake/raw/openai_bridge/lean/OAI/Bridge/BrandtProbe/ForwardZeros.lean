import OAI.Bridge.CMStrip
import OAI.Bridge.PhotonLightUp

/-!
# Work package O5.1–O5.3: the zeros of `L(η)` in the strip are the zeros of the forward levels (statements fixed)

Tom, 2026-10-24: "where they vanish is the zeros." For the η rows the dual coefficients vanish on the window, so the
level's `F` is the forward smoothed sum up to `e^{−c√p}`, and `CMStrip.strip_tendsto` gives `F_k → L(η)` locally
uniformly on `Re s > ½`. Hurwitz's theorem then says the zeros of `L(η)` in `Re s > ½` are exactly the limit points of
the zeros of the forward levels: no inverse object enters. `PhotonLightUp` has the same three statements for the
constructed photon levels (`limit_of_zeros`, `zeros_light_up`, `strip_zeroFree_iff`); here they are for any
`StripLevel` family with the `strip_tendsto` hypotheses. The open input of the chain becomes a statement about a
forward object at finite level: the levels are eventually zero-free on every compact of `Re s > θ`.

Items (LIVE_PROOF §7.10):
* O5.1 `strip_limit_of_zeros`: a limit of level zeros is a zero of `L(η)`.
* O5.2 `strip_zeros_light_up`: every zero of `L(η)` in `Re s > ½` is lit by level zeros within any `ε`.
* O5.3 `strip_zeroFree_iff`: `L(η)` zero-free on `Re s > ½` iff the levels are eventually zero-free on compacts.
* O5.4 `strip_zeroFree_iff_at`: the same at a boundary `θ ≥ ½`: `L(η)` zero-free on `Re s > θ` iff the levels are
  eventually zero-free on compacts of `Re s > θ`.
-/

namespace OAI

noncomputable section
open Filter Topology Complex

namespace Bridge.CMStrip
open SevenEighths SevenEighths.HeckeFamily Bridge.Hurwitz

variable {η : Character}

/-- **O5.1** Limits of level zeros are zeros of `L(η)`. -/
theorem strip_limit_of_zeros (hη : η.residue ≠ 1) (levels : ℕ → StripLevel η) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {z : ℕ → ℂ} {ρ : ℂ} (hρ : 1 / 2 < ρ.re)
    (hz : Tendsto z atTop (𝓝 ρ)) (hzero : ∀ᶠ n in atTop, (levels (φ n)).F (z n) = 0) :
    LFunction η ρ = 0 := by
  have hconv := strip_tendsto hη levels hc hq hNlog
  have hL : Differentiable ℂ (LFunction η) := LFunction_entire_nonprincipal η hη
  have hconvφ : TendstoLocallyUniformlyOn (fun n => (levels (φ n)).F) (LFunction η) atTop
      {s : ℂ | 1 / 2 < s.re} := by
    intro u hu x hx
    obtain ⟨t, ht, h⟩ := hconv u hu x hx
    exact ⟨t, ht, hφ.eventually h⟩
  have hzH : Tendsto z atTop (𝓝[{s : ℂ | 1 / 2 < s.re}] ρ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, hz.eventually
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hρ)⟩
  have h1 : Tendsto (fun n => (levels (φ n)).F (z n)) atTop (𝓝 (LFunction η ρ)) :=
    hconvφ.tendsto_comp hL.continuous.continuousWithinAt hρ hzH
  have h2 : Tendsto (fun n => (levels (φ n)).F (z n)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun n hn => hn.symm)
  exact tendsto_nhds_unique h1 h2

/-- **O5.2** Every zero of `L(η)` in `Re s > ½` is lit by zeros of the levels, within any `ε`, frequently in `k`
(Hurwitz; `L(η)` is not identically zero on the half-plane since `L(η, s) ≠ 0` for `Re s > 1`). -/
theorem strip_zeros_light_up (hη : η.residue ≠ 1) (levels : ℕ → StripLevel η) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) (hLρ : LFunction η ρ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, ∃ z, dist z ρ < ε ∧ (levels k).F z = 0 := by
  have hL : Differentiable ℂ (LFunction η) := LFunction_entire_nonprincipal η hη
  have hconv := strip_tendsto hη levels hc hq hNlog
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
  have hLa : AnalyticAt ℂ (LFunction η) ρ := hL.analyticAt ρ
  obtain ⟨z₁, hz₁U, hz₁⟩ : ∃ z₁ ∈ U, LFunction η z₁ ≠ 0 := by
    rcases hLa.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have hLan : AnalyticOnNhd ℂ (LFunction η) Set.univ := fun z _ => hL.analyticAt z
      have h2 := hLan.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ ρ) h (Set.mem_univ (2 : ℂ))
      exact LFunction_ne_zero_of_one_lt_re η (s := 2) (by norm_num) h2
    · obtain ⟨z₁, hz₁, hz₁U⟩ := (h.and (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hρU))).exists
      exact ⟨z₁, hz₁U, hz₁⟩
  exact hurwitz_ne_zero_local hU hUc hF hFne hconvU hz₁U hz₁ ρ hρU hLρ

/-- Shared proof of O5.3 and O5.4: the equivalence at a boundary `θ ≥ ½`. -/
theorem strip_zeroFree_iff_aux (hη : η.residue ≠ 1) (levels : ℕ → StripLevel η)
    (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) {θ : ℝ} (hθ : 1 / 2 ≤ θ) :
    (∀ s : ℂ, θ < s.re → LFunction η s ≠ 0) ↔
      ∀ K ⊆ {s : ℂ | θ < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).F z ≠ 0 := by
  have hLd : Differentiable ℂ (LFunction η) := LFunction_entire_nonprincipal η hη
  constructor
  · intro hL K hK hKc
    rcases K.eq_empty_or_nonempty with hK0 | hKne
    · exact Eventually.of_forall fun k z hz => by simp [hK0] at hz
    have hLc : ContinuousOn (fun z => ‖LFunction η z‖) K :=
      (hLd.continuous.norm).continuousOn
    obtain ⟨w, hw, hmin⟩ := hKc.exists_isMinOn hKne hLc
    have hm : 0 < ‖LFunction η w‖ := norm_pos_iff.mpr (hL w (hK hw))
    have hKH : K ⊆ {s : ℂ | 1 / 2 < s.re} := fun z hz => by
      have := hK hz
      simp only [Set.mem_ofPred_eq] at this ⊢; linarith
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact
      (isOpen_lt continuous_const Complex.continuous_re)).mp
      (strip_tendsto hη levels hc hq hNlog) K hKH hKc
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ hm] with k hk z hz h0
    have hd := hk z hz
    rw [dist_eq_norm, h0, sub_zero] at hd
    have hmz : ‖LFunction η w‖ ≤ ‖LFunction η z‖ := hmin hz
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
    have hfr := strip_zeros_light_up hη levels hc hq hNlog (by linarith) hLs hε
    obtain ⟨k, ⟨z, hz, hzero⟩, hk⟩ := (hfr.and_eventually hev).exists
    exact hk z (Metric.mem_closedBall.mpr hz.le) hzero

/-- **O5.3** `L(η)` is zero-free on `Re s > ½` iff the forward levels are eventually zero-free on every compact of it. -/
theorem strip_zeroFree_iff (hη : η.residue ≠ 1) (levels : ℕ → StripLevel η) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) :
    (∀ s : ℂ, 1 / 2 < s.re → LFunction η s ≠ 0) ↔
      ∀ K ⊆ {s : ℂ | 1 / 2 < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).F z ≠ 0 := by
  exact strip_zeroFree_iff_aux hη levels hc hq hNlog le_rfl

/-- **O5.4** The same at a boundary `θ ≥ ½`: the chain's open input at `θ` is the forward levels' zero-freeness on
compacts of `Re s > θ`. -/
theorem strip_zeroFree_iff_at (hη : η.residue ≠ 1) (levels : ℕ → StripLevel η) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) {θ : ℝ} (hθ : 1 / 2 ≤ θ) :
    (∀ s : ℂ, θ < s.re → LFunction η s ≠ 0) ↔
      ∀ K ⊆ {s : ℂ | θ < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).F z ≠ 0 := by
  exact strip_zeroFree_iff_aux hη levels hc hq hNlog hθ

end Bridge.CMStrip

end

end OAI

#print axioms OAI.Bridge.CMStrip.strip_limit_of_zeros
#print axioms OAI.Bridge.CMStrip.strip_zeros_light_up
#print axioms OAI.Bridge.CMStrip.strip_zeroFree_iff
#print axioms OAI.Bridge.CMStrip.strip_zeroFree_iff_at
