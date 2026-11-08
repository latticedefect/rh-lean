import Mathlib

/-!
# Zero propagation and pile-up for the swing bridge

* `eq_zero_of_wronskian`: if `P' Q - P Q' = q P Q` near `z₀` (`q` continuous, `P, Q` analytic), and `P`
  vanishes at `z₀` without vanishing identically near it, then `Q` vanishes at `z₀` too.
* `zetaReg_zeros_finite`: the zeros of the entire function `ζ̂ = (s - 1) ζ` in a compact set are finite
  (they cannot pile up).
* `swingP`, `swingQ`: the four shifted copies of `ζ̂` attached to a pair of heights `t₁, t₂`, and
  `wronskian_swing` (on `Re z > 1/2`): `swingP' swingQ - swingP swingQ' = -(swingL + swingS) swingP swingQ`,
  where `swingL` is the matching combination of `L(Λ - 1, ·)` and `swingS` of the entire part `zetaSing`.
-/

open Complex Filter Topology Set

namespace Generations

/-! ### A zero of `P` forces a zero of `Q` -/

theorem eq_zero_of_wronskian {P Q q : ℂ → ℂ} {z₀ : ℂ} (hP : AnalyticAt ℂ P z₀)
    (hQ : AnalyticAt ℂ Q z₀) (hq : ContinuousAt q z₀)
    (hW : ∀ᶠ z in 𝓝 z₀, deriv P z * Q z - P z * deriv Q z = q z * P z * Q z)
    (hP0 : P z₀ = 0) (hPnz : ¬ ∀ᶠ z in 𝓝 z₀, P z = 0) : Q z₀ = 0 := by
  by_contra hQ0
  obtain ⟨n, g, hg_an, hg_ne, hPeq⟩ := (hP.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hPnz
  have hn : n ≠ 0 := by
    rintro rfl
    have := hPeq.self_of_nhds
    simp only [pow_zero, one_smul] at this
    exact hg_ne (this ▸ hP0)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn
  have hPeq' : P =ᶠ[𝓝 z₀] fun z => (z - z₀) ^ (m + 1) * g z := by
    filter_upwards [hPeq] with z hz; simpa using hz
  have hgd : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ g z := hg_an.eventually_analyticAt
  have hdP : ∀ᶠ z in 𝓝 z₀, deriv P z =
      ((m + 1 : ℕ) : ℂ) * (z - z₀) ^ m * g z + (z - z₀) ^ (m + 1) * deriv g z := by
    filter_upwards [hPeq'.eventuallyEq_nhds, hgd] with z hz hgz
    rw [hz.deriv_eq]
    have h1 : HasDerivAt (fun z => (z - z₀) ^ (m + 1)) (((m + 1 : ℕ) : ℂ) * (z - z₀) ^ m) z := by
      simpa using ((hasDerivAt_id z).sub_const z₀).pow (m + 1)
    exact (h1.mul hgz.differentiableAt.hasDerivAt).deriv
  -- divide the Wronskian identity by `(z - z₀)^m` away from `z₀`
  have hkey : ∀ᶠ z in 𝓝[≠] z₀, ((m + 1 : ℕ) : ℂ) * g z * Q z =
      (z - z₀) * (q z * g z * Q z - deriv g z * Q z + g z * deriv Q z) := by
    have h := (hW.and (hdP.and hPeq')).filter_mono (nhdsWithin_le_nhds (s := {z₀}ᶜ))
    filter_upwards [h, self_mem_nhdsWithin] with z ⟨hz1, hz2, hz3⟩ hzne
    have hne' : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
    rw [hz2, hz3] at hz1
    have hpow : (z - z₀) ^ m ≠ 0 := pow_ne_zero _ hne'
    apply mul_left_cancel₀ hpow
    linear_combination hz1
  have hlimL : Tendsto (fun z => ((m + 1 : ℕ) : ℂ) * g z * Q z) (𝓝[≠] z₀)
      (𝓝 (((m + 1 : ℕ) : ℂ) * g z₀ * Q z₀)) :=
    (((continuousAt_const.mul hg_an.continuousAt).mul hQ.continuousAt).tendsto).mono_left
      nhdsWithin_le_nhds
  have hcont : ContinuousAt
      (fun z => (z - z₀) * (q z * g z * Q z - deriv g z * Q z + g z * deriv Q z)) z₀ :=
    (continuousAt_id.sub continuousAt_const).mul
      ((((hq.mul hg_an.continuousAt).mul hQ.continuousAt).sub
        (hg_an.deriv.continuousAt.mul hQ.continuousAt)).add
        (hg_an.continuousAt.mul hQ.deriv.continuousAt))
  have hlimR : Tendsto (fun z => (z - z₀) * (q z * g z * Q z - deriv g z * Q z + g z * deriv Q z))
      (𝓝[≠] z₀) (𝓝 0) := by
    have := hcont.tendsto
    simp only [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique (hlimL.congr' hkey) hlimR
  rcases mul_eq_zero.mp heq with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact (by exact_mod_cast Nat.succ_ne_zero m : ((m + 1 : ℕ) : ℂ) ≠ 0) h'
    · exact hg_ne h'
  · exact hQ0 h

/-! ### Zeros of `ζ̂` cannot pile up -/

theorem zetaReg_zeros_finite {K : Set ℂ} (hK : IsCompact K) :
    {z | z ∈ K ∧ zetaReg z = 0}.Finite := by
  by_contra hinf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK
    (fun z hz => hz.1)
  have hfreq : ∃ᶠ z in 𝓝[≠] x, zetaReg z = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hx
    exact hx.mono fun z hz => hz.2
  have han : AnalyticOnNhd ℂ zetaReg univ :=
    differentiable_zetaReg.differentiableOn.analyticOnNhd isOpen_univ
  have hzero := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ x) hfreq (mem_univ (2 : ℂ))
  exact zetaReg_ne_zero_of_one_le_re (by norm_num) hzero

/-- Infinitely many distinct parameters cannot all give zeros of `ζ̂` inside one compact set. -/
theorem not_infinite_zetaReg_zeros {ι : Type*} {T : Set ι} (hT : T.Infinite) {f : ι → ℂ}
    (hf : InjOn f T) {K : Set ℂ} (hK : IsCompact K) (hfK : ∀ t ∈ T, f t ∈ K)
    (hz : ∀ t ∈ T, zetaReg (f t) = 0) : False := by
  have himg : (f '' T).Infinite := hT.image hf
  refine himg ((zetaReg_zeros_finite hK).subset ?_)
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨hfK t ht, hz t ht⟩

/-! ### The four shifted copies of `ζ̂` for a pair of heights -/

/-- `ζ̂(1/2 - i t₂ + z) ζ̂(1/2 + i t₁ + z)`. -/
noncomputable def swingP (t₁ t₂ : ℝ) (z : ℂ) : ℂ :=
  zetaReg (1 / 2 - t₂ * I + z) * zetaReg (1 / 2 + t₁ * I + z)

/-- `ζ̂(1/2 + i t₂ + z) ζ̂(1/2 - i t₁ + z)`. -/
noncomputable def swingQ (t₁ t₂ : ℝ) (z : ℂ) : ℂ :=
  zetaReg (1 / 2 + t₂ * I + z) * zetaReg (1 / 2 - t₁ * I + z)

/-- The entire part of the swing log-derivative. -/
noncomputable def swingS (t₁ t₂ : ℝ) (z : ℂ) : ℂ :=
  zetaSing (1 / 2 - t₂ * I + z) - zetaSing (1 / 2 + t₂ * I + z) -
    zetaSing (1 / 2 - t₁ * I + z) + zetaSing (1 / 2 + t₁ * I + z)

/-- The arithmetic part of the swing log-derivative: `L(Λ - 1, ·)` at the four shifts. -/
noncomputable def swingL (t₁ t₂ : ℝ) (z : ℂ) : ℂ :=
  LSeries (vonM - 1) (1 / 2 - t₂ * I + z) - LSeries (vonM - 1) (1 / 2 + t₂ * I + z) -
    LSeries (vonM - 1) (1 / 2 - t₁ * I + z) + LSeries (vonM - 1) (1 / 2 + t₁ * I + z)

theorem differentiable_swingP (t₁ t₂ : ℝ) : Differentiable ℂ (swingP t₁ t₂) := fun w =>
  ((hasDerivAt_zetaReg_shift _ w).mul (hasDerivAt_zetaReg_shift _ w)).differentiableAt

theorem differentiable_swingQ (t₁ t₂ : ℝ) : Differentiable ℂ (swingQ t₁ t₂) := fun w =>
  ((hasDerivAt_zetaReg_shift _ w).mul (hasDerivAt_zetaReg_shift _ w)).differentiableAt

theorem differentiable_swingS (t₁ t₂ : ℝ) : Differentiable ℂ (swingS t₁ t₂) := by
  have h : ∀ c : ℂ, Differentiable ℂ (fun w => zetaSing (c + w)) := fun c =>
    differentiable_zetaSing.comp (differentiable_const _ |>.add differentiable_id)
  unfold swingS
  exact (((h _).sub (h _)).sub (h _)).add (h _)

lemma re_four_shifts {t : ℝ} {z : ℂ} (hz : 1 / 2 < z.re) :
    1 < (1 / 2 + t * I + z).re ∧ 1 < (1 / 2 - t * I + z).re := by
  constructor <;> · simp; linarith

lemma LSeries_vonM_sub_one {u : ℂ} (hu : 1 < u.re) :
    LSeries (vonM - 1) u = LSeries vonM u - LSeries 1 u :=
  LSeries_sub (LSeriesSummable_vonM hu) (LSeriesSummable_one' hu)

/-- **The swing Wronskian on `Re z > 1/2`.** -/
theorem wronskian_swing (t₁ t₂ : ℝ) {z : ℂ} (hz : 1 / 2 < z.re) :
    deriv (swingP t₁ t₂) z * swingQ t₁ t₂ z - swingP t₁ t₂ z * deriv (swingQ t₁ t₂) z =
      -(swingL t₁ t₂ z + swingS t₁ t₂ z) * swingP t₁ t₂ z * swingQ t₁ t₂ z := by
  obtain ⟨h2p, h2m⟩ := re_four_shifts (t := t₂) hz
  obtain ⟨h1p, h1m⟩ := re_four_shifts (t := t₁) hz
  have hP : HasDerivAt (swingP t₁ t₂) (deriv zetaReg (1 / 2 - t₂ * I + z) * zetaReg (1 / 2 + t₁ * I + z) +
      zetaReg (1 / 2 - t₂ * I + z) * deriv zetaReg (1 / 2 + t₁ * I + z)) z :=
    (hasDerivAt_zetaReg_shift _ z).mul (hasDerivAt_zetaReg_shift _ z)
  have hQ : HasDerivAt (swingQ t₁ t₂) (deriv zetaReg (1 / 2 + t₂ * I + z) * zetaReg (1 / 2 - t₁ * I + z) +
      zetaReg (1 / 2 + t₂ * I + z) * deriv zetaReg (1 / 2 - t₁ * I + z)) z :=
    (hasDerivAt_zetaReg_shift _ z).mul (hasDerivAt_zetaReg_shift _ z)
  rw [hP.deriv, hQ.deriv, deriv_zetaReg h2m, deriv_zetaReg h1p, deriv_zetaReg h2p, deriv_zetaReg h1m]
  unfold swingP swingQ swingL swingS
  rw [LSeries_vonM_sub_one h2m, LSeries_vonM_sub_one h2p, LSeries_vonM_sub_one h1m,
    LSeries_vonM_sub_one h1p]
  ring

end Generations
