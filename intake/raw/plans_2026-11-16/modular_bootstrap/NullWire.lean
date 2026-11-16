/-
`RH.Bootstrap.NullWire` — complementary slackness (hexagon:2611.00174v1, section 2.2: a degeneracy is positive only where
the functional vanishes) wired into the null-window door.  Intake, not built.  Notes: `NOTES.md` beside this file.

The null-window route produces, from a failure of RH, a critical pair `(n, y*)` and a null vector: an `L²` limit `g*` of
windows `f_j` of level `y*` of zero pole moment with `∫ g*² = 1` and `W_n(f_j) → 0`.  A strict lift of `W_n` at level
`y*` (a nonnegative density `L` representing the form on those windows, positive almost everywhere, with a positive
margin at large frequency) is incompatible with such a vector.  Hence the door `riemannHypothesis_of_strictLifts`: a
strict lift at every critical pair gives RH.
-/
import Mathlib
import Vendor.Nov08.NullWindow
import Theorems.Thm_RH_Connections_NullWindow_Wire_riemannHypothesis_of_no_critical_null_vector

namespace RH.Bootstrap.NullWire

open MeasureTheory Set Filter Topology RH.Thesis RH.Connections.NullWindow

/-- **A strict lift of the fixed form `W_n` on windows of level `y`:** a measurable density `L` on the frequency axis,
nonnegative on `τ > 0`, positive at almost every `τ > 0`, at least a positive constant from some frequency on, and
representing the form: for every level-`y` window `g` of zero pole moment, `ĝ² L` is integrable on `(0, ∞)` and
`W_n(g) = (1/π) ∫ ĝ² L`. -/
structure StrictLift (n y : ℝ) where
  L : ℝ → ℝ
  meas : Measurable L
  nonneg : ∀ τ, 0 < τ → 0 ≤ L τ
  far : ∃ T m : ℝ, 0 < m ∧ ∀ τ, T ≤ τ → m ≤ L τ
  pos : ∀ᵐ τ ∂(volume.restrict (Ioi (0:ℝ))), 0 < L τ
  rep : ∀ g : ℝ → ℝ, IsWindow y g → poleMoment g = 0 →
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * L τ) (Ioi 0) ∧
      weilForm n g = (1 / Real.pi) * ∫ τ in Ioi (0:ℝ), cosTransform g τ ^ 2 * L τ

/-- `L²` convergence of windows to `g*` gives convergence of `∫ f_j²` to `∫ g*²`. -/
lemma tendsto_integral_sq_of_l2 {y : ℝ} {f : ℕ → ℝ → ℝ} (hf : ∀ j, IsWindow y (f j)) {gs : ℝ → ℝ}
    (hgs : MemLp gs 2 volume)
    (hlim : Tendsto (fun j => ∫ w, (f j w - gs w) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ w, f j w ^ 2) atTop (𝓝 (∫ w, gs w ^ 2)) := by
  have hcross := tendsto_integral_mul_of_l2 (fun j => memLp_window (hf j)) hgs hgs hlim
  have hgg : ∫ w, gs w * gs w = ∫ w, gs w ^ 2 := by
    congr 1
    funext w
    ring
  rw [hgg] at hcross
  have i3 : Integrable (fun w => gs w ^ 2) := hgs.integrable_sq
  have key : ∀ j, ∫ w, f j w ^ 2
      = (∫ w, (f j w - gs w) ^ 2) + 2 * (∫ w, f j w * gs w) - ∫ w, gs w ^ 2 := by
    intro j
    have i1 : Integrable (fun w => (f j w - gs w) ^ 2) := ((memLp_window (hf j)).sub hgs).integrable_sq
    have i2 : Integrable (fun w => f j w * gs w) := integrable_mul_of_memLp (memLp_window (hf j)) hgs
    have e : (fun w => f j w ^ 2) = fun w => (f j w - gs w) ^ 2 + 2 * (f j w * gs w) - gs w ^ 2 := by
      funext w
      ring
    have i12 : Integrable (fun w => (f j w - gs w) ^ 2 + 2 * (f j w * gs w)) := i1.add (i2.const_mul 2)
    have s1 : ∫ w, ((f j w - gs w) ^ 2 + 2 * (f j w * gs w) - gs w ^ 2)
        = (∫ w, ((f j w - gs w) ^ 2 + 2 * (f j w * gs w))) - ∫ w, gs w ^ 2 := integral_sub i12 i3
    have s2 : ∫ w, ((f j w - gs w) ^ 2 + 2 * (f j w * gs w))
        = (∫ w, (f j w - gs w) ^ 2) + ∫ w, 2 * (f j w * gs w) := integral_add i1 (i2.const_mul 2)
    rw [e, s1, s2, integral_const_mul]
  have h := (hlim.add (hcross.const_mul 2)).sub_const (∫ w, gs w ^ 2)
  have e2 : (0:ℝ) + 2 * (∫ w, gs w ^ 2) - ∫ w, gs w ^ 2 = ∫ w, gs w ^ 2 := by ring
  rw [e2] at h
  exact h.congr fun j => (key j).symm

/-- **Complementary slackness in the limit.** If the forms `W_n(f_j)` of windows tend to `0` and their transforms
converge pointwise to `a`, then `a` vanishes at almost every frequency `τ > 0`: the limit carries no spectral mass
where the strict lift is positive, and that is almost everywhere. -/
lemma limit_slack {n y : ℝ} (S : StrictLift n y) {f : ℕ → ℝ → ℝ}
    (hf : ∀ j, IsWindow y (f j) ∧ poleMoment (f j) = 0) {a : ℝ → ℝ}
    (hpt : ∀ τ, Tendsto (fun j => cosTransform (f j) τ) atTop (𝓝 (a τ)))
    (hW : Tendsto (fun j => weilForm n (f j)) atTop (𝓝 0)) :
    ∀ᵐ τ ∂(volume.restrict (Ioi (0:ℝ))), a τ = 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hF0 : ∀ i, ∀ᵐ τ ∂(volume.restrict (Ioi (0:ℝ))), 0 ≤ cosTransform (f i) τ ^ 2 * S.L τ := fun i =>
    (ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun τ hτ => mul_nonneg (sq_nonneg _) (S.nonneg τ hτ))
  have hFm : ∀ i, Measurable (fun τ => cosTransform (f i) τ ^ 2 * S.L τ) := fun i =>
    ((cosTransform_decay' (hf i).1).1.measurable.pow_const 2).mul S.meas
  have hFi : ∀ i, Integrable (fun τ => cosTransform (f i) τ ^ 2 * S.L τ) (volume.restrict (Ioi (0:ℝ))) :=
    fun i => (S.rep _ (hf i).1 (hf i).2).1
  have hlimF : ∀ τ, Tendsto (fun i => cosTransform (f i) τ ^ 2 * S.L τ) atTop (𝓝 (a τ ^ 2 * S.L τ)) :=
    fun τ => ((hpt τ).pow 2).mul_const _
  have hIeq : ∀ i, ∫ τ in Ioi (0:ℝ), cosTransform (f i) τ ^ 2 * S.L τ = Real.pi * weilForm n (f i) := by
    intro i
    rw [(S.rep _ (hf i).1 (hf i).2).2]
    field_simp
  have hI0 : Tendsto (fun i => ∫ τ in Ioi (0:ℝ), cosTransform (f i) τ ^ 2 * S.L τ) atTop (𝓝 0) := by
    have h := hW.const_mul Real.pi
    rw [mul_zero] at h
    exact h.congr fun i => (hIeq i).symm
  have hG : ∀ ε : ℝ, 0 < ε →
      Integrable (fun τ => a τ ^ 2 * S.L τ) (volume.restrict (Ioi (0:ℝ))) ∧
        ∫ τ in Ioi (0:ℝ), a τ ^ 2 * S.L τ ≤ ε := fun ε hε =>
    fatou_real hF0 hFm hFi hlimF (hI0.eventually (eventually_le_nhds hε))
  have hGint := (hG 1 one_pos).1
  have hGnn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun τ => a τ ^ 2 * S.L τ :=
    (ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun τ hτ => mul_nonneg (sq_nonneg _) (S.nonneg τ hτ))
  have hGle : ∫ τ in Ioi (0:ℝ), a τ ^ 2 * S.L τ ≤ 0 := by
    by_contra hc
    have hpos : 0 < ∫ τ in Ioi (0:ℝ), a τ ^ 2 * S.L τ := not_le.mp hc
    have := (hG _ (half_pos hpos)).2
    linarith
  have hGzero : ∫ τ in Ioi (0:ℝ), a τ ^ 2 * S.L τ = 0 :=
    le_antisymm hGle (integral_nonneg_of_ae hGnn)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hGnn hGint).mp hGzero
  filter_upwards [hae, S.pos] with τ h1 h2
  have h3 : a τ ^ 2 * S.L τ = 0 := h1
  have h4 : a τ ^ 2 = 0 := (mul_eq_zero.mp h3).resolve_right h2.ne'
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h4

/-- **A strict lift excludes the null vector.** No function `g*` with `∫ g*² = 1` supported in the level-`y` window is an
`L²` limit of level-`y` windows of zero pole moment whose forms `W_n` tend to `0`, if `W_n` has a strict lift at level
`y`. -/
theorem no_null_of_strictLift {n y : ℝ} (hy : 1 < y) (S : StrictLift n y) {gs : ℝ → ℝ}
    (hgs : MemLp gs 2 volume) (hsupp : ∀ w, Real.log y / 2 < |w| → gs w = 0)
    (h1 : ∫ w, gs w ^ 2 = 1) {f : ℕ → ℝ → ℝ}
    (hf : ∀ j, IsWindow y (f j) ∧ poleMoment (f j) = 0)
    (hlim : Tendsto (fun j => ∫ w, (f j w - gs w) ^ 2) atTop (𝓝 0))
    (hW : Tendsto (fun j => weilForm n (f j)) atTop (𝓝 0)) : False := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfw : ∀ j, IsWindow y (f j) := fun j => (hf j).1
  have hpt : ∀ τ, Tendsto (fun j => cosTransform (f j) τ) atTop (𝓝 (cosTransform gs τ)) :=
    fun τ => tendsto_cosTransform_of_l2 hfw hgs hsupp hlim τ
  -- slackness: the limit transform vanishes almost everywhere on `τ > 0`
  have hzero := limit_slack S hf hpt hW
  -- the norms converge to `1`
  have hN : Tendsto (fun j => ∫ w, f j w ^ 2) atTop (𝓝 1) := by
    have h := tendsto_integral_sq_of_l2 hfw hgs hlim
    rwa [h1] at h
  obtain ⟨T, m, hm, hfar⟩ := S.far
  set T0 : ℝ := max T 0 with hT0
  have hT0nn : (0:ℝ) ≤ T0 := le_max_right _ _
  have hTT0 : T ≤ T0 := le_max_left _ _
  -- the pieces of the spectral mass of `f_j`
  have hsqint : ∀ j, IntegrableOn (fun τ => cosTransform (f j) τ ^ 2) (Ioi 0) := fun j => integrableOn_sq (hfw j)
  have hIint : ∀ j, IntegrableOn (fun τ => cosTransform (f j) τ ^ 2 * S.L τ) (Ioi 0) :=
    fun j => (S.rep _ (hf j).1 (hf j).2).1
  have hsub : Ioi T0 ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi hT0nn
  have hsubc : Ioc (0:ℝ) T0 ⊆ Ioi (0:ℝ) := Ioc_subset_Ioi_self
  have hsplit : ∀ j, ∫ τ in Ioi (0:ℝ), cosTransform (f j) τ ^ 2
      = (∫ τ in Ioc (0:ℝ) T0, cosTransform (f j) τ ^ 2) + ∫ τ in Ioi T0, cosTransform (f j) τ ^ 2 := by
    intro j
    rw [← Ioc_union_Ioi_eq_Ioi hT0nn]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((hsqint j).mono_set hsubc) ((hsqint j).mono_set hsub)
  have htot : ∀ j, ∫ τ in Ioi (0:ℝ), cosTransform (f j) τ ^ 2 = Real.pi * ∫ w, f j w ^ 2 := by
    intro j
    have h := integral_sq_spectral (hfw j)
    rw [← h]
    field_simp
  have hIeq : ∀ j, ∫ τ in Ioi (0:ℝ), cosTransform (f j) τ ^ 2 * S.L τ = Real.pi * weilForm n (f j) := by
    intro j
    rw [(S.rep _ (hf j).1 (hf j).2).2]
    field_simp
  have htail_nn : ∀ j, 0 ≤ ∫ τ in Ioi T0, cosTransform (f j) τ ^ 2 := fun j =>
    setIntegral_nonneg measurableSet_Ioi fun τ _ => sq_nonneg _
  have htail : ∀ j, ∫ τ in Ioi T0, cosTransform (f j) τ ^ 2 ≤ Real.pi * weilForm n (f j) / m := by
    intro j
    have hA : ∫ τ in Ioi T0, m * cosTransform (f j) τ ^ 2
        ≤ ∫ τ in Ioi T0, cosTransform (f j) τ ^ 2 * S.L τ := by
      refine setIntegral_mono_on (((hsqint j).mono_set hsub).const_mul m) ((hIint j).mono_set hsub)
        measurableSet_Ioi (fun τ hτ => ?_)
      have hL : m ≤ S.L τ := hfar τ (hTT0.trans (le_of_lt hτ))
      nlinarith [sq_nonneg (cosTransform (f j) τ)]
    have hB : ∫ τ in Ioi T0, cosTransform (f j) τ ^ 2 * S.L τ
        ≤ ∫ τ in Ioi (0:ℝ), cosTransform (f j) τ ^ 2 * S.L τ := by
      refine setIntegral_mono_set (hIint j) ?_ (Eventually.of_forall hsub)
      exact (ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun τ hτ => mul_nonneg (sq_nonneg _) (S.nonneg τ hτ))
    rw [integral_const_mul] at hA
    rw [hIeq j] at hB
    rw [le_div_iff₀ hm]
    linarith
  -- the mass on `(0, T0]` tends to `π`
  have hmass : Tendsto (fun j => ∫ τ in Ioc (0:ℝ) T0, cosTransform (f j) τ ^ 2) atTop (𝓝 Real.pi) := by
    have hup : Tendsto (fun j => Real.pi * ∫ w, f j w ^ 2) atTop (𝓝 Real.pi) := by
      have h := hN.const_mul Real.pi
      rwa [mul_one] at h
    have hlow : Tendsto (fun j => Real.pi * (∫ w, f j w ^ 2) - Real.pi * weilForm n (f j) / m) atTop
        (𝓝 Real.pi) := by
      have h := hup.sub ((hW.const_mul Real.pi).div_const m)
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun j => ?_) (fun j => ?_)
    · have h1' := hsplit j
      have h2' := htot j
      have h3' := htail j
      show Real.pi * (∫ w, f j w ^ 2) - Real.pi * weilForm n (f j) / m
        ≤ ∫ τ in Ioc (0:ℝ) T0, cosTransform (f j) τ ^ 2
      linarith
    · have h1' := hsplit j
      have h2' := htot j
      have h3' := htail_nn j
      show ∫ τ in Ioc (0:ℝ) T0, cosTransform (f j) τ ^ 2 ≤ Real.pi * ∫ w, f j w ^ 2
      linarith
  -- dominated convergence on `(0, T0]`
  have hbound : ∀ᶠ j in atTop, ∀ τ, |cosTransform (f j) τ| ≤ (2 + Real.log y) / 2 := by
    have hev : ∀ᶠ j in atTop, ∫ w, f j w ^ 2 ≤ 2 := hN.eventually (eventually_le_nhds (by norm_num))
    filter_upwards [hev] with j hj τ
    calc |cosTransform (f j) τ| ≤ ∫ w, |f j w| := abs_cosTransform_window_le (hfw j) τ
      _ ≤ ((∫ w, f j w ^ 2) + Real.log y) / 2 := integral_abs_window_le (hfw j) hy
      _ ≤ (2 + Real.log y) / 2 := by linarith
  have hdct : Tendsto (fun j => ∫ τ in Ioc (0:ℝ) T0, cosTransform (f j) τ ^ 2) atTop
      (𝓝 (∫ τ in Ioc (0:ℝ) T0, cosTransform gs τ ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ((2 + Real.log y) / 2) ^ 2)
      (Eventually.of_forall fun j =>
        ((cosTransform_decay' (hfw j)).1.pow 2).aestronglyMeasurable) ?_ (integrable_const _)
      (ae_of_all _ fun τ => (hpt τ).pow 2)
    filter_upwards [hbound] with j hj
    refine ae_of_all _ fun τ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hj τ) 2
  have hzeroInt : ∫ τ in Ioc (0:ℝ) T0, cosTransform gs τ ^ 2 = 0 := by
    have hz' : ∀ᵐ τ ∂(volume.restrict (Ioc (0:ℝ) T0)), cosTransform gs τ = 0 :=
      ae_restrict_of_ae_restrict_of_subset hsubc hzero
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz'] with τ hτ
    simp [hτ]
  rw [hzeroInt] at hdct
  have := tendsto_nhds_unique hmass hdct
  linarith

/-- **The door.** If at every critical pair `(n, y*)` (`n ≥ 2`, `n ≤ y* ≤ n + 1`, the fixed form `W_n` nonnegative on
pole-free windows of level `y*` and not beyond) the form `W_n` has a strict lift at level `y*`, then Mathlib's
`RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_strictLifts
    (H : ∀ n : ℕ, 2 ≤ n → ∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar ≤ (n : ℝ) + 1 → PosAt n ystar →
      (∀ y : ℝ, ystar < y → ¬ PosAt n y) → Nonempty (StrictLift (n : ℝ) ystar)) :
    _root_.RiemannHypothesis := by
  apply RH.Connections.NullWindow.Wire.riemannHypothesis_of_no_critical_null_vector
  rintro ⟨n, hn, ystar, hle, hle', hpos, hneg, gs, hgs, -, hsupp, h1, -, -, -, f, hf, hlim, hW⟩
  obtain ⟨S⟩ := H n hn ystar hle hle' (hpos ystar hle le_rfl) hneg
  have hy : 1 < ystar := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact no_null_of_strictLift hy S hgs hsupp h1 hf hlim hW

end RH.Bootstrap.NullWire

#print axioms RH.Bootstrap.NullWire.tendsto_integral_sq_of_l2
#print axioms RH.Bootstrap.NullWire.limit_slack
#print axioms RH.Bootstrap.NullWire.no_null_of_strictLift
#print axioms RH.Bootstrap.NullWire.riemannHypothesis_of_strictLifts
