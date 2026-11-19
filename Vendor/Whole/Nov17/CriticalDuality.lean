-- VENDORED from intake/raw/plans_2026-11-17/critical_duality/CriticalDuality.lean@1493f853f (whole file, sealed as it is; source sha256 f5e6d25be6a4d4a230a89e2d5a0a34cd0228e9f9cc9c5e1fa6f4324fd4c523d7): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
`RH.Bootstrap.CriticalDuality` — what of an approximate far completion at a critical level is used by the door, and
whether positivity at that level gives it.

* `TailDom n y`: the form `W_n` dominates the spectral mass of level-`y` pole-free windows beyond one frequency `T`.
* `tailDom_of_approxLift`, `tailDom_of_approxFar`: approximate lifts (so approximate far completions) give it.
* `no_null_of_tailDom`: tail domination alone excludes the null vector (no duality, no far part).
* `pfLevel_succ_of_critical_tailDom`, `riemannHypothesis_of_steps_or_tail`: the door with `TailDom` in place of
  `ApproxFar`.
* `critical_obstruction`, `step_iff_no_critical_below`, `step_iff_critical_approxFar`, `step_iff_critical_tailDom`:
  at a failing step the critical level carries `PosAt` and no `TailDom`, no `ApproxLift`, no `ApproxFar`; each of the
  three at the critical levels below `n + 1` is equivalent to the step itself.
-/
import Mathlib
import Vendor.Whole.Nov16.Bootstrap

namespace RH.Bootstrap.CriticalDuality

open MeasureTheory Set Filter Topology RH.Thesis RH.Hammer.WeilCohnElkies RH.Connections.NullWindow
  RH.Bootstrap.NullWire

/-- **Tail domination of `W_n` at level `y`.** There are a frequency `T ≥ 0` and a constant `C` with
`∫_{τ > T} ĝ(τ)² ≤ C · W_n(g)` for every window `g` of level `y` with pole moment zero, where `ĝ` is the cosine
transform of `g`. On the null-window route (the door `riemannHypothesis_of_steps_or_tail`): it is the door's
hypothesis at the critical levels. -/
def TailDom (n y : ℝ) : Prop :=
  ∃ T C : ℝ, 0 ≤ T ∧ ∀ g : ℝ → ℝ, IsWindow y g → poleMoment g = 0 →
    ∫ τ in Ioi T, cosTransform g τ ^ 2 ≤ C * weilForm n g

/-- **Approximate lifts give tail domination.** An approximate lift `S` of `W_n` at level `y` gives `TailDom n y`,
with `T = max T_S 0` and `C = π/m`, where `T_S` is the lift's frequency and `m` its margin. On the null-window route
(the door `riemannHypothesis_of_steps_or_tail`): it makes that door contain the door with approximate lifts. -/
theorem tailDom_of_approxLift {n y : ℝ} (S : ApproxLift n y) : TailDom n y := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm : 0 < S.m := S.hm
  set T0 : ℝ := max S.T 0 with hT0
  have hT0nn : (0:ℝ) ≤ T0 := le_max_right _ _
  have hTT0 : S.T ≤ T0 := le_max_left _ _
  refine ⟨T0, Real.pi / S.m, hT0nn, fun g hg hM => ?_⟩
  have hsqint : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Ioi 0) := integrableOn_sq hg
  have hsub : Ioi T0 ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi hT0nn
  have hsubc : Ioc (0:ℝ) T0 ⊆ Ioi (0:ℝ) := Ioc_subset_Ioi_self
  have hsplit : ∀ F : ℝ → ℝ, IntegrableOn F (Ioi 0) →
      ∫ τ in Ioi (0:ℝ), F τ = (∫ τ in Ioc (0:ℝ) T0, F τ) + ∫ τ in Ioi T0, F τ := by
    intro F hF
    rw [← Ioc_union_Ioi_eq_Ioi hT0nn]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hF.mono_set hsubc) (hF.mono_set hsub)
  have htot : ∫ τ in Ioi (0:ℝ), cosTransform g τ ^ 2 = Real.pi * ∫ w, g w ^ 2 := by
    have h := integral_sq_spectral hg
    rw [← h]
    field_simp
  have hcN : ∫ τ in Ioc (0:ℝ) T0, cosTransform g τ ^ 2 ≤ Real.pi * ∫ w, g w ^ 2 := by
    have h := hsplit _ hsqint
    have hnn : 0 ≤ ∫ τ in Ioi T0, cosTransform g τ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioi fun τ _ => sq_nonneg _
    rw [htot] at h
    linarith
  have hK : 0 ≤ Real.pi * ∫ w, g w ^ 2 :=
    mul_nonneg hpi.le (integral_nonneg fun w => sq_nonneg _)
  -- for every `ε`, `m ∫_{τ > T0} ĝ² ≤ π W_n(g) + ε π ∫ g²`
  have htail : ∀ ε, 0 < ε → S.m * ∫ τ in Ioi T0, cosTransform g τ ^ 2
      ≤ Real.pi * weilForm n g + ε * (Real.pi * ∫ w, g w ^ 2) := by
    intro ε hε
    obtain ⟨hi, he0⟩ := S.rep ε hε g hg hM
    have he : ∫ τ in Ioi (0:ℝ), cosTransform g τ ^ 2 * S.L ε τ = Real.pi * weilForm n g := by
      rw [he0]
      field_simp
    have hA : ∫ τ in Ioi T0, S.m * cosTransform g τ ^ 2
        ≤ ∫ τ in Ioi T0, cosTransform g τ ^ 2 * S.L ε τ :=
      setIntegral_mono_on ((hsqint.mono_set hsub).const_mul _) (hi.mono_set hsub) measurableSet_Ioi
        (fun τ hτ => by
          have hL := S.far ε hε τ (hTT0.trans (le_of_lt hτ))
          nlinarith [sq_nonneg (cosTransform g τ)])
    have hB : ∫ τ in Ioc (0:ℝ) T0, (-ε) * cosTransform g τ ^ 2
        ≤ ∫ τ in Ioc (0:ℝ) T0, cosTransform g τ ^ 2 * S.L ε τ :=
      setIntegral_mono_on ((hsqint.mono_set hsubc).const_mul _) (hi.mono_set hsubc) measurableSet_Ioc
        (fun τ hτ => by
          have hL := S.low ε hε τ hτ.1
          nlinarith [sq_nonneg (cosTransform g τ)])
    have hS := hsplit _ hi
    rw [integral_const_mul] at hA hB
    rw [he] at hS
    have hc := mul_le_mul_of_nonneg_left hcN hε.le
    linarith
  have hmain : S.m * ∫ τ in Ioi T0, cosTransform g τ ^ 2 ≤ Real.pi * weilForm n g := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hK1 : 0 < (Real.pi * ∫ w, g w ^ 2) + 1 := lt_of_le_of_lt hK (lt_add_one _)
    have hε : 0 < δ / ((Real.pi * ∫ w, g w ^ 2) + 1) := div_pos hδ hK1
    have h := htail _ hε
    have e : δ / ((Real.pi * ∫ w, g w ^ 2) + 1) * (Real.pi * ∫ w, g w ^ 2) ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hK1]
      nlinarith
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith

/-- **Approximate far completions give tail domination.** For `y > 1`, an approximate far completion at level `y`
gives `TailDom n y` whenever `W_n = W_y` on the windows of level `y`. On the null-window route (the door
`riemannHypothesis_of_steps_or_tail`): it makes that door contain `riemannHypothesis_of_steps_or_critical`. -/
theorem tailDom_of_approxFar {n y : ℝ} (hy : 1 < y) (C : ApproxFar y)
    (hW : ∀ g : ℝ → ℝ, IsWindow y g → weilForm n g = weilForm y g) : TailDom n y :=
  tailDom_of_approxLift (ApproxLift.ofFar hy C hW)

/-- **Tail domination excludes the null vector.** For `y > 1`, if `W_n` dominates the tail at level `y`, there is no
square-integrable `g*` with `∫ g*² = 1`, zero for `|w| > ½ log y`, that is an `L²` limit of windows of level `y` with
pole moment zero whose forms `W_n` tend to 0. On the null-window route (the door
`riemannHypothesis_of_steps_or_tail`). -/
theorem no_null_of_tailDom {n y : ℝ} (hy : 1 < y) (hT : TailDom n y) {gs : ℝ → ℝ}
    (hgs : MemLp gs 2 volume) (hsupp : ∀ w, Real.log y / 2 < |w| → gs w = 0)
    (h1 : ∫ w, gs w ^ 2 = 1) {f : ℕ → ℝ → ℝ}
    (hf : ∀ j, IsWindow y (f j) ∧ poleMoment (f j) = 0)
    (hlim : Tendsto (fun j => ∫ w, (f j w - gs w) ^ 2) atTop (𝓝 0))
    (hW : Tendsto (fun j => weilForm n (f j)) atTop (𝓝 0)) : False := by
  obtain ⟨T0, C, hT0nn, hdom⟩ := hT
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfw : ∀ j, IsWindow y (f j) := fun j => (hf j).1
  have hpt : ∀ τ, Tendsto (fun j => cosTransform (f j) τ) atTop (𝓝 (cosTransform gs τ)) :=
    fun τ => tendsto_cosTransform_of_l2 hfw hgs hsupp hlim τ
  have hN : Tendsto (fun j => ∫ w, f j w ^ 2) atTop (𝓝 1) := by
    have h := tendsto_integral_sq_of_l2 hfw hgs hlim
    rwa [h1] at h
  have hsqint : ∀ j, IntegrableOn (fun τ => cosTransform (f j) τ ^ 2) (Ioi 0) := fun j => integrableOn_sq (hfw j)
  have hsub : Ioi T0 ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi hT0nn
  have hsubc : Ioc (0:ℝ) T0 ⊆ Ioi (0:ℝ) := Ioc_subset_Ioi_self
  have htot : ∀ j, ∫ τ in Ioi (0:ℝ), cosTransform (f j) τ ^ 2 = Real.pi * ∫ w, f j w ^ 2 := by
    intro j
    have h := integral_sq_spectral (hfw j)
    rw [← h]
    field_simp
  have hsplit : ∀ j, ∫ τ in Ioi (0:ℝ), cosTransform (f j) τ ^ 2
      = (∫ τ in Ioc (0:ℝ) T0, cosTransform (f j) τ ^ 2) + ∫ τ in Ioi T0, cosTransform (f j) τ ^ 2 := by
    intro j
    rw [← Ioc_union_Ioi_eq_Ioi hT0nn]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((hsqint j).mono_set hsubc) ((hsqint j).mono_set hsub)
  have hCW : Tendsto (fun j => C * weilForm n (f j)) atTop (𝓝 0) := by
    have h := hW.const_mul C
    rwa [mul_zero] at h
  -- Fatou beyond `T0`: the limit transform has no mass there
  have hmeasA : Measurable (cosTransform gs) :=
    measurable_of_tendsto_metrizable (fun j => (cosTransform_decay' (hfw j)).1.measurable)
      (tendsto_pi_nhds.mpr hpt)
  have hfat : ∀ δ, 0 < δ → IntegrableOn (fun τ => cosTransform gs τ ^ 2) (Ioi T0) ∧
      ∫ τ in Ioi T0, cosTransform gs τ ^ 2 ≤ δ := by
    intro δ hδ
    refine fatou_real (μ := volume.restrict (Ioi T0)) (F := fun j τ => cosTransform (f j) τ ^ 2)
      (fun i => ae_of_all _ fun τ => sq_nonneg _)
      (fun i => (cosTransform_decay' (hfw i)).1.measurable.pow_const 2)
      (fun i => (hsqint i).mono_set hsub) (fun τ => (hpt τ).pow 2) ?_
    filter_upwards [hCW.eventually (eventually_le_nhds hδ)] with j hj
    exact (hdom _ (hf j).1 (hf j).2).trans hj
  have hray : ∀ᵐ τ ∂(volume.restrict (Ioi T0)), cosTransform gs τ = 0 := by
    have hai := (hfat 1 one_pos).1
    have hle : ∫ τ in Ioi T0, cosTransform gs τ ^ 2 ≤ 0 :=
      le_of_forall_pos_le_add fun δ hδ => by simpa using (hfat δ hδ).2
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi T0)] fun τ => cosTransform gs τ ^ 2 :=
      ae_of_all _ fun τ => sq_nonneg _
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hai).mp
      (le_antisymm hle (integral_nonneg_of_ae hnn))
    filter_upwards [hz] with τ h
    exact (pow_eq_zero_iff two_ne_zero).mp h
  have hall := cosTransform_eq_zero_of_ae_ray (half_pos (Real.log_pos hy)) hgs hsupp hray
  -- dominated convergence on `(0, T0]`: the windows' low-frequency mass tends to `0`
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
  have hzeroInt : ∫ τ in Ioc (0:ℝ) T0, cosTransform gs τ ^ 2 = 0 := by simp [hall]
  rw [hzeroInt] at hdct
  -- the total mass `π ∫ f_j²` tends to `π` and is at most the low part plus `C W_n(f_j)`, which tends to `0`
  have hup : Tendsto (fun j => (∫ τ in Ioc (0:ℝ) T0, cosTransform (f j) τ ^ 2) + C * weilForm n (f j)) atTop
      (𝓝 (0 + 0)) := hdct.add hCW
  have hle : Real.pi * 1 ≤ 0 + 0 := by
    refine le_of_tendsto_of_tendsto' (hN.const_mul Real.pi) hup fun j => ?_
    have h := hsplit j
    rw [htot j] at h
    have := hdom _ (hf j).1 (hf j).2
    linarith
  linarith

/-- **One step from tail domination at the critical levels.** For `n ≥ 2` with `PFLevel n`: if `W_n` dominates the
tail at every critical level `y*` in `[n, n + 1]`, that is at every `y*` with `PosAt n y*` and with `PosAt n y` false
for all `y > y*`, then `PFLevel (n + 1)` holds. On the null-window route (the door
`riemannHypothesis_of_steps_or_tail`). -/
theorem pfLevel_succ_of_critical_tailDom {n : ℕ} (hn : 2 ≤ n) (hPF : RH.Thesis.Transfer.PFLevel (n : ℝ))
    (H : ∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar ≤ (n : ℝ) + 1 → PosAt n ystar →
      (∀ y : ℝ, ystar < y → ¬ PosAt n y) → TailDom (n : ℝ) ystar) :
    RH.Thesis.Transfer.PFLevel ((n : ℝ) + 1) := by
  refine (RH.Stitch.TransferStep.widen_core_iff hn).mp fun g hg hgM => ?_
  by_contra hneg
  obtain ⟨ystar, h1, h2, h3, h4, gs, hnull, f, hf, hlim, hW⟩ :=
    null_vector_of_failure_vendored hn hPF hg hgM (not_le.mp hneg)
  have hy : 1 < ystar := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact no_null_of_tailDom hy (H ystar h1 h2 (h3 ystar h1 le_rfl) h4) hnull.1 hnull.2.2.1 hnull.2.2.2.1
    hf hlim hW

/-- **The door with tail domination.** If for every `n ≥ 3` with `PFLevel n` either `PFLevel (n + 1)` holds, or `W_n`
dominates the tail at every critical level `y*` in `[n, n + 1]` with `y* ≥ 7/2`, then Mathlib's `RiemannHypothesis`
holds. The door of the null-window route at the critical level; `riemannHypothesis_of_steps_or_critical` is its case
where the tail domination comes from approximate far completions (`tailDom_of_approxFar`). Its open input is tail
domination at the critical levels, which `step_iff_critical_tailDom` shows is the step itself. -/
theorem riemannHypothesis_of_steps_or_tail
    (H : ∀ n : ℕ, 3 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      RH.Thesis.Transfer.PFLevel ((n : ℝ) + 1) ∨
      (∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar ≤ (n : ℝ) + 1 → 7 / 2 ≤ ystar → PosAt n ystar →
        (∀ y : ℝ, ystar < y → ¬ PosAt n y) → TailDom (n : ℝ) ystar)) :
    _root_.RiemannHypothesis := by
  have all : ∀ n : ℕ, 3 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have h := RH.LevelThree.Band.Wire.pfLevel_of_le_seven_halves (y := 3) (by norm_num) (by norm_num)
      exact_mod_cast h
    | succ n hn ih =>
      have hn2 : 2 ≤ n := by omega
      have hstep : RH.Thesis.Transfer.PFLevel ((n : ℝ) + 1) := by
        rcases H n hn ih with h | h
        · exact h
        · exact pfLevel_succ_of_critical_tailDom hn2 ih fun ystar hle hle' hpos hneg =>
            h ystar hle hle' (critical_ge_seven_halves hn hle hneg) hpos hneg
      exact_mod_cast hstep
  exact RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four fun n hn => all n (by omega)

/-! ## The obstruction: at a failing step the critical level has positivity and nothing more -/

/-- **At a failing step, the critical level carries positivity and no tail domination, no approximate lift and no
approximate far completion.** For `n ≥ 2` with `PFLevel n` and a window `g` of level `n + 1` with pole moment zero and
`W_n(g) < 0`, there is a level `y*` in `[n, n + 1)` with `PosAt n y*`, with `PosAt n y` false for every `y > y*`, with
no tail domination of `W_n` at `y*`, and with no approximate lift and no approximate far completion at `y*`. On the
null-window route (the door `riemannHypothesis_of_steps_or_tail`): the door's open input cannot come from positivity
at the critical level. -/
theorem critical_obstruction {n : ℕ} (hn : 2 ≤ n) (hPF : RH.Thesis.Transfer.PFLevel (n : ℝ)) {g : ℝ → ℝ}
    (hg : IsWindow ((n : ℝ) + 1) g) (hgM : poleMoment g = 0) (hneg : weilForm n g < 0) :
    ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar < (n : ℝ) + 1 ∧ PosAt n ystar ∧ (∀ y, ystar < y → ¬ PosAt n y) ∧
      ¬ TailDom (n : ℝ) ystar ∧ IsEmpty (ApproxLift (n : ℝ) ystar) ∧ IsEmpty (ApproxFar ystar) := by
  obtain ⟨ystar, h1, h2, h3, h4, gs, hnull, f, hf, hlim, hW⟩ :=
    null_vector_of_failure_vendored hn hPF hg hgM hneg
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hy : 1 < ystar := by linarith
  have hnoT : ¬ TailDom (n : ℝ) ystar := fun hT =>
    no_null_of_tailDom hy hT hnull.1 hnull.2.2.1 hnull.2.2.2.1 hf hlim hW
  have hlt : ystar < (n : ℝ) + 1 := by
    rcases lt_or_eq_of_le h2 with h | h
    · exact h
    · exfalso
      have hp := h3 ystar h1 le_rfl
      rw [h] at hp
      exact absurd (hp g hg hgM) (not_le.mpr hneg)
  have hWeq : ∀ g' : ℝ → ℝ, IsWindow ystar g' → weilForm (n : ℝ) g' = weilForm ystar g' :=
    fun g' _ => weilForm_eq_of_floor ((Nat.floor_eq_iff (by linarith)).mpr ⟨h1, hlt⟩) g'
  refine ⟨ystar, h1, hlt, h3 ystar h1 le_rfl, h4, hnoT, ⟨fun S => hnoT (tailDom_of_approxLift S)⟩,
    ⟨fun C => hnoT (tailDom_of_approxFar hy C hWeq)⟩⟩

/-- **The step is the absence of a critical level below `n + 1`.** For `n ≥ 2` with `PFLevel n`, `PFLevel (n + 1)`
holds exactly when no `y*` in `[n, n + 1)` has `PosAt n y*` together with `PosAt n y` false for all `y > y*`. On the
null-window route (the door `riemannHypothesis_of_steps_or_tail`). -/
theorem step_iff_no_critical_below {n : ℕ} (hn : 2 ≤ n) (hPF : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    RH.Thesis.Transfer.PFLevel ((n : ℝ) + 1) ↔
      ∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar < (n : ℝ) + 1 → PosAt n ystar →
        ¬ (∀ y : ℝ, ystar < y → ¬ PosAt n y) := by
  constructor
  · intro hstep ystar _ hlt _ hneg
    exact hneg ((n : ℝ) + 1) hlt ((RH.Stitch.TransferStep.widen_core_iff hn).mpr hstep)
  · intro H
    refine (RH.Stitch.TransferStep.widen_core_iff hn).mp fun g hg hgM => ?_
    by_contra hneg
    obtain ⟨ystar, h1, hlt, hpos, h4, -⟩ := critical_obstruction hn hPF hg hgM (not_le.mp hneg)
    exact H ystar h1 hlt hpos h4

/-- **Approximate far completions at the critical levels below `n + 1` are the step.** For `n ≥ 2` with `PFLevel n`,
`PFLevel (n + 1)` holds exactly when every critical level `y*` in `[n, n + 1)` of `W_n` carries an approximate far
completion: the duality `PosAt n y* → ApproxFar y*` at a critical level holds exactly when there is no such level. On
the null-window route: the open input of `riemannHypothesis_of_steps_or_critical` is the step itself. -/
theorem step_iff_critical_approxFar {n : ℕ} (hn : 2 ≤ n) (hPF : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    RH.Thesis.Transfer.PFLevel ((n : ℝ) + 1) ↔
      ∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar < (n : ℝ) + 1 → PosAt n ystar →
        (∀ y : ℝ, ystar < y → ¬ PosAt n y) → Nonempty (ApproxFar ystar) := by
  constructor
  · intro hstep ystar h1 hlt hpos hneg
    exact absurd hneg ((step_iff_no_critical_below hn hPF).mp hstep ystar h1 hlt hpos)
  · intro H
    refine (RH.Stitch.TransferStep.widen_core_iff hn).mp fun g hg hgM => ?_
    by_contra hneg
    obtain ⟨ystar, h1, hlt, hpos, h4, -, -, hE⟩ := critical_obstruction hn hPF hg hgM (not_le.mp hneg)
    obtain ⟨C⟩ := H ystar h1 hlt hpos h4
    exact hE.false C

/-- **Tail domination at the critical levels below `n + 1` is the step.** For `n ≥ 2` with `PFLevel n`,
`PFLevel (n + 1)` holds exactly when `W_n` dominates the tail at every critical level `y*` in `[n, n + 1)`. On the
null-window route: the open input of the door `riemannHypothesis_of_steps_or_tail` is the step itself. -/
theorem step_iff_critical_tailDom {n : ℕ} (hn : 2 ≤ n) (hPF : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    RH.Thesis.Transfer.PFLevel ((n : ℝ) + 1) ↔
      ∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar < (n : ℝ) + 1 → PosAt n ystar →
        (∀ y : ℝ, ystar < y → ¬ PosAt n y) → TailDom (n : ℝ) ystar := by
  constructor
  · intro hstep ystar h1 hlt hpos hneg
    exact absurd hneg ((step_iff_no_critical_below hn hPF).mp hstep ystar h1 hlt hpos)
  · intro H
    refine (RH.Stitch.TransferStep.widen_core_iff hn).mp fun g hg hgM => ?_
    by_contra hneg
    obtain ⟨ystar, h1, hlt, hpos, h4, hnoT, -⟩ := critical_obstruction hn hPF hg hgM (not_le.mp hneg)
    exact hnoT (H ystar h1 hlt hpos h4)

/-! ## The other necessary condition: positivity on the nonnegative part of the span (the Farkas side) -/

/-- **Approximate lifts give the Farkas condition.** Given an approximate lift of `W_n` at level `y`, finitely many
windows `g_i` of level `y` with pole moment zero, and real coefficients `c_i` with `Σ c_i ĝ_i(τ)² ≥ 0` at every
`τ > 0`, the sum `Σ c_i W_n(g_i)` is non-negative. The coefficients may be negative, so this is positivity of `W_n` on
the nonnegative elements of the span of the `ĝ_i²`, not only on their cone; the lift's margin is not used. On the
null-window route: a consequence of an approximate lift that the door `riemannHypothesis_of_steps_or_tail` does not
use. -/
theorem farkas_of_approxLift {n y : ℝ} (S : ApproxLift n y) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, IsWindow y (g i)) (hM : ∀ i ∈ s, poleMoment (g i) = 0)
    (hpos : ∀ τ, 0 < τ → 0 ≤ ∑ i ∈ s, c i * cosTransform (g i) τ ^ 2) :
    0 ≤ ∑ i ∈ s, c i * weilForm n (g i) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set Φ : ℝ → ℝ := fun τ => ∑ i ∈ s, c i * cosTransform (g i) τ ^ 2 with hΦ
  have hΦint : IntegrableOn Φ (Ioi 0) := by
    refine integrable_finset_sum _ fun i hi => ?_
    exact (integrableOn_sq (hg i hi)).const_mul _
  have key : ∀ ε, 0 < ε → -ε * ∫ τ in Ioi (0:ℝ), Φ τ ≤ Real.pi * ∑ i ∈ s, c i * weilForm n (g i) := by
    intro ε hε
    have hrep : ∀ i ∈ s, IntegrableOn (fun τ => cosTransform (g i) τ ^ 2 * S.L ε τ) (Ioi 0) ∧
        Real.pi * weilForm n (g i) = ∫ τ in Ioi (0:ℝ), cosTransform (g i) τ ^ 2 * S.L ε τ := by
      intro i hi
      obtain ⟨h1, h2⟩ := S.rep ε hε (g i) (hg i hi) (hM i hi)
      refine ⟨h1, ?_⟩
      rw [h2]
      field_simp
    have hsum : Real.pi * ∑ i ∈ s, c i * weilForm n (g i)
        = ∫ τ in Ioi (0:ℝ), Φ τ * S.L ε τ := by
      rw [Finset.mul_sum]
      have e1 : ∀ i ∈ s, Real.pi * (c i * weilForm n (g i))
          = ∫ τ in Ioi (0:ℝ), c i * (cosTransform (g i) τ ^ 2 * S.L ε τ) := by
        intro i hi
        rw [integral_const_mul, ← (hrep i hi).2]
        ring
      rw [Finset.sum_congr rfl e1, ← integral_finset_sum _ fun i hi => ((hrep i hi).1.const_mul (c i))]
      congr 1
      funext τ
      simp only [hΦ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hΦL : IntegrableOn (fun τ => Φ τ * S.L ε τ) (Ioi 0) := by
      have h := integrable_finset_sum s fun i hi => ((hrep i hi).1.const_mul (c i))
      refine h.congr (ae_of_all _ fun τ => ?_)
      simp only [hΦ, Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum, ← integral_const_mul]
    refine setIntegral_mono_on (hΦint.const_mul _) hΦL measurableSet_Ioi fun τ hτ => ?_
    have h1 := hpos τ hτ
    have h2 := S.low ε hε τ hτ
    nlinarith
  have hI : 0 ≤ ∫ τ in Ioi (0:ℝ), Φ τ := setIntegral_nonneg measurableSet_Ioi fun τ hτ => hpos τ hτ
  have hle : 0 ≤ Real.pi * ∑ i ∈ s, c i * weilForm n (g i) := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hK1 : 0 < (∫ τ in Ioi (0:ℝ), Φ τ) + 1 := lt_of_le_of_lt hI (lt_add_one _)
    have hε : 0 < δ / ((∫ τ in Ioi (0:ℝ), Φ τ) + 1) := div_pos hδ hK1
    have h := key _ hε
    have e : δ / ((∫ τ in Ioi (0:ℝ), Φ τ) + 1) * (∫ τ in Ioi (0:ℝ), Φ τ) ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hK1]
      nlinarith
    nlinarith
  exact (mul_nonneg_iff_of_pos_left hpi).mp hle

/-- **Approximate far completions give the Farkas condition.** For `y > 1` and an approximate far completion at level
`y`, with windows and coefficients as in `farkas_of_approxLift`, the sum `Σ c_i W_y(g_i)` is non-negative. On the
null-window route: a consequence of an approximate far completion that the door
`riemannHypothesis_of_steps_or_tail` does not use. -/
theorem farkas_of_approxFar {y : ℝ} (hy : 1 < y) (C : ApproxFar y) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, IsWindow y (g i)) (hM : ∀ i ∈ s, poleMoment (g i) = 0)
    (hpos : ∀ τ, 0 < τ → 0 ≤ ∑ i ∈ s, c i * cosTransform (g i) τ ^ 2) :
    0 ≤ ∑ i ∈ s, c i * weilForm y (g i) :=
  farkas_of_approxLift (ApproxLift.ofFar hy C fun _ _ => rfl) s c g hg hM hpos

end RH.Bootstrap.CriticalDuality

#print axioms RH.Bootstrap.CriticalDuality.tailDom_of_approxLift
#print axioms RH.Bootstrap.CriticalDuality.tailDom_of_approxFar
#print axioms RH.Bootstrap.CriticalDuality.no_null_of_tailDom
#print axioms RH.Bootstrap.CriticalDuality.pfLevel_succ_of_critical_tailDom
#print axioms RH.Bootstrap.CriticalDuality.riemannHypothesis_of_steps_or_tail
#print axioms RH.Bootstrap.CriticalDuality.critical_obstruction
#print axioms RH.Bootstrap.CriticalDuality.step_iff_no_critical_below
#print axioms RH.Bootstrap.CriticalDuality.step_iff_critical_approxFar
#print axioms RH.Bootstrap.CriticalDuality.step_iff_critical_tailDom
#print axioms RH.Bootstrap.CriticalDuality.farkas_of_approxLift
#print axioms RH.Bootstrap.CriticalDuality.farkas_of_approxFar
