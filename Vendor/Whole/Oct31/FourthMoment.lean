-- VENDORED from intake/raw/plans_2026-10-31/sonnet_grind/FourthMoment.lean@a0af13f0 (whole file, sealed as it is; source sha256 bef893a4d60b012cbdec8ae1db0bf0ad6c028a0374c354f0a99e36a9a075f7a8): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_FreeItems_archWeight_abs_le_linear
import Theorems.Thm_RH_FreeItems_continuous_archWeight
import Theorems.Thm_RH_FreeItems_archWeight_eq_digamma
import Theorems.Thm_RH_Thesis_Golden_archKernel_mono

open RH.Thesis

namespace RH.Thesis.SonnetGrind

lemma archKernel_eq_archWeight_sub (τ : ℝ) :
    archKernel τ = RH.WeilParity.archWeight τ - Real.log Real.pi := by
  rw [RH.FreeItems.archWeight_eq_digamma]
  unfold archKernel
  push_cast
  ring_nf

theorem archKernel_continuous : Continuous archKernel := by
  have h : archKernel = fun τ => RH.WeilParity.archWeight τ - Real.log Real.pi := by
    funext τ; exact archKernel_eq_archWeight_sub τ
  rw [h]
  exact RH.FreeItems.continuous_archWeight.sub continuous_const

theorem archKernel_abs_le_linear : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, |archKernel τ| ≤ C * (1 + |τ|) := by
  refine ⟨(60 + |Real.eulerMascheroniConstant|) + |Real.log Real.pi|, by positivity, fun τ => ?_⟩
  rw [archKernel_eq_archWeight_sub]
  have h1 := RH.FreeItems.archWeight_abs_le_linear τ
  have h2 : (1 : ℝ) ≤ 1 + |τ| := by linarith [abs_nonneg τ]
  calc |RH.WeilParity.archWeight τ - Real.log Real.pi|
      ≤ |RH.WeilParity.archWeight τ| + |Real.log Real.pi| := abs_sub _ _
    _ ≤ (60 + |Real.eulerMascheroniConstant|) * (1 + |τ|) + |Real.log Real.pi| * (1 + |τ|) := by
        have h3 : |Real.log Real.pi| ≤ |Real.log Real.pi| * (1 + |τ|) := by
          nlinarith [abs_nonneg (Real.log Real.pi), abs_nonneg τ]
        linarith
    _ = _ := by ring


open MeasureTheory

/-- set integral of a constant over `Ioc a b` -/
lemma integral_const_Ioc' (M a b : ℝ) (hab : a ≤ b) :
    (∫ _τ in Set.Ioc a b, M) = M * (b - a) := by
  rw [setIntegral_const]
  have hvol : (volume.real (Set.Ioc a b)) = b - a := by
    rw [MeasureTheory.measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  rw [hvol, smul_eq_mul, mul_comm]

/-- a rectangle times a continuous function: integrable, and its `Ioi 0` integral. -/
lemma piece (M a b : ℝ) (ha : 0 ≤ a) {h : ℝ → ℝ} (hh : Continuous h) :
    Integrable (fun τ => (Set.Ioc a b).indicator (fun _ => M) τ * h τ) ∧
    ∫ τ in Set.Ioi (0:ℝ), (Set.Ioc a b).indicator (fun _ => M) τ * h τ
      = M * ∫ τ in Set.Ioc a b, h τ := by
  have hfun : (fun τ => (Set.Ioc a b).indicator (fun _ => M) τ * h τ)
      = (Set.Ioc a b).indicator (fun τ => M * h τ) := by
    funext τ
    by_cases hτ : τ ∈ Set.Ioc a b <;> simp [hτ]
  have hint : IntegrableOn (fun τ => M * h τ) (Set.Ioc a b) := by
    have : ContinuousOn (fun τ => M * h τ) (Set.Icc a b) :=
      (continuous_const.mul hh).continuousOn
    exact (this.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact (integrable_indicator_iff measurableSet_Ioc).2 hint
  · rw [hfun, setIntegral_indicator measurableSet_Ioc]
    have : Set.Ioi (0:ℝ) ∩ Set.Ioc a b = Set.Ioc a b := by
      apply Set.inter_eq_right.mpr
      intro τ hτ; exact lt_of_le_of_lt ha hτ.1
    rw [this, integral_const_mul]


lemma params (M P V₀ ε C B : ℝ) (hM : 0 < M) (hP : 0 < P) (hV₀ : 0 ≤ V₀) (hε : 0 < ε)
    (hC0 : 0 ≤ C) (hB0 : 0 ≤ B) :
    ∃ τa η : ℝ, 1 ≤ τa ∧ P / M ≤ τa ∧ 0 < η ∧ η ≤ P / M ∧ η ≤ 1 ∧
      M * (η * τa ^ 4) = V₀ + 1 ∧ (M * η) * (C * (2 + τa) + B) < ε := by
  obtain ⟨τs, hτsdef⟩ : ∃ τs : ℝ, τs = P / M := ⟨_, rfl⟩
  rw [← hτsdef]
  have hτs : 0 < τs := by rw [hτsdef]; positivity
  have hV1 : (0:ℝ) < V₀ + 1 := by linarith
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = (V₀ + 1) * (3 * C + B) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQdef]; positivity
  obtain ⟨τa, hτadef⟩ : ∃ τa : ℝ, τa = 1 + τs + (V₀ + 1) / P + (V₀ + 1) / M + 2 * Q / ε := ⟨_, rfl⟩
  have hterm1 : (0:ℝ) ≤ (V₀ + 1) / P := by positivity
  have hterm2 : (0:ℝ) ≤ (V₀ + 1) / M := by positivity
  have hterm3 : (0:ℝ) ≤ 2 * Q / ε := by positivity
  have hτa1 : (1:ℝ) ≤ τa := by rw [hτadef]; linarith
  have hτa0 : (0:ℝ) < τa := by linarith
  have hτats : τs ≤ τa := by rw [hτadef]; linarith
  have hbP : (V₀ + 1) / P ≤ τa := by rw [hτadef]; linarith
  have hbM : (V₀ + 1) / M ≤ τa := by rw [hτadef]; linarith
  have hbQ : 2 * Q / ε ≤ τa - 1 := by rw [hτadef]; linarith
  have hτa4 : τa ≤ τa ^ 4 := le_self_pow₀ hτa1 (by norm_num)
  have hτa4pos : 0 < τa ^ 4 := by positivity
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = (V₀ + 1) / (M * τa ^ 4) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηdef]; positivity
  have hMη : M * η = (V₀ + 1) / τa ^ 4 := by rw [hηdef]; field_simp
  have hMη' : M * η * τa ^ 4 = V₀ + 1 := by rw [hMη]; field_simp
  refine ⟨τa, η, hτa1, hτats, hη0, ?_, ?_, ?_, ?_⟩
  · have h1 : (V₀ + 1) / P ≤ τa ^ 4 := le_trans hbP hτa4
    rw [div_le_iff₀ hP] at h1
    rw [hηdef, hτsdef, div_le_div_iff₀ (by positivity) hM]
    nlinarith [mul_le_mul_of_nonneg_left h1 hM.le]
  · have h1 : (V₀ + 1) / M ≤ τa ^ 4 := le_trans hbM hτa4
    rw [div_le_iff₀ hM] at h1
    nlinarith
  · linarith [hMη']
  · rw [hMη, div_mul_eq_mul_div, div_lt_iff₀ hτa4pos]
    have e1 : (V₀ + 1) * (C * (2 + τa) + B) ≤ Q * τa := by
      rw [hQdef]
      have : C * (2 + τa) + B ≤ (3 * C + B) * τa := by
        nlinarith [mul_nonneg hC0 (sub_nonneg.2 hτa1), mul_nonneg hB0 (sub_nonneg.2 hτa1)]
      calc (V₀ + 1) * (C * (2 + τa) + B) ≤ (V₀ + 1) * ((3 * C + B) * τa) :=
            mul_le_mul_of_nonneg_left this hV1.le
        _ = _ := by ring
    have e2 : Q < ε * τa := by
      have : 2 * Q ≤ ε * (τa - 1) := by
        have := (div_le_iff₀ hε).mp hbQ
        linarith
      nlinarith
    have e3 : τa ≤ τa ^ 2 := by nlinarith
    have e4 : τa ^ 2 ≤ τa ^ 4 := by
      have := pow_le_pow_right₀ hτa1 (show 2 ≤ 4 by norm_num)
      exact this
    nlinarith [mul_pos hε hτa0]

theorem fourth_moment_no_gain (M P V₀ ε : ℝ) (hM : 0 < M) (hP : 0 < P)
    (hV₀ : 0 ≤ V₀) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, (∀ τ, 0 ≤ f τ) ∧ (∀ τ, f τ ≤ M) ∧
      (∫ τ in Set.Ioi (0 : ℝ), f τ) = P ∧
      V₀ ≤ ∫ τ in Set.Ioi (0 : ℝ), τ ^ 4 * f τ ∧
      (∫ τ in Set.Ioi (0 : ℝ), f τ * archKernel τ)
        < M * (∫ τ in Set.Ioc (0 : ℝ) (P / M), archKernel τ) + ε := by
  obtain ⟨τs, hτsdef⟩ : ∃ τs : ℝ, τs = P / M := ⟨_, rfl⟩
  have hτs : 0 < τs := by rw [hτsdef]; positivity
  obtain ⟨C, hC0, hC⟩ := archKernel_abs_le_linear
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = |archKernel 0| := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; exact abs_nonneg _
  obtain ⟨τa, η, hτa1, hτats, hη0, hη_le_τs, hη_le_one, hmom, hsmall⟩ :=
    params M P V₀ ε C B hM hP hV₀ hε hC0 hB0
  rw [← hτsdef] at hτats hη_le_τs ⊢
  have hτa0 : (0:ℝ) < τa := by linarith
  obtain ⟨τnear, hτneardef⟩ : ∃ τnear : ℝ, τnear = τs - η := ⟨_, rfl⟩
  have hτnear0 : 0 ≤ τnear := by rw [hτneardef]; linarith
  have hτnear_le_τa : τnear ≤ τa := by rw [hτneardef]; linarith
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ, f = fun τ => (Set.Ioc (0:ℝ) τnear).indicator (fun _ => M) τ
      + (Set.Ioc τa (τa + η)).indicator (fun _ => M) τ := ⟨_, rfl⟩
  have hdisj : ∀ τ, ¬ (τ ∈ Set.Ioc (0:ℝ) τnear ∧ τ ∈ Set.Ioc τa (τa + η)) := by
    rintro τ ⟨h1, h2⟩
    linarith [h1.2, h2.1]
  have hf0 : ∀ τ, 0 ≤ f τ := by
    intro τ
    rw [hfdef]
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => hM.le) τ) (Set.indicator_nonneg (fun _ _ => hM.le) τ)
  have hfM : ∀ τ, f τ ≤ M := by
    intro τ
    rw [hfdef]
    by_cases h1 : τ ∈ Set.Ioc (0:ℝ) τnear
    · have h2 : τ ∉ Set.Ioc τa (τa + η) := fun h2 => hdisj τ ⟨h1, h2⟩
      simp [h1, h2]
    · by_cases h2 : τ ∈ Set.Ioc τa (τa + η)
      · simp [h1, h2]
      · simp [h1, h2]; exact hM.le
  -- generic formula
  have hform : ∀ {h : ℝ → ℝ}, Continuous h →
      ∫ τ in Set.Ioi (0:ℝ), f τ * h τ
        = M * (∫ τ in Set.Ioc (0:ℝ) τnear, h τ) + M * ∫ τ in Set.Ioc τa (τa + η), h τ := by
    intro h hh
    have p1 := piece M 0 τnear le_rfl hh
    have p2 := piece M τa (τa + η) (by linarith) hh
    have : (fun τ => f τ * h τ) = fun τ =>
        (Set.Ioc (0:ℝ) τnear).indicator (fun _ => M) τ * h τ
        + (Set.Ioc τa (τa + η)).indicator (fun _ => M) τ * h τ := by
      funext τ; rw [hfdef]; ring
    rw [this, integral_add p1.1.integrableOn p2.1.integrableOn, p1.2, p2.2]
  refine ⟨f, hf0, hfM, ?_, ?_, ?_⟩
  · -- mass
    have h := hform (h := fun _ => (1:ℝ)) continuous_const
    simp only [mul_one] at h
    rw [h, integral_const_Ioc' 1 _ _ hτnear0, integral_const_Ioc' 1 _ _ (by linarith)]
    rw [hτneardef, hτsdef]; field_simp; ring
  · -- fourth moment
    have h := hform (h := fun τ => τ ^ 4) (continuous_pow 4)
    have e : (fun τ => τ ^ 4 * f τ) = fun τ => f τ * τ ^ 4 := by funext τ; ring
    rw [e, h]
    have hnear : 0 ≤ ∫ τ in Set.Ioc (0:ℝ) τnear, τ ^ 4 :=
      setIntegral_nonneg measurableSet_Ioc (fun τ hτ => by have := hτ.1; positivity)
    have hslab : η * τa ^ 4 ≤ ∫ τ in Set.Ioc τa (τa + η), τ ^ 4 := by
      have hi1 : IntegrableOn (fun _ : ℝ => τa ^ 4) (Set.Ioc τa (τa + η)) :=
        (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hi2 : IntegrableOn (fun τ : ℝ => τ ^ 4) (Set.Ioc τa (τa + η)) :=
        ((continuous_pow 4).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hmono := setIntegral_mono_on hi1 hi2 measurableSet_Ioc
        (fun τ hτ => pow_le_pow_left₀ hτa0.le hτ.1.le 4)
      rw [integral_const_Ioc' _ _ _ (by linarith)] at hmono
      have : τa + η - τa = η := by ring
      rw [this] at hmono
      linarith
    have h5 : M * (η * τa ^ 4) ≤ M * ∫ τ in Set.Ioc τa (τa + η), τ ^ 4 :=
      mul_le_mul_of_nonneg_left hslab hM.le
    have h6 : 0 ≤ M * ∫ τ in Set.Ioc (0:ℝ) τnear, τ ^ 4 := mul_nonneg hM.le hnear
    linarith
  · -- arch integral
    have h := hform (h := archKernel) archKernel_continuous
    rw [h]
    have hk := archKernel_continuous
    have hsplit : (∫ τ in Set.Ioc (0:ℝ) τs, archKernel τ)
        = (∫ τ in Set.Ioc (0:ℝ) τnear, archKernel τ) + ∫ τ in Set.Ioc τnear τs, archKernel τ := by
      rw [← intervalIntegral.integral_of_le hτs.le, ← intervalIntegral.integral_of_le hτnear0,
        ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_add_adjacent_intervals (hk.intervalIntegrable _ _)
          (hk.intervalIntegrable _ _)]
    have hlow : η * archKernel 0 ≤ ∫ τ in Set.Ioc τnear τs, archKernel τ := by
      have hi1 : IntegrableOn (fun _ : ℝ => archKernel 0) (Set.Ioc τnear τs) :=
        (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hi2 : IntegrableOn archKernel (Set.Ioc τnear τs) :=
        (hk.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hmono := setIntegral_mono_on hi1 hi2 measurableSet_Ioc
        (fun τ hτ => Golden.archKernel_mono le_rfl (le_trans hτnear0 hτ.1.le))
      rw [integral_const_Ioc' _ _ _ (by linarith)] at hmono
      have : τs - τnear = η := by rw [hτneardef]; ring
      rw [this] at hmono
      linarith
    have hup : ∫ τ in Set.Ioc τa (τa + η), archKernel τ ≤ η * (C * (2 + τa)) := by
      have hi1 : IntegrableOn archKernel (Set.Ioc τa (τa + η)) :=
        (hk.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hi2 : IntegrableOn (fun _ : ℝ => C * (2 + τa)) (Set.Ioc τa (τa + η)) :=
        (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hmono := setIntegral_mono_on hi1 hi2 measurableSet_Ioc (fun τ hτ => by
        have h1 := hC τ
        have h2 : |τ| ≤ 1 + τa := by
          rw [abs_of_pos (by linarith [hτ.1])]; linarith [hτ.2]
        calc archKernel τ ≤ |archKernel τ| := le_abs_self _
          _ ≤ C * (1 + |τ|) := h1
          _ ≤ C * (2 + τa) := by apply mul_le_mul_of_nonneg_left _ hC0; linarith)
      rw [integral_const_Ioc' _ _ _ (by linarith)] at hmono
      have : τa + η - τa = η := by ring
      rw [this] at hmono
      linarith
    rw [hsplit]
    have hB : -(archKernel 0) ≤ B := by rw [hBdef]; exact neg_le_abs _
    have h1 : (∫ τ in Set.Ioc τa (τa + η), archKernel τ)
        - (∫ τ in Set.Ioc τnear τs, archKernel τ) ≤ η * (C * (2 + τa) + B) := by
      nlinarith
    have h2 : M * ((∫ τ in Set.Ioc τa (τa + η), archKernel τ)
        - (∫ τ in Set.Ioc τnear τs, archKernel τ)) ≤ M * (η * (C * (2 + τa) + B)) :=
      mul_le_mul_of_nonneg_left h1 hM.le
    have h3 : M * (η * (C * (2 + τa) + B)) = (M * η) * (C * (2 + τa) + B) := by ring
    nlinarith

end RH.Thesis.SonnetGrind
