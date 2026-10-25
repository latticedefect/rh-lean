import ClassicalRH.Confluence.StabilityTheorem

/-!
# `ExplicitFormulaWindows` — the W2 program's provable layer

The zero-side transform of the window Weil form: `zeroTransform g ρ`, the Laplace-type
integral of the autocorrelation `autocorr g` against `e^{(ρ−½)w}`. Reflection symmetry
(`zeroTransform_reflect`), the pole match at `ρ = 0, 1` (`zeroTransform_pole`), and the
archimedean match on the critical line (`zeroTransform_archimedean`) are the provable
layer of the W2 split (`proof.md`).
-/

namespace ClassicalRH.Confluence.ExplicitFormulaWindows

open StabilityTheorem MeasureTheory

noncomputable section

/-- The window's analytic transform at a point ρ: the Laplace-type integral of its
autocorrelation against e^{(ρ−½)w}. The zero-side carrier of the W2 split. -/
def zeroTransform (g : ℝ → ℝ) (ρ : ℂ) : ℂ :=
  ∫ w : ℝ, (autocorr g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))

/-- Reflection: ρ ↔ 1 − ρ invariance, from autocorr_neg alone (w ↦ −w substitution). -/
theorem zeroTransform_reflect (g : ℝ → ℝ) (ρ : ℂ) :
    zeroTransform g (1 - ρ) = zeroTransform g ρ := by
  unfold zeroTransform
  have hpt : ∀ w : ℝ, (autocorr g w : ℂ) * Complex.exp (((1 : ℂ) - ρ - 1 / 2) * (w : ℂ)) =
      (autocorr g (-w) : ℂ) * Complex.exp ((ρ - 1 / 2) * ((-w : ℝ) : ℂ)) := by
    intro w
    rw [autocorr_neg g w,
      show ((1 : ℂ) - ρ - 1 / 2) * (w : ℂ) = (ρ - 1 / 2) * ((-w : ℝ) : ℂ) from by
        push_cast; ring]
  simp_rw [hpt]
  exact MeasureTheory.integral_neg_eq_self
    (fun w : ℝ => (autocorr g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) MeasureTheory.volume

/-- Pole match: at ρ = 0 and ρ = 1 the transform is the pole moment squared
(Fubini + substitution u = t + w; evenness of the window). -/
theorem zeroTransform_pole (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) :
    zeroTransform g 0 = (poleMoment g : ℂ) ^ 2 ∧
    zeroTransform g 1 = (poleMoment g : ℂ) ^ 2 := by
  have hcont : Continuous g := hg.smooth.continuous
  have hbound : ∀ w, g w ≠ 0 → |w| ≤ Real.log x / 2 :=
    fun w hw => not_lt.mp (fun h => hw (hg.support w h))
  -- The Fubini + translation core: `∫ w, autocorr g w * exp(a w) = J(a) * J(-a)`,
  -- with `J(b) := ∫ w, g w * exp(b w)`.
  have hI : ∀ a : ℝ, (∫ w : ℝ, autocorr g w * Real.exp (a * w)) =
      (∫ w : ℝ, g w * Real.exp (a * w)) * (∫ w : ℝ, g w * Real.exp ((-a) * w)) := by
    intro a
    have hswap : (∫ w : ℝ, ∫ t : ℝ, g t * g (t + w) * Real.exp (a * w)) =
        ∫ t : ℝ, ∫ w : ℝ, g t * g (t + w) * Real.exp (a * w) := by
      have hcs : Continuous (Function.uncurry (fun t w : ℝ => g t * g (t + w) * Real.exp (a * w))) ∧
          HasCompactSupport
            (Function.uncurry (fun t w : ℝ => g t * g (t + w) * Real.exp (a * w))) := by
        constructor
        · apply Continuous.mul
          apply Continuous.mul
          · exact hcont.comp continuous_fst
          · exact hcont.comp (continuous_fst.add continuous_snd)
          · exact Real.continuous_exp.comp (continuous_const.mul continuous_snd)
        · apply HasCompactSupport.of_support_subset_isCompact
            (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)
              ×ˢ Set.Icc (-(Real.log x)) (Real.log x))
          · exact isCompact_Icc.prod isCompact_Icc
          · rintro ⟨t, w⟩ hmem
            simp only [Function.uncurry, Function.mem_support] at hmem
            have h1 : g t ≠ 0 := by intro h; apply hmem; rw [h]; ring
            have h2 : g (t + w) ≠ 0 := by intro h; apply hmem; rw [h]; ring
            have hb1 : |t| ≤ Real.log x / 2 := hbound t h1
            have hb2 : |t + w| ≤ Real.log x / 2 := hbound (t + w) h2
            rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
            rw [abs_le] at hb1 hb2
            exact ⟨hb1, by constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]⟩
      exact integral_integral_swap_of_hasCompactSupport hcs.1 hcs.2 |>.symm
    calc (∫ w : ℝ, autocorr g w * Real.exp (a * w))
        = ∫ w : ℝ, (∫ t, g t * g (t + w)) * Real.exp (a * w) := by unfold autocorr; rfl
      _ = ∫ w : ℝ, ∫ t, g t * g (t + w) * Real.exp (a * w) := by
            congr 1; funext w; rw [MeasureTheory.integral_mul_const]
      _ = ∫ t : ℝ, ∫ w : ℝ, g t * g (t + w) * Real.exp (a * w) := hswap
      _ = ∫ t : ℝ, g t * (Real.exp (-(a * t)) * ∫ w : ℝ, g w * Real.exp (a * w)) := by
            congr 1; funext t
            rw [show (∫ w : ℝ, g t * g (t + w) * Real.exp (a * w)) =
                g t * ∫ w : ℝ, g (t + w) * Real.exp (a * w) from by
              rw [← MeasureTheory.integral_const_mul]
              congr 1; funext w; ring]
            congr 1
            have key := MeasureTheory.integral_add_right_eq_self
              (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
              (fun w : ℝ => g w * Real.exp (a * (w - t))) t
            simp only [add_sub_cancel_right] at key
            have keyed : (∫ w : ℝ, g (t + w) * Real.exp (a * w)) =
                ∫ y : ℝ, g y * Real.exp (a * (y - t)) := by
              rw [← key]; congr 1; funext w; rw [add_comm t w]
            rw [keyed]
            rw [show (∫ w : ℝ, g w * Real.exp (a * (w - t))) =
                ∫ w : ℝ, g w * Real.exp (a * w) * Real.exp (-(a * t)) from by
              congr 1; funext w
              rw [show a * (w - t) = a * w + (-(a * t)) by ring, Real.exp_add]; ring]
            rw [MeasureTheory.integral_mul_const]; ring
      _ = (∫ w : ℝ, g w * Real.exp (a * w)) * (∫ w : ℝ, g w * Real.exp ((-a) * w)) := by
            have e1 : (∫ t : ℝ, g t * (Real.exp (-(a * t)) * ∫ w : ℝ, g w * Real.exp (a * w))) =
                (∫ w : ℝ, g w * Real.exp (a * w)) * (∫ t : ℝ, g t * Real.exp (-(a * t))) := by
              rw [mul_comm (∫ w : ℝ, g w * Real.exp (a * w)) _, ← MeasureTheory.integral_mul_const]
              congr 1; funext t; ring
            rw [e1]
            congr 1
            congr 1
            funext t
            rw [neg_mul]
  -- Evenness: `J(b) = J(-b)`.
  have hJsym : ∀ b : ℝ, (∫ w : ℝ, g w * Real.exp (b * w)) = ∫ w : ℝ, g w * Real.exp (-(b * w)) := by
    intro b
    have h := MeasureTheory.integral_neg_eq_self
      (fun w : ℝ => g w * Real.exp (b * w)) MeasureTheory.volume
    simp only at h
    rw [← h]
    congr 1
    funext w
    rw [hg.even w, mul_neg]
  -- Cast bridge: the real integral, cast to ℂ, is `zeroTransform` at `ρ = a + 1/2`.
  have hcast : ∀ a : ℝ, zeroTransform g ((a : ℂ) + 1 / 2) =
      ((∫ w : ℝ, autocorr g w * Real.exp (a * w) : ℝ) : ℂ) := by
    intro a
    unfold zeroTransform
    rw [← integral_complex_ofReal]
    congr 1
    funext w
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast
    ring_nf
  have hJ_neghalf : (∫ w : ℝ, g w * Real.exp ((-(1 / 2) : ℝ) * w)) = poleMoment g := by
    unfold poleMoment
    congr 1
    funext w
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · have h0 : (0 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) + 1 / 2 := by push_cast; ring
    rw [h0, hcast, hI (-(1 / 2))]
    have hJhalf : (∫ w : ℝ, g w * Real.exp ((-(-(1 / 2) : ℝ)) * w)) = poleMoment g := by
      rw [show (∫ w : ℝ, g w * Real.exp ((-(-(1 / 2) : ℝ)) * w)) =
          ∫ w : ℝ, g w * Real.exp (-((-(1 / 2) : ℝ) * w)) from by
        congr 1; funext w; congr 1; ring]
      rw [← hJsym (-(1 / 2) : ℝ)]
      exact hJ_neghalf
    rw [hJ_neghalf, hJhalf]
    push_cast
    ring
  · have h1 : (1 : ℂ) = ((1 / 2 : ℝ) : ℂ) + 1 / 2 := by push_cast; ring
    rw [h1, hcast, hI (1 / 2 : ℝ)]
    have hJhalf : (∫ w : ℝ, g w * Real.exp ((1 / 2 : ℝ) * w)) = poleMoment g := by
      rw [hJsym (1 / 2 : ℝ)]
      rw [show (∫ w : ℝ, g w * Real.exp (-((1 / 2 : ℝ) * w))) =
          ∫ w : ℝ, g w * Real.exp ((-(1 / 2) : ℝ) * w) from by
        congr 1; funext w; congr 1; ring]
      exact hJ_neghalf
    rw [hJhalf, hJ_neghalf]
    push_cast
    ring

/-- Archimedean match: on the critical line the transform is the cosine transform
squared (convolution theorem; autocorr_neg kills the sine part). -/
theorem zeroTransform_archimedean (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) (τ : ℝ) :
    zeroTransform g (1 / 2 + (τ : ℂ) * Complex.I) = (cosTransform g τ : ℂ) ^ 2 := by
  have hcont : Continuous g := hg.smooth.continuous
  have hbound : ∀ w, g w ≠ 0 → |w| ≤ Real.log x / 2 :=
    fun w hw => not_lt.mp (fun h => hw (hg.support w h))
  -- The complex Fubini + translation core, exactly mirroring `hI` of `zeroTransform_pole`
  -- but with `Complex.exp` and a complex multiplier `c` in place of `Real.exp` and `a : ℝ`.
  have hIc : ∀ c : ℂ, (∫ w : ℝ, (autocorr g w : ℂ) * Complex.exp (c * w)) =
      (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) * (∫ w : ℝ, (g w : ℂ) * Complex.exp ((-c) * w)) := by
    intro c
    have hswap : (∫ w : ℝ, ∫ t : ℝ, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w)) =
        ∫ t : ℝ, ∫ w : ℝ, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w) := by
      have hcs : Continuous (Function.uncurry
          (fun t w : ℝ => (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w))) ∧
          HasCompactSupport (Function.uncurry
            (fun t w : ℝ => (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w))) := by
        constructor
        · apply Continuous.mul
          apply Continuous.mul
          · exact Complex.continuous_ofReal.comp (hcont.comp continuous_fst)
          · exact Complex.continuous_ofReal.comp (hcont.comp (continuous_fst.add continuous_snd))
          · exact Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
        · apply HasCompactSupport.of_support_subset_isCompact
            (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)
              ×ˢ Set.Icc (-(Real.log x)) (Real.log x))
          · exact isCompact_Icc.prod isCompact_Icc
          · rintro ⟨t, w⟩ hmem
            simp only [Function.uncurry, Function.mem_support] at hmem
            have h1 : g t ≠ 0 := by intro h; apply hmem; rw [h]; simp
            have h2 : g (t + w) ≠ 0 := by intro h; apply hmem; rw [h]; simp
            have hb1 : |t| ≤ Real.log x / 2 := hbound t h1
            have hb2 : |t + w| ≤ Real.log x / 2 := hbound (t + w) h2
            rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
            rw [abs_le] at hb1 hb2
            exact ⟨hb1, by constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]⟩
      exact integral_integral_swap_of_hasCompactSupport hcs.1 hcs.2 |>.symm
    calc (∫ w : ℝ, (autocorr g w : ℂ) * Complex.exp (c * w))
        = ∫ w : ℝ, (∫ t, (g t : ℂ) * (g (t + w) : ℂ)) * Complex.exp (c * w) := by
            congr 1; funext w
            congr 1
            rw [autocorr, ← integral_complex_ofReal]
            congr 1; funext t; push_cast; ring
      _ = ∫ w : ℝ, ∫ t, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w) := by
            congr 1; funext w; rw [MeasureTheory.integral_mul_const]
      _ = ∫ t : ℝ, ∫ w : ℝ, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w) := hswap
      _ = ∫ t : ℝ, (g t : ℂ) *
            (Complex.exp (-(c * t)) * ∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) := by
            congr 1; funext t
            rw [show (∫ w : ℝ, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w)) =
                (g t : ℂ) * ∫ w : ℝ, (g (t + w) : ℂ) * Complex.exp (c * w) from by
              rw [← MeasureTheory.integral_const_mul]
              congr 1; funext w; ring]
            congr 1
            have key := MeasureTheory.integral_add_right_eq_self
              (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
              (fun w : ℝ => (g w : ℂ) * Complex.exp (c * ((w : ℂ) - (t : ℂ)))) t
            simp only at key
            have keyed : (∫ w : ℝ, (g (t + w) : ℂ) * Complex.exp (c * w)) =
                ∫ y : ℝ, (g y : ℂ) * Complex.exp (c * ((y : ℂ) - (t : ℂ))) := by
              rw [← key]
              congr 1; funext w
              rw [show ((w : ℝ) + t : ℝ) = t + w from by ring, add_comm t w]
              congr 2
              push_cast
              ring
            rw [keyed]
            rw [show (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * ((w : ℂ) - (t : ℂ)))) =
                ∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w) * Complex.exp (-(c * t)) from by
              congr 1; funext w
              rw [show c * ((w : ℂ) - (t : ℂ)) = c * (w : ℂ) + (-(c * (t : ℂ))) by ring,
                Complex.exp_add]
              ring]
            rw [MeasureTheory.integral_mul_const]; ring
      _ = (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) *
            (∫ w : ℝ, (g w : ℂ) * Complex.exp ((-c) * w)) := by
            have e1 : (∫ t : ℝ, (g t : ℂ) *
                  (Complex.exp (-(c * t)) * ∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w))) =
                (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) *
                  (∫ t : ℝ, (g t : ℂ) * Complex.exp (-(c * t))) := by
              rw [mul_comm (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) _,
                ← MeasureTheory.integral_mul_const]
              congr 1; funext t; ring
            rw [e1]
            congr 1
            congr 1
            funext t
            rw [neg_mul]
  -- Reflection: `Jc(c) = Jc(-c)`, from `hg.even` alone.
  have hJcsym : ∀ c : ℂ, (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) =
      ∫ w : ℝ, (g w : ℂ) * Complex.exp (-(c * w)) := by
    intro c
    have h := MeasureTheory.integral_neg_eq_self
      (fun w : ℝ => (g w : ℂ) * Complex.exp (c * w)) MeasureTheory.volume
    simp only at h
    rw [← h]
    congr 1
    funext w
    rw [hg.even w]
    congr 2
    push_cast
    ring
  -- Archimedean value: `Jc(τI) = cosTransform g τ` — the sine part vanishes (`hg.even`),
  -- the cosine part is exactly `cosTransform` (Fubini split needs compact-support
  -- integrability, established from `hbound`).
  have hJcval : (∫ w : ℝ, (g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * w)) =
      (cosTransform g τ : ℂ) := by
    have hsin0 : (∫ w : ℝ, g w * Real.sin (τ * w)) = 0 := by
      have h := MeasureTheory.integral_neg_eq_self
        (fun w : ℝ => g w * Real.sin (τ * w)) MeasureTheory.volume
      simp only at h
      have heq : (fun w : ℝ => g (-w) * Real.sin (τ * (-w))) =
          fun w => -(g w * Real.sin (τ * w)) := by
        funext w
        rw [hg.even w, show τ * (-w) = -(τ * w) by ring, Real.sin_neg]
        ring
      rw [heq] at h
      rw [MeasureTheory.integral_neg] at h
      linarith
    have hgsupp : Function.support g ⊆ Set.Icc (-(Real.log x / 2)) (Real.log x / 2) :=
      fun w hw => Set.mem_Icc.mpr (abs_le.mp (hbound w hw))
    have hIntCos : Integrable (fun w : ℝ => g w * Real.cos (τ * w)) := by
      apply Continuous.integrable_of_hasCompactSupport (f := fun w : ℝ => g w * Real.cos (τ * w))
        (by fun_prop)
      apply HasCompactSupport.of_support_subset_isCompact
        (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
      intro w hw
      apply hgsupp
      simp only [Function.mem_support] at hw ⊢
      intro h; apply hw; rw [h]; ring
    have hIntSin : Integrable (fun w : ℝ => g w * Real.sin (τ * w)) := by
      apply Continuous.integrable_of_hasCompactSupport (f := fun w : ℝ => g w * Real.sin (τ * w))
        (by fun_prop)
      apply HasCompactSupport.of_support_subset_isCompact
        (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
      intro w hw
      apply hgsupp
      simp only [Function.mem_support] at hw ⊢
      intro h; apply hw; rw [h]; ring
    have hpt : ∀ w : ℝ, (g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * w) =
        ((g w * Real.cos (τ * w) : ℝ) : ℂ) + Complex.I * ((g w * Real.sin (τ * w) : ℝ) : ℂ) := by
      intro w
      rw [show ((τ : ℂ) * Complex.I) * (w : ℂ) = ((τ : ℂ) * (w : ℂ)) * Complex.I from by ring,
        show (τ : ℂ) * (w : ℂ) = ((τ * w : ℝ) : ℂ) from by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast
      ring
    calc (∫ w : ℝ, (g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * w))
        = ∫ w : ℝ,
            ((g w * Real.cos (τ * w) : ℝ) : ℂ) + Complex.I * ((g w * Real.sin (τ * w) : ℝ) : ℂ) := by
          simp_rw [hpt]
      _ = (∫ w : ℝ, ((g w * Real.cos (τ * w) : ℝ) : ℂ)) +
          ∫ w : ℝ, Complex.I * ((g w * Real.sin (τ * w) : ℝ) : ℂ) :=
          integral_add (hIntCos.ofReal) (hIntSin.ofReal.const_mul Complex.I)
      _ = ((∫ w : ℝ, g w * Real.cos (τ * w) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by
          rw [integral_complex_ofReal, MeasureTheory.integral_const_mul, integral_complex_ofReal,
            hsin0]
      _ = (cosTransform g τ : ℂ) := by unfold cosTransform; simp
  have hρ : (1 / 2 + (τ : ℂ) * Complex.I - 1 / 2) = (τ : ℂ) * Complex.I := by ring
  unfold zeroTransform
  rw [hρ, hIc ((τ : ℂ) * Complex.I), hJcval]
  have hJcval' : (∫ w : ℝ, (g w : ℂ) * Complex.exp ((-((τ : ℂ) * Complex.I)) * w)) =
      (cosTransform g τ : ℂ) := by
    rw [show (∫ w : ℝ, (g w : ℂ) * Complex.exp ((-((τ : ℂ) * Complex.I)) * w)) =
        ∫ w : ℝ, (g w : ℂ) * Complex.exp (-(((τ : ℂ) * Complex.I) * w)) from by
      congr 1; funext w; rw [neg_mul]]
    rw [← hJcsym ((τ : ℂ) * Complex.I)]
    exact hJcval
  rw [hJcval']
  ring

/-! ## §2. The all-ρ square — assembly design, layer 1

The Fubini + translation core (`hIc`) and the evenness reflection (`hJcsym`) used above to
settle the archimedean point `ρ = ½ + iτ` never actually depended on that specialization —
`hIc` is proved for an arbitrary complex multiplier `c`, and `hJcsym` for an arbitrary
complex `c` too. Generalized to standalone lemmas, they settle the transform at *every*
`ρ` at once: `zeroTransform g ρ` is the square of the single-window transform `J_c` at
`c = ρ − ½`, which is exactly `mellinWindow g ρ`. `zeroTransform_pole` and
`zeroTransform_archimedean` above are then the `ρ = 0, 1` and critical-line
specializations of this one square. -/

/-- The window's Mellin root: the pole leg `e^{−w/2}` dressed by `e^{ρw}` — the
multiplicative Θ_E8 direction evaluated at ρ. -/
noncomputable def mellinWindow (g : ℝ → ℝ) (ρ : ℂ) : ℂ :=
  ∫ w : ℝ, (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))

/-- Fubini + translation core for the single-window transform `J_c := ∫ g(w) e^{cw} dw`:
the autocorrelation transform splits as `J_c · J_{-c}`, for every complex `c`
(`hIc` of `zeroTransform_archimedean`, generalized to a standalone lemma). -/
private lemma autocorr_ftransform (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) (c : ℂ) :
    (∫ w : ℝ, (autocorr g w : ℂ) * Complex.exp (c * w)) =
      (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) *
        (∫ w : ℝ, (g w : ℂ) * Complex.exp ((-c) * w)) := by
  have hcont : Continuous g := hg.smooth.continuous
  have hbound : ∀ w, g w ≠ 0 → |w| ≤ Real.log x / 2 :=
    fun w hw => not_lt.mp (fun h => hw (hg.support w h))
  have hswap : (∫ w : ℝ, ∫ t : ℝ, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w)) =
      ∫ t : ℝ, ∫ w : ℝ, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w) := by
    have hcs : Continuous (Function.uncurry
        (fun t w : ℝ => (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w))) ∧
        HasCompactSupport (Function.uncurry
          (fun t w : ℝ => (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w))) := by
      constructor
      · apply Continuous.mul
        apply Continuous.mul
        · exact Complex.continuous_ofReal.comp (hcont.comp continuous_fst)
        · exact Complex.continuous_ofReal.comp (hcont.comp (continuous_fst.add continuous_snd))
        · exact Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
      · apply HasCompactSupport.of_support_subset_isCompact
          (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)
            ×ˢ Set.Icc (-(Real.log x)) (Real.log x))
        · exact isCompact_Icc.prod isCompact_Icc
        · rintro ⟨t, w⟩ hmem
          simp only [Function.uncurry, Function.mem_support] at hmem
          have h1 : g t ≠ 0 := by intro h; apply hmem; rw [h]; simp
          have h2 : g (t + w) ≠ 0 := by intro h; apply hmem; rw [h]; simp
          have hb1 : |t| ≤ Real.log x / 2 := hbound t h1
          have hb2 : |t + w| ≤ Real.log x / 2 := hbound (t + w) h2
          rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
          rw [abs_le] at hb1 hb2
          exact ⟨hb1, by constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]⟩
    exact integral_integral_swap_of_hasCompactSupport hcs.1 hcs.2 |>.symm
  calc (∫ w : ℝ, (autocorr g w : ℂ) * Complex.exp (c * w))
      = ∫ w : ℝ, (∫ t, (g t : ℂ) * (g (t + w) : ℂ)) * Complex.exp (c * w) := by
          congr 1; funext w
          congr 1
          rw [autocorr, ← integral_complex_ofReal]
          congr 1; funext t; push_cast; ring
    _ = ∫ w : ℝ, ∫ t, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w) := by
          congr 1; funext w; rw [MeasureTheory.integral_mul_const]
    _ = ∫ t : ℝ, ∫ w : ℝ, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w) := hswap
    _ = ∫ t : ℝ, (g t : ℂ) *
          (Complex.exp (-(c * t)) * ∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) := by
          congr 1; funext t
          rw [show (∫ w : ℝ, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w)) =
              (g t : ℂ) * ∫ w : ℝ, (g (t + w) : ℂ) * Complex.exp (c * w) from by
            rw [← MeasureTheory.integral_const_mul]
            congr 1; funext w; ring]
          congr 1
          have key := MeasureTheory.integral_add_right_eq_self
            (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
            (fun w : ℝ => (g w : ℂ) * Complex.exp (c * ((w : ℂ) - (t : ℂ)))) t
          simp only at key
          have keyed : (∫ w : ℝ, (g (t + w) : ℂ) * Complex.exp (c * w)) =
              ∫ y : ℝ, (g y : ℂ) * Complex.exp (c * ((y : ℂ) - (t : ℂ))) := by
            rw [← key]
            congr 1; funext w
            rw [show ((w : ℝ) + t : ℝ) = t + w from by ring, add_comm t w]
            congr 2
            push_cast
            ring
          rw [keyed]
          rw [show (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * ((w : ℂ) - (t : ℂ)))) =
              ∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w) * Complex.exp (-(c * t)) from by
            congr 1; funext w
            rw [show c * ((w : ℂ) - (t : ℂ)) = c * (w : ℂ) + (-(c * (t : ℂ))) by ring,
              Complex.exp_add]
            ring]
          rw [MeasureTheory.integral_mul_const]; ring
    _ = (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) *
          (∫ w : ℝ, (g w : ℂ) * Complex.exp ((-c) * w)) := by
          have e1 : (∫ t : ℝ, (g t : ℂ) *
                (Complex.exp (-(c * t)) * ∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w))) =
              (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) *
                (∫ t : ℝ, (g t : ℂ) * Complex.exp (-(c * t))) := by
            rw [mul_comm (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) _,
              ← MeasureTheory.integral_mul_const]
            congr 1; funext t; ring
          rw [e1]
          congr 1
          congr 1
          funext t
          rw [neg_mul]

/-- Reflection of the single-window transform: `J_c = J_{-c}` for any complex `c`, from
evenness alone (`hJcsym` of `zeroTransform_archimedean`, generalized to a standalone
lemma). -/
private lemma gTransform_symm (g : ℝ → ℝ) (heven : ∀ w, g (-w) = g w) (c : ℂ) :
    (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) =
      ∫ w : ℝ, (g w : ℂ) * Complex.exp (-(c * w)) := by
  have h := MeasureTheory.integral_neg_eq_self
    (fun w : ℝ => (g w : ℂ) * Complex.exp (c * w)) MeasureTheory.volume
  simp only at h
  rw [← h]
  congr 1
  funext w
  rw [heven w]
  congr 2
  push_cast
  ring

/-- Real evenness of the single-window transform: `∫ g e^{bw} = ∫ g e^{-bw}` for real `b`
(the real-valued companion of `gTransform_symm`, mirroring `hJsym` of `zeroTransform_pole`). -/
private lemma gReal_symm (g : ℝ → ℝ) (heven : ∀ w, g (-w) = g w) (b : ℝ) :
    (∫ w : ℝ, g w * Real.exp (b * w)) = ∫ w : ℝ, g w * Real.exp (-(b * w)) := by
  have h := MeasureTheory.integral_neg_eq_self
    (fun w : ℝ => g w * Real.exp (b * w)) MeasureTheory.volume
  simp only at h
  rw [← h]
  congr 1
  funext w
  rw [heven w, mul_neg]

/-- Real-to-complex bridge: the single-window transform at a real exponent constant equals
the real integral cast to `ℂ` (the pointwise cast step of `hcast` in `zeroTransform_pole`,
generalized to a standalone lemma). -/
private lemma gTransform_ofReal (g : ℝ → ℝ) (a : ℝ) :
    (∫ w : ℝ, (g w : ℂ) * Complex.exp ((a : ℂ) * (w : ℂ))) =
      ((∫ w : ℝ, g w * Real.exp (a * w) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  congr 1
  funext w
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  ring_nf

/-- The single-window transform on the critical line is the cosine transform — the sine
part killed by evenness (`hJcval` of `zeroTransform_archimedean`, generalized to a
standalone lemma). -/
private lemma gTransform_critical (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) (τ : ℝ) :
    (∫ w : ℝ, (g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * w)) =
      (cosTransform g τ : ℂ) := by
  have hcont : Continuous g := hg.smooth.continuous
  have hbound : ∀ w, g w ≠ 0 → |w| ≤ Real.log x / 2 :=
    fun w hw => not_lt.mp (fun h => hw (hg.support w h))
  have hsin0 : (∫ w : ℝ, g w * Real.sin (τ * w)) = 0 := by
    have h := MeasureTheory.integral_neg_eq_self
      (fun w : ℝ => g w * Real.sin (τ * w)) MeasureTheory.volume
    simp only at h
    have heq : (fun w : ℝ => g (-w) * Real.sin (τ * (-w))) =
        fun w => -(g w * Real.sin (τ * w)) := by
      funext w
      rw [hg.even w, show τ * (-w) = -(τ * w) by ring, Real.sin_neg]
      ring
    rw [heq] at h
    rw [MeasureTheory.integral_neg] at h
    linarith
  have hgsupp : Function.support g ⊆ Set.Icc (-(Real.log x / 2)) (Real.log x / 2) :=
    fun w hw => Set.mem_Icc.mpr (abs_le.mp (hbound w hw))
  have hIntCos : Integrable (fun w : ℝ => g w * Real.cos (τ * w)) := by
    apply Continuous.integrable_of_hasCompactSupport (f := fun w : ℝ => g w * Real.cos (τ * w))
      (by fun_prop)
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    apply hgsupp
    simp only [Function.mem_support] at hw ⊢
    intro h; apply hw; rw [h]; ring
  have hIntSin : Integrable (fun w : ℝ => g w * Real.sin (τ * w)) := by
    apply Continuous.integrable_of_hasCompactSupport (f := fun w : ℝ => g w * Real.sin (τ * w))
      (by fun_prop)
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    apply hgsupp
    simp only [Function.mem_support] at hw ⊢
    intro h; apply hw; rw [h]; ring
  have hpt : ∀ w : ℝ, (g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * w) =
      ((g w * Real.cos (τ * w) : ℝ) : ℂ) + Complex.I * ((g w * Real.sin (τ * w) : ℝ) : ℂ) := by
    intro w
    rw [show ((τ : ℂ) * Complex.I) * (w : ℂ) = ((τ : ℂ) * (w : ℂ)) * Complex.I from by ring,
      show (τ : ℂ) * (w : ℂ) = ((τ * w : ℝ) : ℂ) from by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  calc (∫ w : ℝ, (g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * w))
      = ∫ w : ℝ,
          ((g w * Real.cos (τ * w) : ℝ) : ℂ) + Complex.I * ((g w * Real.sin (τ * w) : ℝ) : ℂ) := by
        simp_rw [hpt]
    _ = (∫ w : ℝ, ((g w * Real.cos (τ * w) : ℝ) : ℂ)) +
        ∫ w : ℝ, Complex.I * ((g w * Real.sin (τ * w) : ℝ) : ℂ) :=
        integral_add (hIntCos.ofReal) (hIntSin.ofReal.const_mul Complex.I)
    _ = ((∫ w : ℝ, g w * Real.cos (τ * w) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by
        rw [integral_complex_ofReal, MeasureTheory.integral_const_mul, integral_complex_ofReal,
          hsin0]
    _ = (cosTransform g τ : ℂ) := by unfold cosTransform; simp

/-- **The square**: the transform of every window is a perfect square at EVERY ρ —
the multiplicative root-shifting square (assembly design, layer 1). The two previously
proved identities (`zeroTransform_pole`, `zeroTransform_archimedean`) are its ρ = 0, 1
and critical-line specializations. -/
theorem zeroTransform_sq (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) (ρ : ℂ) :
    zeroTransform g ρ = (mellinWindow g ρ) ^ 2 := by
  unfold zeroTransform mellinWindow
  rw [autocorr_ftransform x g hg (ρ - 1 / 2)]
  have hsym := gTransform_symm g hg.even (ρ - 1 / 2)
  have hrw : (∫ w : ℝ, (g w : ℂ) * Complex.exp ((-(ρ - 1 / 2)) * w)) =
      ∫ w : ℝ, (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * w) := by
    rw [show (∫ w : ℝ, (g w : ℂ) * Complex.exp ((-(ρ - 1 / 2)) * w)) =
        ∫ w : ℝ, (g w : ℂ) * Complex.exp (-((ρ - 1 / 2) * w)) from by
      congr 1; funext w; rw [neg_mul]]
    exact hsym.symm
  rw [hrw]
  ring

/-- The root at the pole points is the pole moment. -/
theorem mellinWindow_pole (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) :
    mellinWindow g 0 = (poleMoment g : ℂ) ∧ mellinWindow g 1 = (poleMoment g : ℂ) := by
  have hnegHalf : (∫ w : ℝ, g w * Real.exp ((-(1 / 2) : ℝ) * w)) = poleMoment g := by
    unfold poleMoment
    congr 1
    funext w
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · unfold mellinWindow
    rw [show ((0 : ℂ) - 1 / 2) = (((-(1 / 2) : ℝ)) : ℂ) from by push_cast; ring]
    rw [gTransform_ofReal g (-(1 / 2))]
    rw [hnegHalf]
  · unfold mellinWindow
    rw [show ((1 : ℂ) - 1 / 2) = ((1 / 2 : ℝ) : ℂ) from by push_cast; ring]
    rw [gTransform_ofReal g (1 / 2)]
    rw [gReal_symm g hg.even (1 / 2)]
    rw [show (∫ w : ℝ, g w * Real.exp (-((1 / 2 : ℝ) * w))) =
        ∫ w : ℝ, g w * Real.exp ((-(1 / 2) : ℝ) * w) from by
      congr 1; funext w; congr 1; ring]
    rw [hnegHalf]

/-- The root on the critical line is the cosine transform. -/
theorem mellinWindow_critical (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) (τ : ℝ) :
    mellinWindow g (1 / 2 + (τ : ℂ) * Complex.I) = (cosTransform g τ : ℂ) := by
  unfold mellinWindow
  rw [show (1 / 2 + (τ : ℂ) * Complex.I - 1 / 2) = (τ : ℂ) * Complex.I from by ring]
  exact gTransform_critical x g hg τ

/-! ## §3. The archimedean endpoint — the removable u = 0 singularity (M3/M4a)

The u-form archimedean integrand `(e^{−2u}A(0) − K_σ(u)A(u)) / (1 − e^{−2u})` is a 0/0
indeterminate form at `u = 0`: numerator and denominator both vanish there. The reflection
kernel `K_σ(u) = (e^{−σu} + e^{−(1−σ)u})/2` has `K_σ(0) = 1` and `K_σ′(0) = −1/2`
independent of `σ` — the σ-dependence cancels in the limit, leaving a single σ-free value.
Rather than invoking Mathlib's neighborhood-based L'Hôpital machinery (which needs
differentiability on a punctured neighborhood of `0`, more than the pointwise
`DifferentiableAt` the endpoint case provides), the limit is built directly from the
derivative-as-slope-limit characterization `HasDerivAt.tendsto_slope_zero_right`, applied to
the numerator and denominator individually at the single point `u = 0`, then divided
(continuity of division at a nonzero denominator limit) and reduced by the common factor
`u⁻¹`. -/

/-- The u-form archimedean integrand has a REMOVABLE singularity at u = 0: the
reflection-symmetric kernel K_σ(u) = (e^{−σu} + e^{−(1−σ)u})/2 has K_σ(0) = 1 and
K_σ′(0) = −1/2 independent of σ, so the 0/0 resolves to a finite σ-free limit. -/
theorem archIntegrand_tendsto (A : ℝ → ℝ) (A0 : ℝ) (hA : A 0 = A0)
    (hA' : DifferentiableAt ℝ A 0) (σ : ℝ) :
    Filter.Tendsto
      (fun u : ℝ =>
        (Real.exp (-2 * u) * A0
          - ((Real.exp (-σ * u) + Real.exp (-(1 - σ) * u)) / 2) * A u)
        / (1 - Real.exp (-2 * u)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(3 * A0 + 2 * deriv A 0) / 4)) := by
  set N : ℝ → ℝ := fun u =>
      Real.exp (-2 * u) * A0
        - ((Real.exp (-σ * u) + Real.exp (-(1 - σ) * u)) / 2) * A u with hNdef
  set D : ℝ → ℝ := fun u => 1 - Real.exp (-2 * u) with hDdef
  have hN0 : N 0 = 0 := by simp [hNdef, hA]
  have hD0 : D 0 = 0 := by simp [hDdef]
  -- The pole-leg derivative: `d/du[e^{−2u}A0]` at `u = 0`.
  have h1 : HasDerivAt (fun u : ℝ => Real.exp (-2 * u) * A0) (-2 * Real.exp (-2 * 0) * A0) 0 := by
    have he : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (Real.exp (-2 * 0) * (-2)) 0 :=
      (hasDerivAt_const_mul (-2 : ℝ) (x := (0 : ℝ))).exp
    have := he.mul_const A0
    convert this using 1
    ring
  -- The reflection kernel `K_σ(u) = (e^{−σu} + e^{−(1−σ)u})/2` and its derivative at 0.
  have hK1 : HasDerivAt (fun u : ℝ => Real.exp (-σ * u)) (Real.exp (-σ * 0) * (-σ)) 0 :=
    (hasDerivAt_const_mul (-σ : ℝ) (x := (0 : ℝ))).exp
  have hK2 : HasDerivAt (fun u : ℝ => Real.exp (-(1 - σ) * u))
      (Real.exp (-(1 - σ) * 0) * (-(1 - σ))) 0 :=
    (hasDerivAt_const_mul (-(1 - σ) : ℝ) (x := (0 : ℝ))).exp
  have hK : HasDerivAt (fun u : ℝ => (Real.exp (-σ * u) + Real.exp (-(1 - σ) * u)) / 2)
      ((Real.exp (-σ * 0) * (-σ) + Real.exp (-(1 - σ) * 0) * (-(1 - σ))) / 2) 0 :=
    (hK1.add hK2).div_const 2
  have hAderiv : HasDerivAt A (deriv A 0) 0 := hA'.hasDerivAt
  have hKA : HasDerivAt (fun u : ℝ => ((Real.exp (-σ * u) + Real.exp (-(1 - σ) * u)) / 2) * A u)
      (((Real.exp (-σ * 0) * (-σ) + Real.exp (-(1 - σ) * 0) * (-(1 - σ))) / 2) * A 0
        + ((Real.exp (-σ * 0) + Real.exp (-(1 - σ) * 0)) / 2) * deriv A 0) 0 :=
    hK.mul hAderiv
  -- The numerator's derivative at 0, the difference of the two pieces above.
  have hN : HasDerivAt N
      ((-2 * Real.exp (-2 * 0) * A0)
        - (((Real.exp (-σ * 0) * (-σ) + Real.exp (-(1 - σ) * 0) * (-(1 - σ))) / 2) * A 0
            + ((Real.exp (-σ * 0) + Real.exp (-(1 - σ) * 0)) / 2) * deriv A 0)) 0 :=
    h1.sub hKA
  -- Evaluated: the σ-dependence cancels, leaving the σ-free numerator derivative.
  have hNval : HasDerivAt N (-(3 * A0 + 2 * deriv A 0) / 2) 0 := by
    have hval : (-2 * Real.exp (-2 * 0) * A0)
        - (((Real.exp (-σ * 0) * (-σ) + Real.exp (-(1 - σ) * 0) * (-(1 - σ))) / 2) * A 0
            + ((Real.exp (-σ * 0) + Real.exp (-(1 - σ) * 0)) / 2) * deriv A 0)
        = -(3 * A0 + 2 * deriv A 0) / 2 := by
      rw [hA]; norm_num; ring
    rwa [hval] at hN
  -- The denominator's derivative at 0.
  have hDval : HasDerivAt D 2 0 := by
    have he : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (Real.exp (-2 * 0) * (-2)) 0 :=
      (hasDerivAt_const_mul (-2 : ℝ) (x := (0 : ℝ))).exp
    have hd : HasDerivAt D (0 - Real.exp (-2 * 0) * (-2)) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub he
    convert hd using 1
    norm_num
  -- Slope-limit characterization at the point, applied to N and D individually.
  have hNslope := hNval.tendsto_slope_zero_right
  have hDslope := hDval.tendsto_slope_zero_right
  simp only [zero_add, hN0, sub_zero, smul_eq_mul] at hNslope
  simp only [zero_add, hD0, sub_zero, smul_eq_mul] at hDslope
  have hdiv := hNslope.div hDslope (two_ne_zero)
  have heq : (fun t : ℝ => t⁻¹ * N t / (t⁻¹ * D t)) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      (fun t => N t / D t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    rw [mul_div_mul_left _ _ (inv_ne_zero ht0)]
  have := hdiv.congr' heq
  convert this using 2
  ring

end
end ClassicalRH.Confluence.ExplicitFormulaWindows
