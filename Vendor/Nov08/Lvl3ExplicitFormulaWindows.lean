-- VENDORED from intake/raw/plans_2026-11-08/level_three/band_port/RiemannHypothesis/ExplicitFormulaWindows.lean@6bca1bb1 (whole file; commit 6bca1bb1, the thesis band reduction (sliced port), module ExplicitFormulaWindows): the module laid out at Gate A as Plans.Nov08.Lvl3ExplicitFormulaWindows, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Vendor.Nov08.Lvl3Collapse
import Vendor.Nov08.Lvl3WeilForm

-- PORT (2026-11-08): the declarations of RiemannHypothesis.ExplicitFormulaWindows that the band theorems use (closure/band_closure.txt),
-- sliced from intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/ExplicitFormulaWindows.lean by band_port/slice.py.
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace RiemannHypothesis.ExplicitFormulaWindows
open RiemannHypothesis MeasureTheory
noncomputable section
/-- The window's analytic transform at a point ρ: the Laplace-type integral of its
autocorrelation against e^{(ρ−½)w}. The zero-side carrier of the W2 split. -/
def zeroTransform (g : ℝ → ℝ) (ρ : ℂ) : ℂ :=
  ∫ w : ℝ, (autocorr g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))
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
          -- PORT: `simp only at key` dropped, the lemma is beta-reduced at the pin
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
  -- PORT: `simp only at h` dropped (beta-reduced at the pin)
  rw [← h]
  congr 1
  funext w
  rw [heven w]
  congr 2
  push_cast
  ring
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
    -- PORT: `simp only at h` dropped (beta-reduced at the pin)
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
/-- The root on the critical line is the cosine transform. -/
theorem mellinWindow_critical (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) (τ : ℝ) :
    mellinWindow g (1 / 2 + (τ : ℂ) * Complex.I) = (cosTransform g τ : ℂ) := by
  unfold mellinWindow
  rw [show (1 / 2 + (τ : ℂ) * Complex.I - 1 / 2) = (τ : ℂ) * Complex.I from by ring]
  exact gTransform_critical x g hg τ
end
end RiemannHypothesis.ExplicitFormulaWindows
