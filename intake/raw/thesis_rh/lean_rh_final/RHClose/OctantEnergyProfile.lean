import RHClose.OctantVarianceProfile
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# OctantEnergyProfile -- the analytic half of `EnergyPackingApprox`

`OctantPolyaLimits.EnergyPackingApprox` asks, for each ε, for a one-sided compact
taper `chi` whose tapered archimedean integral is ε-close to the Lévy energy,
together with eventual ε-agreement of the orientation energy with the finite
golden packing energy.  The taper is canonical:

`levyTaper δ R u = smoothTransition ((u - δ)/δ) * taper (2R) u`,

zero for `u ≤ δ`, one on `[2δ, R - taperδ]`, zero beyond `R`.  Its profile
conditions (using that `weightedJump Φ f` is `C¹` for a window `f`) and the
limit of its archimedean integral along `δ = 1/R` are proved here, so the
energy input of the octant close becomes the single arithmetic match
`CanonicalPackingMatch` against this fixed taper.
-/

namespace RHClose.OctantEnergyProfile

open Filter ProbabilityTheory MeasureTheory
open scoped Topology BigOperators
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP
open RHClose.GoldenHorizonTraceClose
open RHClose.GoldenHorizonRelativeKernel
open RHClose.PolyaKernelComparisonObstruction
open RHClose.WeightedJumpIdentity
open RHClose.WeightedWeilIdentity
open RHClose.PolyaLevyEnergyLimit
open RHClose.OctantPolyaLimits
open RHClose.OctantVarianceProfile

noncomputable section

/-- The canonical one-sided compact taper for the archimedean energy. -/
def levyTaper (δ R : ℝ) (u : ℝ) : ℝ :=
  Real.smoothTransition ((u - δ) / δ) * taper (2 * R) u

/-- `levyTaper δ R` is smooth (`C^∞`), for every `δ`, `R`. -/
private theorem levyTaper_contDiff (δ R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (levyTaper δ R) := by
  unfold levyTaper
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (taper_contDiff (2 * R))

/-- `candidateKernel` is measurable (a quotient of continuous functions, junk-valued but
globally measurable at the single point `0`). -/
private theorem candidateKernel_measurable : Measurable candidateKernel := by
  unfold candidateKernel
  exact Measurable.div (by fun_prop) (by fun_prop)

/-- `levyTaper` is nonnegative, unconditionally: both factors are. -/
private theorem levyTaper_nonneg (δ R u : ℝ) : 0 ≤ levyTaper δ R u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (taper_nonneg _ _)

/-- `levyTaper` is at most `1`, unconditionally: both factors are. -/
private theorem levyTaper_le_one (δ R u : ℝ) : levyTaper δ R u ≤ 1 := by
  have h1 := Real.smoothTransition.le_one ((u - δ) / δ)
  have h2 := taper_le_one (2 * R) u
  have h1' := Real.smoothTransition.nonneg ((u - δ) / δ)
  calc levyTaper δ R u = Real.smoothTransition ((u - δ) / δ) * taper (2 * R) u := rfl
    _ ≤ 1 * 1 := mul_le_mul h1 h2 (taper_nonneg _ _) zero_le_one
    _ = 1 := by ring

/-- The quadratic archimedean cross term at one placement: `f`'s square, unshifted. -/
private noncomputable def archTermA (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ w, Phi w * Phi (w + u) * f w ^ 2

/-- The bilinear archimedean cross term at one placement. -/
private noncomputable def archTermC (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ w, Phi w * Phi (w + u) * (f w * f (w + u))

/-- `f`'s square is compactly supported for a window. -/
private theorem window_sq_hasCompactSupport {x : ℝ} {f : ℝ → ℝ} (hf : IsWindow x f) :
    HasCompactSupport (fun w => f w ^ 2) := by
  have hfcomp : HasCompactSupport f := RiemannHypothesis.WindowL2.window_hasCompactSupport hf
  simpa [pow_two] using hfcomp.mul_right (f' := f)

/-- **`archTermA` is symmetric under `w ↦ -w-u`**: its unshifted `f`-square placement equals
the shifted one.  The reflection composes `integral_neg_eq_self` (evenness of `Phi`, `f`) with
`integral_add_right_eq_self` (the translation by `u`). -/
private theorem archTermA_eq_shift {x : ℝ} {f : ℝ → ℝ} (hf : IsWindow x f) (u : ℝ) :
    archTermA f u = ∫ w, Phi w * Phi (w + u) * f (w + u) ^ 2 := by
  set H : ℝ → ℝ := fun w => Phi w * Phi (w + u) * f w ^ 2 with hHdef
  set K : ℝ → ℝ := fun w => H (-w) with hKdef
  have hpt : ∀ w, H (-w - u) = Phi w * Phi (w + u) * f (w + u) ^ 2 := by
    intro w
    have e1 : Phi (-w - u) = Phi (w + u) := by
      rw [show -w - u = -(w + u) by ring]; exact polya_even (w + u)
    have e2 : Phi (-w - u + u) = Phi w := by
      rw [show -w - u + u = -w by ring]; exact polya_even w
    have e3 : f (-w - u) = f (w + u) := by
      rw [show -w - u = -(w + u) by ring]; exact hf.even (w + u)
    simp only [hHdef, e1, e2, e3]
    ring
  have hK1 : (fun w => H (-w - u)) = fun w => K (w + u) := by
    funext w
    simp only [hKdef]
    congr 1
    ring
  have hstep : (∫ w, H (-w - u)) = ∫ w, H w := by
    rw [show (∫ w, H (-w - u)) = ∫ w, K (w + u) by rw [hK1]]
    rw [MeasureTheory.integral_add_right_eq_self K u]
    exact MeasureTheory.integral_neg_eq_self H MeasureTheory.volume
  calc archTermA f u = ∫ w, H w := rfl
    _ = ∫ w, H (-w - u) := hstep.symm
    _ = ∫ w, Phi w * Phi (w + u) * f (w + u) ^ 2 :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)

/-- **The one-shift weighted-jump decomposition on the arch weight.** Expanding the square
and splitting the (three-piece) integral, using that the unshifted and shifted `f`-square
placements coincide (`archTermA_eq_shift`). -/
private theorem weightedJump_eq_two_mul_sub {x : ℝ} {f : ℝ → ℝ} (hf : IsWindow x f) (u : ℝ) :
    weightedJump Phi f u = 2 * archTermA f u - 2 * archTermC f u := by
  have hf2comp : HasCompactSupport (fun w => f w ^ 2) := window_sq_hasCompactSupport hf
  have hfcomp : HasCompactSupport f := RiemannHypothesis.WindowL2.window_hasCompactSupport hf
  have hshift2comp : HasCompactSupport (fun w => f (w + u) ^ 2) := by
    simpa [Function.comp_def] using hf2comp.comp_homeomorph (Homeomorph.addRight u)
  have hprodcomp : HasCompactSupport (fun w => f w * f (w + u)) := hfcomp.mul_right
  have hPhic : Continuous Phi := polya_smooth.continuous
  have hfc : Continuous f := hf.smooth.continuous
  have hPhishift : Continuous (fun w => Phi (w + u)) :=
    hPhic.comp (continuous_id.add continuous_const)
  have hfshift : Continuous (fun w => f (w + u)) :=
    hfc.comp (continuous_id.add continuous_const)
  have hA_int : Integrable (fun w => Phi w * Phi (w + u) * f w ^ 2) := by
    have hc : Continuous (fun w => Phi w * Phi (w + u) * f w ^ 2) :=
      (hPhic.mul hPhishift).mul (hfc.pow 2)
    exact hc.integrable_of_hasCompactSupport hf2comp.mul_left
  have hB_int : Integrable (fun w => Phi w * Phi (w + u) * f (w + u) ^ 2) := by
    have hc : Continuous (fun w => Phi w * Phi (w + u) * f (w + u) ^ 2) :=
      (hPhic.mul hPhishift).mul (hfshift.pow 2)
    exact hc.integrable_of_hasCompactSupport hshift2comp.mul_left
  have hC_int : Integrable (fun w => Phi w * Phi (w + u) * (f w * f (w + u))) := by
    have hc : Continuous (fun w => Phi w * Phi (w + u) * (f w * f (w + u))) :=
      (hPhic.mul hPhishift).mul (hfc.mul hfshift)
    exact hc.integrable_of_hasCompactSupport hprodcomp.mul_left
  have hAB := archTermA_eq_shift hf u
  have hstep1 :
      (∫ w, (Phi w * Phi (w + u) * f w ^ 2 - 2 * (Phi w * Phi (w + u) * (f w * f (w + u))))
          + Phi w * Phi (w + u) * f (w + u) ^ 2) =
      (∫ w, Phi w * Phi (w + u) * f w ^ 2 - 2 * (Phi w * Phi (w + u) * (f w * f (w + u)))) +
        ∫ w, Phi w * Phi (w + u) * f (w + u) ^ 2 :=
    MeasureTheory.integral_add (hA_int.sub (hC_int.const_mul 2)) hB_int
  have hstep2 :
      (∫ w, Phi w * Phi (w + u) * f w ^ 2 - 2 * (Phi w * Phi (w + u) * (f w * f (w + u)))) =
      (∫ w, Phi w * Phi (w + u) * f w ^ 2) -
        ∫ w, 2 * (Phi w * Phi (w + u) * (f w * f (w + u))) :=
    MeasureTheory.integral_sub hA_int (hC_int.const_mul 2)
  have hstep3 :
      (∫ w, 2 * (Phi w * Phi (w + u) * (f w * f (w + u)))) =
        2 * ∫ w, Phi w * Phi (w + u) * (f w * f (w + u)) :=
    MeasureTheory.integral_const_mul 2 _
  have hsplit : weightedJump Phi f u =
      (∫ w, Phi w * Phi (w + u) * f w ^ 2) -
        2 * (∫ w, Phi w * Phi (w + u) * (f w * f (w + u))) +
        (∫ w, Phi w * Phi (w + u) * f (w + u) ^ 2) := by
    unfold weightedJump
    rw [show (fun w => Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2) =
        fun w => Phi w * Phi (w + u) * f w ^ 2 -
          2 * (Phi w * Phi (w + u) * (f w * f (w + u))) +
          Phi w * Phi (w + u) * f (w + u) ^ 2 from funext fun w => by ring]
    rw [hstep1, hstep2, hstep3]
  rw [hsplit, ← hAB]
  unfold archTermA archTermC
  ring

/-- **`archTermA` is `C^∞` in the placement**: it is exactly the convolution `Phi ⋆ (Phi·f²)`,
smooth because the right factor is smooth and compactly supported (`f` is a window). -/
private theorem archTermA_contDiff {x : ℝ} {f : ℝ → ℝ} (hf : IsWindow x f) :
    ContDiff ℝ 1 (archTermA f) := by
  set g1 : ℝ → ℝ := fun w => Phi w * f w ^ 2 with hg1def
  have hg1even : ∀ w, g1 (-w) = g1 w := by
    intro w; simp only [hg1def, polya_even w, hf.even w]
  have hg1smooth : ContDiff ℝ (⊤ : ℕ∞) g1 := polya_smooth.mul (hf.smooth.pow 2)
  have hg1comp : HasCompactSupport g1 := by
    have hf2comp : HasCompactSupport (fun w => f w ^ 2) := window_sq_hasCompactSupport hf
    simpa [hg1def] using hf2comp.mul_left (f := Phi)
  have hPhiLoc : MeasureTheory.LocallyIntegrable Phi := polya_smooth.continuous.locallyIntegrable
  have hAeq : MeasureTheory.convolution Phi g1 (ContinuousLinearMap.mul ℝ ℝ)
      MeasureTheory.volume = archTermA f := by
    funext u
    have step1 : (∫ w : ℝ, Phi w * g1 (u - w)) = ∫ w : ℝ, Phi w * g1 (w - u) := by
      congr 1; funext w
      have hev : g1 (u - w) = g1 (w - u) := by
        rw [show u - w = -(w - u) by ring, hg1even (w - u)]
      rw [hev]
    have step2 : (∫ w : ℝ, Phi w * g1 (w - u)) = ∫ w : ℝ, Phi (w + u) * g1 (w + u - u) :=
      (MeasureTheory.integral_add_right_eq_self (fun w => Phi w * g1 (w - u)) u).symm
    show MeasureTheory.convolution Phi g1 (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume u
        = archTermA f u
    rw [MeasureTheory.convolution_mul, step1, step2]
    simp only [add_sub_cancel_right]
    show (∫ w : ℝ, Phi (w + u) * g1 w) = archTermA f u
    unfold archTermA
    apply integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [hg1def]; ring
  have hconvDiff : ContDiff ℝ (⊤ : ℕ∞)
      (MeasureTheory.convolution Phi g1 (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume) :=
    HasCompactSupport.contDiff_convolution_right
      (ContinuousLinearMap.mul ℝ ℝ) hg1comp hPhiLoc hg1smooth
  rw [hAeq] at hconvDiff
  exact hconvDiff.of_le (by exact_mod_cast le_top)

/-- **`archTermC` is `C^∞` in the placement**: it is the autocorrelation of the window
`Phi·f`, i.e. the convolution `(Phi·f) ⋆ (Phi·f)`, smooth because a window is smooth and
compactly supported. -/
private theorem archTermC_contDiff {x : ℝ} {f : ℝ → ℝ} (hf : IsWindow x f) :
    ContDiff ℝ 1 (archTermC f) := by
  set g2 : ℝ → ℝ := fun w => Phi w * f w with hg2def
  have hg2even : ∀ w, g2 (-w) = g2 w := by
    intro w; simp only [hg2def, polya_even w, hf.even w]
  have hg2smooth : ContDiff ℝ (⊤ : ℕ∞) g2 := polya_smooth.mul hf.smooth
  have hg2comp : HasCompactSupport g2 := by
    have hfcomp : HasCompactSupport f := RiemannHypothesis.WindowL2.window_hasCompactSupport hf
    simpa [hg2def] using hfcomp.mul_left (f := Phi)
  have hg2Loc : MeasureTheory.LocallyIntegrable g2 := hg2smooth.continuous.locallyIntegrable
  have hCeq : MeasureTheory.convolution g2 g2 (ContinuousLinearMap.mul ℝ ℝ)
      MeasureTheory.volume = archTermC f := by
    funext u
    have step1 : (∫ w : ℝ, g2 w * g2 (u - w)) = ∫ w : ℝ, g2 w * g2 (w - u) := by
      congr 1; funext w
      have hev : g2 (u - w) = g2 (w - u) := by
        rw [show u - w = -(w - u) by ring, hg2even (w - u)]
      rw [hev]
    have step2 : (∫ w : ℝ, g2 w * g2 (w - u)) = ∫ w : ℝ, g2 (w + u) * g2 (w + u - u) :=
      (MeasureTheory.integral_add_right_eq_self (fun w => g2 w * g2 (w - u)) u).symm
    show MeasureTheory.convolution g2 g2 (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume u
        = archTermC f u
    rw [MeasureTheory.convolution_mul, step1, step2]
    simp only [add_sub_cancel_right]
    show (∫ w : ℝ, g2 (w + u) * g2 w) = archTermC f u
    unfold archTermC
    apply integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [hg2def]; ring
  have hconvDiff : ContDiff ℝ (⊤ : ℕ∞)
      (MeasureTheory.convolution g2 g2 (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume) :=
    HasCompactSupport.contDiff_convolution_right
      (ContinuousLinearMap.mul ℝ ℝ) hg2comp hg2Loc hg2smooth
  rw [hCeq] at hconvDiff
  exact hconvDiff.of_le (by exact_mod_cast le_top)

/-- For a window `f`, the weighted Pólya jump is `C¹` in the translation. -/
theorem weightedJump_contDiff {x : ℝ} {f : ℝ → ℝ} (hf : IsWindow x f) :
    ContDiff ℝ 1 (weightedJump Phi f) := by
  have heq : weightedJump Phi f = fun u => 2 * archTermA f u - 2 * archTermC f u :=
    funext fun u => weightedJump_eq_two_mul_sub hf u
  rw [heq]
  exact (contDiff_const.mul (archTermA_contDiff hf)).sub (contDiff_const.mul (archTermC_contDiff hf))

/-- `levyTaper` vanishes for `u ≤ δ`: `(u-δ)/δ ≤ 0`.  In particular (since `δ > 0`) it
vanishes for every `u ≤ 0`. -/
private theorem levyTaper_eq_zero_of_le {δ R u : ℝ} (hδ : 0 < δ) (hu : u ≤ δ) :
    levyTaper δ R u = 0 := by
  unfold levyTaper
  have h1 : (u - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]

/-- `levyTaper` vanishes beyond its own half-width `R` (from `taper`'s support). -/
private theorem levyTaper_eq_zero_of_lt_abs {δ R u : ℝ} (h : R < |u|) :
    levyTaper δ R u = 0 := by
  unfold levyTaper
  have ht : taper (2 * R) u = 0 :=
    taper_support (2 * R) u (by rwa [show 2 * R / 2 = R by ring])
  rw [ht, mul_zero]

/-- `levyTaper` vanishes exactly at its own two endpoints `±R` — one smooth-transition
factor of the inner `taper (2R)` sits exactly at its zero point `0`. -/
private theorem levyTaper_endpoints_zero (δ R : ℝ) :
    levyTaper δ R R = 0 ∧ levyTaper δ R (-R) = 0 := by
  unfold levyTaper taper taperFactor1 taperFactor2
  refine ⟨?_, ?_⟩
  · have h0 : (2 * R / 2 - R) / taperδ = 0 := by ring
    rw [h0, Real.smoothTransition.zero_of_nonpos le_rfl, zero_mul, mul_zero]
  · have h0 : (2 * R / 2 + -R) / taperδ = 0 := by ring
    rw [h0, Real.smoothTransition.zero_of_nonpos le_rfl, mul_zero, mul_zero]

/-- **The profile conditions of the canonical taper.** -/
theorem levyTaper_profile {x : ℝ} {f : ℝ → ℝ} (hf : IsWindow x f)
    {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    (∀ u, u ≤ 0 → levyTaper δ R u = 0) ∧
      ContDiff ℝ 1 (taperedHorizonJumpProfile (levyTaper δ R) f) ∧
      Function.support (taperedHorizonJumpProfile (levyTaper δ R) f) ⊆ Set.Icc (-R) R ∧
      taperedHorizonJumpProfile (levyTaper δ R) f (-R) = 0 ∧
      taperedHorizonJumpProfile (levyTaper δ R) f R = 0 := by
  have hchi0 : ∀ u, u ≤ 0 → levyTaper δ R u = 0 :=
    fun u hu => levyTaper_eq_zero_of_le hδ (hu.trans hδ.le)
  have hLevyContDiff : ContDiff ℝ (⊤ : ℕ∞) (levyTaper δ R) := levyTaper_contDiff δ R
  have hcontdiff : ContDiff ℝ 1 (taperedHorizonJumpProfile (levyTaper δ R) f) := by
    rw [contDiff_iff_contDiffAt]
    intro u
    unfold taperedHorizonJumpProfile
    rcases lt_or_ge u δ with hu | hu
    · have hzero : ∀ᶠ t in nhds u, levyTaper δ R t * weightedJump Phi f t /
          (1 - Real.exp (-2 * t)) = 0 := by
        have hopen : ∀ᶠ t in nhds u, t < δ := isOpen_Iio.eventually_mem hu
        filter_upwards [hopen] with t ht
        rw [levyTaper_eq_zero_of_le hδ ht.le, zero_mul, zero_div]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero
    · have hupos : 0 < u := lt_of_lt_of_le hδ hu
      have hden : (1 : ℝ) - Real.exp (-2 * u) ≠ 0 := by
        have hlt1 : Real.exp (-2 * u) < 1 := by
          rw [show (1 : ℝ) = Real.exp 0 by simp]
          exact Real.exp_lt_exp.mpr (by linarith)
        linarith
      have hLevyAt : ContDiffAt ℝ 1 (levyTaper δ R) u :=
        (hLevyContDiff.of_le (by exact_mod_cast le_top)).contDiffAt
      have hnum : ContDiffAt ℝ 1 (fun t => levyTaper δ R t * weightedJump Phi f t) u :=
        hLevyAt.mul (weightedJump_contDiff hf).contDiffAt
      have hdenAt : ContDiffAt ℝ 1 (fun t : ℝ => (1 : ℝ) - Real.exp (-2 * t)) u := by
        have hd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (1 : ℝ) - Real.exp (-2 * t)) := by fun_prop
        exact (hd.of_le (by exact_mod_cast le_top)).contDiffAt
      exact hnum.div hdenAt hden
  refine ⟨hchi0, hcontdiff, ?_, ?_, ?_⟩
  · apply Function.support_subset_iff'.mpr
    intro u hu
    have huR : R < |u| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hu
      rw [lt_abs]
      rcases hu with hu | hu
      · right; linarith
      · left; exact hu
    unfold taperedHorizonJumpProfile
    rw [levyTaper_eq_zero_of_lt_abs huR, zero_mul, zero_div]
  · unfold taperedHorizonJumpProfile
    rw [(levyTaper_endpoints_zero δ R).2, zero_mul, zero_div]
  · unfold taperedHorizonJumpProfile
    rw [(levyTaper_endpoints_zero δ R).1, zero_mul, zero_div]

/-- **The closed horizon-kernel integrand is integrable on the positive half-line.** Each
exponential component is integrable (`fullWeightedLevyIntegrand_integrableOn`); the partial
sums over the exponential index are dominated (in lintegral) by the finite scalar
`fullWeightedLevyEnergy f` (`summable_fullWeightedLevyTerm`) and converge a.e. to the closed
kernel product (`candidateKernel_eq_tsum`), so `integrable_of_tendsto` applies. -/
private theorem candidateKernel_weightedJump_integrableOn_Ioi {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    IntegrableOn (fun u => candidateKernel u * weightedJump Phi f u) (Set.Ioi (0 : ℝ)) := by
  set F : ℝ → ℝ := fun u => candidateKernel u * weightedJump Phi f u with hFdef
  set G : ℕ → ℝ → ℝ := fun k u =>
    Real.exp (-(2 * (k : ℝ) + 1 / 2) * u) * weightedJump Phi f u with hGdef
  set Fn : ℕ → ℝ → ℝ := fun n u => ∑ k ∈ Finset.range n, G k u with hFndef
  have hGnonneg : ∀ k u, 0 ≤ G k u :=
    fun k u => mul_nonneg (Real.exp_pos _).le
      (weightedJump_nonneg Phi f RHClose.PhiPositivity.phiNonneg_holds u)
  have hGF : ∀ᵐ u ∂ (volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun n => Fn n u) atTop (nhds (F u)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    have hr0 : 0 ≤ Real.exp (-2 * u) := (Real.exp_pos _).le
    have hr1 : Real.exp (-2 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hsummable0 : Summable (fun k : ℕ => Real.exp (-(2 * (k : ℝ) + 1 / 2) * u)) := by
      have hgeom : Summable (fun k : ℕ => Real.exp (-u / 2) * Real.exp (-2 * u) ^ k) :=
        (summable_geometric_of_lt_one hr0 hr1).mul_left _
      refine hgeom.congr (fun k => ?_)
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    have hHasSum0 : HasSum (fun k : ℕ => Real.exp (-(2 * (k : ℝ) + 1 / 2) * u))
        (candidateKernel u) := by
      rw [candidateKernel_eq_tsum u hu']
      exact hsummable0.hasSum
    have hHasSum : HasSum (fun k => G k u) (F u) := by
      have h := hHasSum0.mul_right (weightedJump Phi f u)
      simpa [hGdef, hFdef] using h
    simpa only [hFndef] using hHasSum.tendsto_sum_nat
  have hFnInt : ∀ n : ℕ, IntegrableOn (Fn n) (Set.Ioi (0 : ℝ)) := by
    intro n
    exact MeasureTheory.integrable_finset_sum (Finset.range n)
      (fun k _ => fullWeightedLevyIntegrand_integrableOn hx hf k)
  have hGmeas : ∀ n : ℕ, AEStronglyMeasurable (Fn n) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun n => (hFnInt n).aestronglyMeasurable
  have hFnnonneg : ∀ n u, 0 ≤ Fn n u := by
    intro n u
    exact Finset.sum_nonneg fun k _ => hGnonneg k u
  have hsum_le : ∀ n : ℕ, (∫ u in Set.Ioi (0 : ℝ), Fn n u) ≤ fullWeightedLevyEnergy f := by
    intro n
    have heq : (∫ u in Set.Ioi (0 : ℝ), Fn n u) = ∑ k ∈ Finset.range n, fullWeightedLevyTerm f k := by
      show (∫ u in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range n, G k u) = _
      rw [MeasureTheory.integral_finset_sum (Finset.range n)
        (fun k _ => fullWeightedLevyIntegrand_integrableOn hx hf k)]
      rfl
    rw [heq]
    have hnn : ∀ k : ℕ, 0 ≤ fullWeightedLevyTerm f k := by
      intro k
      unfold fullWeightedLevyTerm
      apply setIntegral_nonneg measurableSet_Ioi
      intro u _; exact hGnonneg k u
    exact (summable_fullWeightedLevyTerm hx hf).sum_le_tsum (Finset.range n) (fun k _ => hnn k)
  have hlin : liminf (fun n => ∫⁻ u, ‖Fn n u‖ₑ ∂ (volume.restrict (Set.Ioi (0 : ℝ)))) atTop
      ≤ ENNReal.ofReal (fullWeightedLevyEnergy f) := by
    apply Filter.liminf_le_of_frequently_le'
    apply Filter.Eventually.frequently
    filter_upwards with n
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hFnInt n)]
    apply ENNReal.ofReal_le_ofReal
    calc (∫ u in Set.Ioi (0 : ℝ), ‖Fn n u‖) = ∫ u in Set.Ioi (0 : ℝ), Fn n u := by
          apply integral_congr_ae
          filter_upwards with u
          rw [Real.norm_eq_abs, abs_of_nonneg (hFnnonneg n u)]
      _ ≤ fullWeightedLevyEnergy f := hsum_le n
  have hlin_ne : liminf (fun n => ∫⁻ u, ‖Fn n u‖ₑ ∂ (volume.restrict (Set.Ioi (0 : ℝ)))) atTop
      ≠ ⊤ := (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top).ne
  exact integrable_of_tendsto hGF hGmeas hlin_ne

/-- **The tapered archimedean integral tends to the full Lévy energy** along
`δ = 1/R`, `R → ∞`. -/
theorem levyTaper_integral_tendsto {x : ℝ} {f : ℝ → ℝ} (hx : 1 < x) (hf : IsWindow x f) :
    Tendsto (fun R : ℝ ↦ ∫ u in Set.Ioc (-R) R,
        levyTaper (1 / R) R u * (candidateKernel u * weightedJump Phi f u))
      atTop (nhds (fullWeightedLevyEnergy f)) := by
  set F : ℝ → ℝ := fun u => candidateKernel u * weightedJump Phi f u with hFdef
  have hInt : IntegrableOn F (Set.Ioi (0 : ℝ)) :=
    candidateKernel_weightedJump_integrableOn_Ioi hx hf
  have hIndInt : Integrable (Set.indicator (Set.Ioi (0 : ℝ)) F) :=
    hInt.integrable_indicator measurableSet_Ioi
  have hFnonneg : ∀ u : ℝ, 0 < u → 0 ≤ F u := by
    intro u hu
    have hker : 0 ≤ candidateKernel u := by
      unfold candidateKernel
      apply div_nonneg (Real.exp_pos _).le
      have : Real.exp (-2 * u) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    exact mul_nonneg hker
      (weightedJump_nonneg Phi f RHClose.PhiPositivity.phiNonneg_holds u)
  have hmeas : ∀ R : ℝ, AEStronglyMeasurable (fun u => levyTaper (1 / R) R u * F u) volume := by
    intro R
    apply Measurable.aestronglyMeasurable
    have hL : Measurable (levyTaper (1 / R) R) := (levyTaper_contDiff (1 / R) R).continuous.measurable
    have hFmeas : Measurable F := candidateKernel_measurable.mul (weightedJump_contDiff hf).continuous.measurable
    exact hL.mul hFmeas
  have hkey : Tendsto (fun R : ℝ ↦ ∫ u : ℝ, levyTaper (1 / R) R u * F u) atTop
      (nhds (∫ u, Set.indicator (Set.Ioi (0 : ℝ)) F u)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (Set.indicator (Set.Ioi (0 : ℝ)) F) ?_ ?_ hIndInt ?_
    · filter_upwards with R
      exact hmeas R
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      filter_upwards with u
      rcases lt_or_ge 0 u with hu | hu
      · have hu' : u ∈ Set.Ioi (0 : ℝ) := hu
        rw [Set.indicator_of_mem hu', Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (levyTaper_nonneg (1/R) R u) (hFnonneg u hu))]
        calc levyTaper (1 / R) R u * F u ≤ 1 * F u :=
              mul_le_mul_of_nonneg_right (levyTaper_le_one (1/R) R u) (hFnonneg u hu)
          _ = F u := one_mul _
      · have hu' : u ∉ Set.Ioi (0 : ℝ) := by simpa using hu
        rw [Set.indicator_of_notMem hu']
        have hδpos : 0 < 1 / R := by positivity
        rw [levyTaper_eq_zero_of_le hδpos (by linarith), zero_mul, norm_zero]
    · filter_upwards with u
      rcases lt_or_ge 0 u with hu | hu
      · have hev : (fun R : ℝ => levyTaper (1 / R) R u * F u) =ᶠ[atTop] (fun _ => F u) := by
          filter_upwards [eventually_ge_atTop (2 / u), eventually_ge_atTop (u + taperδ)]
            with R hR1 hR2
          have hRpos : 0 < R := lt_of_lt_of_le (add_pos hu taperδ_pos) hR2
          have hδpos : 0 < 1 / R := by positivity
          have hu2R : (2 : ℝ) ≤ u * R := by
            rw [div_le_iff₀ hu] at hR1
            linarith [hR1, mul_comm R u]
          have h2R : (2 : ℝ) / R ≤ u := by
            rw [div_le_iff₀ hRpos]; linarith [hu2R]
          have h1 : (1 : ℝ) ≤ (u - 1 / R) / (1 / R) := by
            rw [le_div_iff₀ hδpos, one_mul]
            have heq : (2 : ℝ) / R = 1 / R + 1 / R := by ring
            linarith [h2R, heq]
          have h2 : |u| ≤ 2 * R / 2 - taperδ := by
            rw [abs_of_pos hu]
            linarith [hR2]
          have hsmooth1 : Real.smoothTransition ((u - 1 / R) / (1 / R)) = 1 :=
            Real.smoothTransition.one_of_one_le h1
          have htaper1 : taper (2 * R) u = 1 := taper_eq_one (2 * R) u h2
          unfold levyTaper
          rw [hsmooth1, htaper1, one_mul, one_mul]
        have hu' : u ∈ Set.Ioi (0 : ℝ) := hu
        rw [Set.indicator_of_mem hu']
        exact Tendsto.congr' hev.symm tendsto_const_nhds
      · have hu' : u ∉ Set.Ioi (0 : ℝ) := by simpa using hu
        rw [Set.indicator_of_notMem hu']
        have hev : (fun R : ℝ => levyTaper (1 / R) R u * F u) =ᶠ[atTop] (fun _ => (0:ℝ)) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          have hδpos : 0 < 1 / R := by positivity
          rw [levyTaper_eq_zero_of_le hδpos (by linarith), zero_mul]
        exact Tendsto.congr' hev.symm tendsto_const_nhds
  have hindicator_int : (∫ u, Set.indicator (Set.Ioi (0 : ℝ)) F u) = fullWeightedLevyEnergy f := by
    rw [MeasureTheory.integral_indicator measurableSet_Ioi]
    exact integral_candidateKernel_weightedJump_eq_fullWeightedLevyEnergy hx hf
  rw [hindicator_int] at hkey
  refine hkey.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hδpos : 0 < 1 / R := by positivity
  have hzero_outside : ∀ u, u ∉ Set.Ioc (-R) R → levyTaper (1 / R) R u * F u = 0 := by
    intro u hu
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
    rcases hu with hu | hu
    · rw [levyTaper_eq_zero_of_le hδpos (by linarith), zero_mul]
    · rw [levyTaper_eq_zero_of_lt_abs (by rw [abs_of_pos (by linarith : (0:ℝ) < u)]; linarith),
        zero_mul]
  have heq : (fun u => levyTaper (1 / R) R u * F u) =
      Set.indicator (Set.Ioc (-R) R) (fun u => levyTaper (1 / R) R u * F u) := by
    funext u
    by_cases h : u ∈ Set.Ioc (-R) R
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, hzero_outside u h]
  show (∫ u, levyTaper (1 / R) R u * F u) = ∫ u in Set.Ioc (-R) R, levyTaper (1 / R) R u * F u
  conv_lhs => rw [heq]
  rw [MeasureTheory.integral_indicator measurableSet_Ioc]

/-- The arithmetic match of the orientation energy with the finite golden
packing energy of the canonical taper, uniformly in large widths. -/
def CanonicalPackingMatch
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (coefficient : ℕ → ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ᶠ k in atTop,
    |horizonOrientationEnergy (G.tower (rung k)) (metric k) (coefficient k) -
      compactGoldenPackingTotalEnergy R (G.levelPrime (rung k)) (levyTaper (1 / R) R) f| ≤ ε

/-- **The energy approximation from the canonical-taper match.** -/
theorem energyPackingApprox_of_canonicalMatch
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (coefficient : ℕ → ℕ → ℝ)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f)
    (hmatch : CanonicalPackingMatch G rung metric coefficient f) :
    EnergyPackingApprox G rung metric coefficient f := by
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := hmatch ε hε
  have htendsto := levyTaper_integral_tendsto hx hf
  have hev : ∀ᶠ R : ℝ in atTop,
      |(∫ u in Set.Ioc (-R) R,
          levyTaper (1 / R) R u * (candidateKernel u * weightedJump Phi f u)) -
        fullWeightedLevyEnergy f| ≤ ε := by
    have h := (Metric.tendsto_nhds.mp htendsto) ε hε
    filter_upwards [h] with R hR
    rw [Real.dist_eq] at hR
    exact hR.le
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp hev
  set R : ℝ := max (max R₀ R₁) 1 with hRdef
  have hR0R : R₀ ≤ R := le_trans (le_max_left R₀ R₁) (le_max_left (max R₀ R₁) 1)
  have hR1R : R₁ ≤ R := le_trans (le_max_right R₀ R₁) (le_max_left (max R₀ R₁) 1)
  have hR1le : (1 : ℝ) ≤ R := le_max_right (max R₀ R₁) 1
  have hRpos : 0 < R := lt_of_lt_of_le one_pos hR1le
  have hδ : 0 < 1 / R := by positivity
  obtain ⟨hchi0, hcd, hsupp, hlo, hhi⟩ := levyTaper_profile hf hδ R
  exact ⟨R, levyTaper (1 / R) R, hRpos.le, hchi0, hcd, hsupp, hlo, hhi,
    hR₁ R hR1R, hR₀ R hR0R⟩

/-- **RH from the octant close with both canonical profiles.**  The remaining
inputs are the two arithmetic matches against the fixed canonical taper and
profile. -/
theorem riemannHypothesis_of_octantCanonicalMatches
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (window : ℝ → (ℝ → ℝ) → ℕ → ℕ → ℝ)
    (e0 e1 : ℝ) (chi0 chi1 : ℕ → ℝ)
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    (henergy : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      CanonicalPackingMatch G rung metric (window x f) f)
    (hvar : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      CanonicalCovarianceMatch G rung (window x f) f) :
    RiemannHypothesis.RiemannHypothesis :=
  riemannHypothesis_of_octantCanonicalMatch G rung metric window e0 e1 chi0 chi1
    hlevels
    (fun x hx f hf ↦ energyPackingApprox_of_canonicalMatch G rung metric
      (window x f) hx hf (henergy x hx f hf))
    hvar

#print axioms weightedJump_contDiff
#print axioms levyTaper_profile
#print axioms levyTaper_integral_tendsto
#print axioms energyPackingApprox_of_canonicalMatch
#print axioms riemannHypothesis_of_octantCanonicalMatches

end

end RHClose.OctantEnergyProfile
