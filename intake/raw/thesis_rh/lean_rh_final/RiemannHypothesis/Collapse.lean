import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import RiemannHypothesis.Certificate
import RiemannHypothesis.Oscillator

/-!
# The collapse and the payment — sockets 4 & 5, drafted (statements first)

Bench-fixed statements (168d: 3/3 PASS; 168e: the capstone axis is the
level; sealed 2026-07-04). Socket 4: the comb collapses into the arch
side's cos-sectors via Wiener–Khinchin (= the multiplicative addition
theorem), leaving W diagonal-plus-pole with the explicit univariate
multiplier `m_x = k − 2·D_x`. Socket 5: the payment is the FG-shape
statement on the LEVEL axis — the mirror-paid margin monotone toward
the defined limit `2 + γ − ln 4π` (receipts 161/114/165b; the FG
engine is the Lean template).

Templates (read whole): QExpansion.lean (Parseval side: the Lambert
collapse `tsum_sigma_eqn`, the swap kit `a4`), Payment.lean (the mirror
carrier), BalanceLimit.lean (the constant).
-/

namespace RiemannHypothesis.Collapse

open MeasureTheory RiemannHypothesis

/-- **The Dirichlet kernel at level x** — the prime leg of the collapsed
form: `D_x(τ) = Σ_{n ≤ x} Λ(n)·n^{−1/2}·cos(τ·log n)` (a finite sum). -/
noncomputable def dirichletKernel (x : ℝ) (τ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
    (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2) * Real.cos (τ * Real.log n) else 0)

/-- **The collapsed multiplier** `m_x = k − 2·D_x` — the one univariate
function the certificate compressed into (168d). -/
noncomputable def collapsedMultiplier (x : ℝ) (τ : ℝ) : ℝ :=
  archKernel τ - 2 * dirichletKernel x τ

section WienerKhinchin

open scoped FourierTransform RealInnerProductSpace ContDiff SchwartzMap
open MeasureTheory Convolution

variable {x : ℝ} {g : ℝ → ℝ}

/-- The complexified window. -/
private noncomputable def GC (g : ℝ → ℝ) : ℝ → ℂ := fun w => (g w : ℂ)

private lemma GC_continuous (hg : IsWindow x g) : Continuous (GC g) :=
  Complex.continuous_ofReal.comp hg.smooth.continuous

private lemma GC_hasCompactSupport (hx : 1 < x) (hg : IsWindow x g) :
    HasCompactSupport (GC g) := by
  refine HasCompactSupport.intro (isCompact_Icc
    (a := -(Real.log x / 2)) (b := Real.log x / 2)) ?_
  intro w hw
  have habs : Real.log x / 2 < |w| := by
    rcases abs_cases w with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      · simp only [Set.mem_Icc, not_and_or, not_le] at hw
        rcases hw with h | h <;> [skip; skip] <;> rw [h1] <;> linarith
  simp [GC, hg.support w habs]

private lemma GC_integrable (hx : 1 < x) (hg : IsWindow x g) : Integrable (GC g) :=
  (GC_continuous hg).integrable_of_hasCompactSupport (GC_hasCompactSupport hx hg)

/-- **The transform is real-even**: `𝓕(G)(ξ) = cosTransform g (2πξ)`. -/
private lemma fourier_GC_eq_cosTransform (hx : 1 < x) (hg : IsWindow x g) (ξ : ℝ) :
    𝓕 (GC g) ξ = (cosTransform g (2 * Real.pi * ξ) : ℂ) := by
  rw [Real.fourier_eq']
  have hgr : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc
      (a := -(Real.log x / 2)) (b := Real.log x / 2)) ?_
    intro w hw
    have habs : Real.log x / 2 < |w| := by
      rcases abs_cases w with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        · simp only [Set.mem_Icc, not_and_or, not_le] at hw
          rcases hw with h | h <;> [skip; skip] <;> rw [h1] <;> linarith
    exact hg.support w habs
  have hpt : ∀ v : ℝ,
      Complex.exp ((↑(-2 * Real.pi * (inner ℝ v ξ : ℝ)) * Complex.I)) • GC g v
        = ((g v * Real.cos (2 * Real.pi * ξ * v) : ℝ) : ℂ)
          - Complex.I * ((g v * Real.sin (2 * Real.pi * ξ * v) : ℝ) : ℂ) := by
    intro v
    have hinner : (inner ℝ v ξ : ℝ) = v * ξ := by
      simp [RCLike.inner_apply, mul_comm]
    rw [hinner, show ((↑(-2 * Real.pi * (v * ξ)) : ℂ) * Complex.I)
        = (↑(-(2 * Real.pi * ξ * v)) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I]
    simp only [GC, smul_eq_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  simp_rw [hpt]
  have hIa : MeasureTheory.Integrable
      (fun v : ℝ => ((g v * Real.cos (2 * Real.pi * ξ * v) : ℝ) : ℂ)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact Complex.continuous_ofReal.comp (hg.smooth.continuous.mul (by continuity))
    · exact (hgr.mul_right).comp_left (g := Complex.ofReal) rfl
  have hIb : MeasureTheory.Integrable
      (fun v : ℝ => ((g v * Real.sin (2 * Real.pi * ξ * v) : ℝ) : ℂ)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact Complex.continuous_ofReal.comp (hg.smooth.continuous.mul (by continuity))
    · exact (hgr.mul_right).comp_left (g := Complex.ofReal) rfl
  have hzero : (∫ v : ℝ, g v * Real.sin (2 * Real.pi * ξ * v)) = 0 := by
    have h1 : (∫ v : ℝ, g v * Real.sin (2 * Real.pi * ξ * v))
        = ∫ v : ℝ, -(g v * Real.sin (2 * Real.pi * ξ * v)) := by
      conv_lhs => rw [← MeasureTheory.integral_neg_eq_self
        (fun v => g v * Real.sin (2 * Real.pi * ξ * v))]
      congr 1
      funext v
      rw [hg.even v, show 2 * Real.pi * ξ * (-v) = -(2 * Real.pi * ξ * v) by ring,
        Real.sin_neg]
      ring
    rw [MeasureTheory.integral_neg] at h1
    linarith
  rw [MeasureTheory.integral_sub hIa (hIb.const_mul Complex.I),
    MeasureTheory.integral_const_mul]
  have hca : (∫ a : ℝ, ((g a * Real.cos (2 * Real.pi * ξ * a) : ℝ) : ℂ))
      = (((∫ a : ℝ, g a * Real.cos (2 * Real.pi * ξ * a)) : ℝ) : ℂ) := by
    simpa using (integral_ofReal (𝕜 := ℂ)
      (f := fun a : ℝ => g a * Real.cos (2 * Real.pi * ξ * a)))
  have hcb : (∫ a : ℝ, ((g a * Real.sin (2 * Real.pi * ξ * a) : ℝ) : ℂ))
      = (((∫ a : ℝ, g a * Real.sin (2 * Real.pi * ξ * a)) : ℝ) : ℂ) := by
    simpa using (integral_ofReal (𝕜 := ℂ)
      (f := fun a : ℝ => g a * Real.sin (2 * Real.pi * ξ * a)))
  rw [hca, hcb, hzero]
  simp [cosTransform]

/-- **The autocorrelation is the convolution** (evenness + shift). -/
private lemma autocorr_eq_convolution (hx : 1 < x) (hg : IsWindow x g) (t : ℝ) :
    (GC g ⋆[ContinuousLinearMap.mul ℂ ℂ] GC g) t
      = ((∫ w : ℝ, g w * g (w + t) : ℝ) : ℂ) := by
  calc (GC g ⋆[ContinuousLinearMap.mul ℂ ℂ] GC g) t
      = ∫ w : ℝ, GC g w * GC g (t - w) := by
        rw [MeasureTheory.convolution_def]
        simp
    _ = ∫ w : ℝ, ((g w * g (w - t) : ℝ) : ℂ) := by
        congr 1
        funext w
        have hev : g (t - w) = g (w - t) := by
          rw [← hg.even (w - t)]
          ring_nf
        simp [GC, hev]
    _ = (((∫ w : ℝ, g w * g (w - t)) : ℝ) : ℂ) := integral_ofReal
    _ = ((∫ w : ℝ, g w * g (w + t) : ℝ) : ℂ) := by
        norm_cast
        calc ∫ w : ℝ, g w * g (w - t)
            = ∫ w : ℝ, g (w + t) * g (w + t - t) :=
              (MeasureTheory.integral_add_right_eq_self
                (fun w => g w * g (w - t)) t).symm
          _ = ∫ w : ℝ, g w * g (w + t) := by
              congr 1
              funext w
              rw [add_sub_cancel_right, mul_comm]


/-- **Socket 4a (Wiener–Khinchin per prime power; 168d-i, worst 1.8e-8):**
for a window `g`, the autocorrelation at `log n` equals the spectral
integral — the multiplicative addition theorem integrated. PROVED by the
whole-read method: convolution theorem (raw form) + Fourier inversion +
the even/2π reduction. -/
lemma autocorr_eq_spectral {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ}
    (hg : IsWindow x g) (n : ℕ) (hn : 2 ≤ n) :
    ∫ w : ℝ, g w * g (w + Real.log n)
      = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
          cosTransform g τ ^ 2 * Real.cos (τ * Real.log n) := by
  have hGc := GC_continuous (x := x) hg
  have hGcs := GC_hasCompactSupport hx hg
  have hGi := GC_integrable hx hg
  set Gs : 𝓢(ℝ, ℂ) :=
    hGcs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg.smooth) with hGsdef
  have hGs_coe : ⇑Gs = GC g := rfl
  set A : ℝ → ℂ := GC g ⋆[ContinuousLinearMap.mul ℂ ℂ] GC g with hAdef
  have hAi : MeasureTheory.Integrable A :=
    hGi.integrable_convolution _ hGi
  have hAc : Continuous A := by
    obtain ⟨C, hC⟩ := hGcs.exists_bound_of_continuous hGc
    exact BddAbove.continuous_convolution_right_of_integrable _
      ⟨C, by rintro y ⟨w, rfl⟩; exact hC w⟩ hGi hGc
  have hFGC : Integrable (𝓕 (GC g)) := by
    rw [← hGs_coe, ← SchwartzMap.fourier_coe]
    exact (𝓕 Gs).integrable
  have hFA_fun : 𝓕 A = fun ξ : ℝ => 𝓕 (GC g) ξ * 𝓕 (GC g) ξ := by
    funext ξ
    rw [hAdef, Real.fourier_mul_convolution_eq hGi hGi hGc hGc]
  have hFAi : MeasureTheory.Integrable (𝓕 A) := by
    rw [hFA_fun]
    refine MeasureTheory.Integrable.bdd_mul
      (c := SchwartzMap.seminorm ℝ 0 0 (𝓕 Gs)) hFGC ?_ ?_
    · rw [← hGs_coe, ← SchwartzMap.fourier_coe]
      exact (𝓕 Gs).continuous.aestronglyMeasurable
    · filter_upwards with ξ
      rw [← hGs_coe, ← SchwartzMap.fourier_coe]
      exact SchwartzMap.norm_le_seminorm ℝ (𝓕 Gs) ξ
  -- inversion at log n
  have hinv : A (Real.log n) = 𝓕⁻ (𝓕 A) (Real.log n) :=
    (hAi.fourierInv_fourier_eq hFAi hAc.continuousAt).symm
  -- the packaged real-even reduction (the corpus discipline: one lemma, used twice)
  have hcosT_even : ∀ ξ : ℝ, cosTransform g (2 * Real.pi * (-ξ))
      = cosTransform g (2 * Real.pi * ξ) := by
    intro ξ
    unfold cosTransform
    congr 1
    funext w
    rw [show 2 * Real.pi * (-ξ) * w = -(2 * Real.pi * ξ * w) by ring, Real.cos_neg]
  have hFA_eq : ∀ ξ : ℝ, 𝓕 A ξ = ((cosTransform g (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) := by
    intro ξ
    rw [hFA_fun]
    show 𝓕 (GC g) ξ * 𝓕 (GC g) ξ = _
    rw [fourier_GC_eq_cosTransform hx hg]
    push_cast
    ring
  -- h := the real even integrand of the inverse side
  set h : ℝ → ℝ := fun ξ => cosTransform g (2 * Real.pi * ξ) ^ 2 with hhdef
  have hh_even : ∀ ξ, h (-ξ) = h ξ := by
    intro ξ
    simp only [hhdef]
    rw [hcosT_even ξ]
  have hhC : (fun ξ : ℝ => (h ξ : ℂ)) = 𝓕 A := by
    funext ξ
    rw [hFA_eq ξ]
  have hhi : MeasureTheory.Integrable (fun ξ : ℝ => (h ξ : ℂ)) := by
    rw [hhC]; exact hFAi
  have hhi_re : MeasureTheory.Integrable h := by
    have := hhi.re
    refine this.congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp
  -- the inverse transform of a real even function is its cosine integral
  have hinv_cos : 𝓕⁻ (𝓕 A) (Real.log n)
      = ((∫ ξ : ℝ, h ξ * Real.cos (2 * Real.pi * ξ * Real.log n) : ℝ) : ℂ) := by
    rw [← hhC, Real.fourierInv_eq]
    have hpt : ∀ ξ : ℝ,
        𝐞 (inner ℝ ξ (Real.log n)) • ((h ξ : ℂ))
          = ((h ξ * Real.cos (2 * Real.pi * ξ * Real.log n) : ℝ) : ℂ)
            + Complex.I * ((h ξ * Real.sin (2 * Real.pi * ξ * Real.log n) : ℝ) : ℂ) := by
      intro ξ
      have hinner : (inner ℝ ξ (Real.log n) : ℝ) = ξ * Real.log n := by
        simp [RCLike.inner_apply, mul_comm]
      rw [Circle.smul_def, Real.fourierChar_apply, hinner]
      rw [show ((2 * Real.pi * (ξ * Real.log n) : ℝ) : ℂ) * Complex.I
          = (↑(2 * Real.pi * ξ * Real.log n) : ℂ) * Complex.I by push_cast; ring]
      rw [Complex.exp_mul_I]
      simp only [smul_eq_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast
      ring
    simp_rw [hpt]
    have hIcos : MeasureTheory.Integrable (fun ξ : ℝ =>
        ((h ξ * Real.cos (2 * Real.pi * ξ * Real.log n) : ℝ) : ℂ)) := by
      have hmul : MeasureTheory.Integrable (fun ξ : ℝ =>
          Real.cos (2 * Real.pi * ξ * Real.log n) * h ξ) := by
        refine MeasureTheory.Integrable.bdd_mul (c := 1) hhi_re ?_ ?_
        · exact (by fun_prop : Continuous fun ξ : ℝ =>
            Real.cos (2 * Real.pi * ξ * Real.log n)).aestronglyMeasurable
        · filter_upwards with ξ
          simpa using Real.abs_cos_le_one (2 * Real.pi * ξ * Real.log n)
      exact (hmul.congr (Filter.Eventually.of_forall fun ξ => mul_comm _ _)).ofReal
    have hIsin : MeasureTheory.Integrable (fun ξ : ℝ =>
        ((h ξ * Real.sin (2 * Real.pi * ξ * Real.log n) : ℝ) : ℂ)) := by
      have hmul : MeasureTheory.Integrable (fun ξ : ℝ =>
          Real.sin (2 * Real.pi * ξ * Real.log n) * h ξ) := by
        refine MeasureTheory.Integrable.bdd_mul (c := 1) hhi_re ?_ ?_
        · exact (by fun_prop : Continuous fun ξ : ℝ =>
            Real.sin (2 * Real.pi * ξ * Real.log n)).aestronglyMeasurable
        · filter_upwards with ξ
          simpa using Real.abs_sin_le_one (2 * Real.pi * ξ * Real.log n)
      exact (hmul.congr (Filter.Eventually.of_forall fun ξ => mul_comm _ _)).ofReal
    have hsin_zero : (∫ ξ : ℝ, h ξ * Real.sin (2 * Real.pi * ξ * Real.log n)) = 0 := by
      have h1 : (∫ ξ : ℝ, h ξ * Real.sin (2 * Real.pi * ξ * Real.log n))
          = ∫ ξ : ℝ, -(h ξ * Real.sin (2 * Real.pi * ξ * Real.log n)) := by
        conv_lhs => rw [← MeasureTheory.integral_neg_eq_self
          (fun ξ : ℝ => h ξ * Real.sin (2 * Real.pi * ξ * Real.log n))]
        congr 1
        funext ξ
        rw [hh_even ξ, show 2 * Real.pi * (-ξ) * Real.log n
          = -(2 * Real.pi * ξ * Real.log n) by ring, Real.sin_neg]
        ring
      rw [MeasureTheory.integral_neg] at h1
      linarith
    rw [MeasureTheory.integral_add hIcos (hIsin.const_mul Complex.I),
      MeasureTheory.integral_const_mul]
    have hca : (∫ ξ : ℝ, ((h ξ * Real.cos (2 * Real.pi * ξ * Real.log n) : ℝ) : ℂ))
        = (((∫ ξ : ℝ, h ξ * Real.cos (2 * Real.pi * ξ * Real.log n)) : ℝ) : ℂ) :=
      integral_ofReal
    have hcb : (∫ ξ : ℝ, ((h ξ * Real.sin (2 * Real.pi * ξ * Real.log n) : ℝ) : ℂ))
        = (((∫ ξ : ℝ, h ξ * Real.sin (2 * Real.pi * ξ * Real.log n)) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hca, hcb, hsin_zero]
    simp
  -- cast down and reduce the line to Ioi via |·| and the 2π substitution
  have hmain : ∫ w : ℝ, g w * g (w + Real.log n)
      = ∫ ξ : ℝ, h ξ * Real.cos (2 * Real.pi * ξ * Real.log n) := by
    have hchain := (autocorr_eq_convolution hx hg (Real.log n)).symm.trans
      (hinv.trans hinv_cos)
    exact_mod_cast hchain
  rw [hmain]
  have hF_even : ∀ ξ : ℝ, h (-ξ) * Real.cos (2 * Real.pi * (-ξ) * Real.log n)
      = h ξ * Real.cos (2 * Real.pi * ξ * Real.log n) := by
    intro ξ
    rw [hh_even ξ, show 2 * Real.pi * (-ξ) * Real.log n
      = -(2 * Real.pi * ξ * Real.log n) by ring, Real.cos_neg]
  set F : ℝ → ℝ := fun u => h u * Real.cos (2 * Real.pi * u * Real.log n) with hFdef
  have habs : (∫ ξ : ℝ, F ξ) = ∫ ξ : ℝ, F |ξ| := by
    congr 1
    funext ξ
    rcases abs_cases ξ with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
    · rw [h1]
      simp only [hFdef]
      exact (hF_even ξ).symm
  rw [show (∫ ξ : ℝ, h ξ * Real.cos (2 * Real.pi * ξ * Real.log n)) = ∫ ξ : ℝ, F ξ from rfl,
    habs, integral_comp_abs]
  have hsub : (∫ u in Set.Ioi (0 : ℝ), F u)
      = (2 * Real.pi)⁻¹ * ∫ τ in Set.Ioi (0 : ℝ),
          cosTransform g τ ^ 2 * Real.cos (τ * Real.log n) := by
    have hcomp : ∀ u : ℝ, F u
        = (fun τ : ℝ => cosTransform g τ ^ 2 * Real.cos (τ * Real.log n))
            (2 * Real.pi * u) := by
      intro u
      simp only [hFdef, hhdef]
    calc (∫ u in Set.Ioi (0 : ℝ), F u)
        = ∫ u in Set.Ioi (0 : ℝ),
            (fun τ : ℝ => cosTransform g τ ^ 2 * Real.cos (τ * Real.log n))
              (2 * Real.pi * u) := by
          exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
            fun u _ => hcomp u
      _ = (2 * Real.pi)⁻¹ * ∫ τ in Set.Ioi (0 : ℝ),
            cosTransform g τ ^ 2 * Real.cos (τ * Real.log n) := by
          have := MeasureTheory.integral_comp_mul_left_Ioi
            (fun τ : ℝ => cosTransform g τ ^ 2 * Real.cos (τ * Real.log n)) 0
            (by positivity : (0 : ℝ) < 2 * Real.pi)
          rw [mul_zero] at this
          rw [this, smul_eq_mul]
  have h2pi : (2 : ℝ) * (2 * Real.pi)⁻¹ = 1 / Real.pi := by
    rw [mul_inv]
    field_simp
  rw [hsub, ← mul_assoc, h2pi]

end WienerKhinchin

/-- **ĝ² is integrable on the half-line** — `arch_integrable`'s own
two-band pattern (compact band + the τ⁻⁴ tail from quadratic decay),
with the kernel factor replaced by 1. -/
lemma cosTransform_sq_integrableOn {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ}
    (hg : IsWindow x g) :
    MeasureTheory.IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0) := by
  obtain ⟨C, hC⟩ := TheProof.cosTransform_sq_decay x hx g hg
  have hcont : Continuous fun τ => cosTransform g τ ^ 2 :=
    (TheProof.cosTransform_continuous x hx g hg).pow 2
  have h01 : MeasureTheory.IntegrableOn (fun τ => cosTransform g τ ^ 2)
      (Set.Ioc (0 : ℝ) 1) :=
    (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have h1i : MeasureTheory.IntegrableOn (fun τ => cosTransform g τ ^ 2)
      (Set.Ioi (1 : ℝ)) := by
    have h4 : MeasureTheory.IntegrableOn (fun τ : ℝ => τ ^ (-4 : ℝ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    refine MeasureTheory.Integrable.mono' (h4.const_mul (C ^ 2))
      (hcont.aestronglyMeasurable.restrict) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ1 : (1 : ℝ) ≤ τ := le_of_lt hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le one_pos hτ1
    have hsq : cosTransform g τ ^ 2 ≤ (C / τ ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hC τ hτ1) 2
      simpa [sq_abs] using this
    have hrw4 : τ ^ (-4 : ℝ) = 1 / τ ^ (4 : ℕ) := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hτ0.le, Real.rpow_natCast]
      simp [one_div]
    calc ‖cosTransform g τ ^ 2‖ = cosTransform g τ ^ 2 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      _ ≤ (C / τ ^ 2) ^ 2 := hsq
      _ = C ^ 2 * τ ^ (-4 : ℝ) := by
          rw [hrw4, mul_one_div, div_pow, ← pow_mul]
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← hunion]
  exact h01.union h1i

/-- **Socket 4b (the collapse; 168d-iii, worst 6.2e-7):** the Weil form
is diagonal-plus-pole in the cos-sectors —
`W(g) = 2·M₀(g)² + (1/π)∫ ĝ(τ)²·m_x(τ) dτ`. PROVED from 4a: the comb is
finite, so Wiener–Khinchin per prime power + `integral_finset_sum`
(no Fubini) collapse it into the spectral side; the `k`/`D_x` split rides
the two standing integrabilities; `Λ(0) = Λ(1) = 0` aligns the index sets. -/
theorem weilForm_eq_diagonal_plus_pole {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ}
    (hg : IsWindow x g) :
    weilForm x g = 2 * poleMoment g ^ 2
      + (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
          cosTransform g τ ^ 2 * collapsedMultiplier x τ := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  -- the two standing integrabilities on the half-line
  have hk : MeasureTheory.IntegrableOn
      (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0) :=
    TheProof.arch_integrable x hx g hg
  have hg2 : MeasureTheory.IntegrableOn
      (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0) :=
    cosTransform_sq_integrableOn hx hg
  -- each comb sector is integrable: bounded `Λ(n)n^{−1/2}·cos` times ĝ²
  have hterm : ∀ n : ℕ, MeasureTheory.IntegrableOn
      (fun τ => cosTransform g τ ^ 2
        * (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2)
            * Real.cos (τ * Real.log n) else 0)) (Set.Ioi 0) := by
    intro n
    by_cases h2 : 2 ≤ n
    · simp only [if_pos h2]
      have hc : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2) :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      have hmul : MeasureTheory.IntegrableOn
          (fun τ => (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2)
            * Real.cos (τ * Real.log n)) * cosTransform g τ ^ 2) (Set.Ioi 0) := by
        refine MeasureTheory.Integrable.bdd_mul
          (c := ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2)) hg2 ?_ ?_
        · exact (continuous_const.mul (Real.continuous_cos.comp
            (continuous_id.mul continuous_const))).aestronglyMeasurable.restrict
        · filter_upwards with τ
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
          exact mul_le_of_le_one_right hc (Real.abs_cos_le_one _)
      exact hmul.congr (Filter.Eventually.of_forall fun τ => mul_comm _ _)
    · simp only [if_neg h2, mul_zero]
      exact MeasureTheory.integrable_zero _ _ _
  -- the full product ĝ²·D_x, as the finite sum of its sectors
  have hD : MeasureTheory.IntegrableOn
      (fun τ => cosTransform g τ ^ 2 * dirichletKernel x τ) (Set.Ioi 0) := by
    have hsum := MeasureTheory.integrable_finset_sum
      (μ := MeasureTheory.volume.restrict (Set.Ioi 0))
      (Finset.range (⌊x⌋₊ + 1)) (fun n _ => hterm n)
    exact hsum.congr (Filter.Eventually.of_forall fun τ => by
      simp only [dirichletKernel]
      rw [Finset.mul_sum])
  -- the split: ∫ ĝ²·m_x = ∫ ĝ²·k − 2·∫ ĝ²·D_x
  have hsplit : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * collapsedMultiplier x τ)
      = (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
        - 2 * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * dirichletKernel x τ := by
    have hpt : ∀ τ : ℝ, cosTransform g τ ^ 2 * collapsedMultiplier x τ
        = cosTransform g τ ^ 2 * archKernel τ
          - 2 * (cosTransform g τ ^ 2 * dirichletKernel x τ) := by
      intro τ
      simp only [collapsedMultiplier]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ => hpt τ,
      MeasureTheory.integral_sub hk (hD.const_mul 2),
      MeasureTheory.integral_const_mul]
  -- each sector integral evaluates by 4a: `∫ ĝ² cos(τ log n) = π·A_g(log n)`
  have heval : ∀ n ∈ Finset.range (⌊x⌋₊ + 1),
      (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2
        * (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2)
            * Real.cos (τ * Real.log n) else 0))
      = (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2)
          * (Real.pi * autocorr g (Real.log n)) else 0) := by
    intro n _
    by_cases h2 : 2 ≤ n
    · simp only [if_pos h2]
      calc (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2
            * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2)
              * Real.cos (τ * Real.log n)))
          = ∫ τ in Set.Ioi (0 : ℝ),
              (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2))
                * (cosTransform g τ ^ 2 * Real.cos (τ * Real.log n)) :=
            MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ => by ring
        _ = (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2))
              * ∫ τ in Set.Ioi (0 : ℝ),
                  cosTransform g τ ^ 2 * Real.cos (τ * Real.log n) :=
            MeasureTheory.integral_const_mul _ _
        _ = ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2)
              * (Real.pi * autocorr g (Real.log n)) := by
            congr 1
            simp only [autocorr]
            rw [autocorr_eq_spectral hx hg n h2,
              ← mul_assoc, mul_one_div_cancel hπ, one_mul]
    · simp only [if_neg h2, mul_zero, MeasureTheory.integral_zero]
  -- index alignment: `range (⌊x⌋₊+1)` + `if 2 ≤ n` vs `Icc 1 ⌊x⌋₊`, via Λ(1) = 0
  have hsubset : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.range (⌊x⌋₊ + 1) := by
    intro n hn
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.mem_Icc.mp hn).2
  -- the comb collapse: ∫ ĝ²·D_x = π·primeComb
  have hDval : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * dirichletKernel x τ)
      = Real.pi * primeComb x g := by
    calc (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * dirichletKernel x τ)
        = ∫ τ in Set.Ioi (0 : ℝ), ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
            cosTransform g τ ^ 2
              * (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2)
                  * Real.cos (τ * Real.log n) else 0) :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ => by
            simp only [dirichletKernel]
            rw [Finset.mul_sum]
      _ = ∑ n ∈ Finset.range (⌊x⌋₊ + 1), ∫ τ in Set.Ioi (0 : ℝ),
            cosTransform g τ ^ 2
              * (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2)
                  * Real.cos (τ * Real.log n) else 0) :=
          MeasureTheory.integral_finset_sum _ fun n _ => hterm n
      _ = ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
            (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2)
              * (Real.pi * autocorr g (Real.log n)) else 0) :=
          Finset.sum_congr rfl heval
      _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2)
              * (Real.pi * autocorr g (Real.log n)) else 0) := by
          refine (Finset.sum_subset hsubset fun n hn hn' => ?_).symm
          have hnm : n ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn'
          have hn0 : n = 0 := by omega
          subst hn0
          simp
      _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.pi
            * (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)
              * autocorr g (Real.log (n : ℝ))) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          by_cases h2 : 2 ≤ n
          · rw [if_pos h2]
            have hrp : (n : ℝ) ^ (-(1 : ℝ)/2) = (Real.sqrt (n : ℝ))⁻¹ := by
              rw [neg_div, Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow]
            rw [hrp, div_eq_mul_inv]
            ring
          · have h1 : n = 1 := by
              have := (Finset.mem_Icc.mp hn).1
              omega
            subst h1
            rw [if_neg h2]
            simp [ArithmeticFunction.vonMangoldt_apply_one]
      _ = Real.pi * primeComb x g := by
          simp only [primeComb]
          rw [Finset.mul_sum]
  -- assemble: `W = 2M₀² + (1/π)∫ĝ²k − 2·primeComb` against the collapsed side
  simp only [weilForm]
  rw [hsplit, hDval]
  field_simp
  ring

/-! ### The solved coordinates — pole + surplus − deficit

The confluence's own split of the diagonal form (Tom, 2026-07-04: "it
fits together — we've already solved it"). The positive part of `m_x`
is the certificate's manifest sector continuum (nonneg weights against
ĝ², nothing to prove); the negative part is ONE uncertainty cell at
every level (receipt 98: 2WT ∈ [0.72, 1.16], x = 3..200), whose one
bound state is the zero-energy pole leg (kernel:
`Oscillator`/ZeroEnergyBridge; measured alignment 0.9955 → 0.99999,
receipts 95/96), paid by the pole's own square (the rank-one payment —
pillar 3 of the Stability Theorem, "one ghost, pole-paid"). These
theorems put the socket's interior in those coordinates; the one open
joint is unchanged and un-renamed. -/

/-- **The surplus form** — the collapsed multiplier's positive part
against the window's spectral density: the certificate's manifest
sectors (weights `m_x⁺(τ) ≥ 0`, sectors `ĝ(τ)`). -/
noncomputable def surplusForm (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
    cosTransform g τ ^ 2 * max (collapsedMultiplier x τ) 0

/-- **The deficit form** — the negative part: the one measured cell the
pole must pay. -/
noncomputable def deficitForm (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
    cosTransform g τ ^ 2 * max (-(collapsedMultiplier x τ)) 0

lemma surplusForm_nonneg (x : ℝ) (g : ℝ → ℝ) : 0 ≤ surplusForm x g :=
  mul_nonneg (by positivity)
    (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun τ _ =>
      mul_nonneg (sq_nonneg _) (le_max_right _ _))

lemma deficitForm_nonneg (x : ℝ) (g : ℝ → ℝ) : 0 ≤ deficitForm x g :=
  mul_nonneg (by positivity)
    (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun τ _ =>
      mul_nonneg (sq_nonneg _) (le_max_right _ _))

/-- **The diagonal form in the solved coordinates**:
`W = 2M₀² + surplus − deficit` — 4b split at the multiplier's sign.
The surplus is the manifest-square sector continuum; the whole of
Stability is the deficit's payment. -/
theorem weilForm_eq_pole_add_surplus_sub_deficit {x : ℝ} (hx : 1 < x)
    {g : ℝ → ℝ} (hg : IsWindow x g) :
    weilForm x g = 2 * poleMoment g ^ 2 + surplusForm x g - deficitForm x g := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  -- the multiplier-side integrability, from the two standing lemmas
  have hk : MeasureTheory.IntegrableOn
      (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0) :=
    TheProof.arch_integrable x hx g hg
  have hg2 : MeasureTheory.IntegrableOn
      (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0) :=
    cosTransform_sq_integrableOn hx hg
  have hDbd : ∃ c : ℝ, ∀ τ : ℝ, |dirichletKernel x τ| ≤ c := by
    refine ⟨∑ n ∈ Finset.range (⌊x⌋₊ + 1),
      (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2)
        else 0), fun τ => ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    by_cases h2 : 2 ≤ n
    · simp only [if_pos h2]
      have hc : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2) :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      rw [abs_mul, abs_of_nonneg hc]
      exact mul_le_of_le_one_right hc (Real.abs_cos_le_one _)
    · simp [if_neg h2]
  have hD : MeasureTheory.IntegrableOn
      (fun τ => cosTransform g τ ^ 2 * dirichletKernel x τ) (Set.Ioi 0) := by
    obtain ⟨c, hc⟩ := hDbd
    have hmul : MeasureTheory.IntegrableOn
        (fun τ => dirichletKernel x τ * cosTransform g τ ^ 2) (Set.Ioi 0) := by
      refine MeasureTheory.Integrable.bdd_mul (c := c) hg2 ?_ ?_
      · refine (Continuous.aestronglyMeasurable ?_).restrict
        refine continuous_finset_sum _ fun n _ => ?_
        split_ifs
        · exact continuous_const.mul (Real.continuous_cos.comp
            (continuous_id.mul continuous_const))
        · exact continuous_const
      · filter_upwards with τ
        rw [Real.norm_eq_abs]
        exact hc τ
    exact hmul.congr (Filter.Eventually.of_forall fun τ => mul_comm _ _)
  have hm : MeasureTheory.IntegrableOn
      (fun τ => cosTransform g τ ^ 2 * collapsedMultiplier x τ) (Set.Ioi 0) := by
    refine (hk.sub (hD.const_mul 2)).congr
      (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Pi.sub_apply, collapsedMultiplier]
    ring
  -- |ĝ²·m| = ĝ²·|m|, so the abs is integrable too
  have hmabs : MeasureTheory.IntegrableOn
      (fun τ => cosTransform g τ ^ 2 * |collapsedMultiplier x τ|) (Set.Ioi 0) := by
    refine hm.abs.congr (Filter.Eventually.of_forall fun τ => ?_)
    dsimp only
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  -- pointwise: m = m⁺ − m⁻ with m⁺ = (m+|m|)/2, m⁻ = (|m|−m)/2
  have hplus : MeasureTheory.IntegrableOn
      (fun τ => cosTransform g τ ^ 2 * max (collapsedMultiplier x τ) 0)
      (Set.Ioi 0) := by
    refine ((hm.add hmabs).div_const 2).congr
      (Filter.Eventually.of_forall fun τ => ?_)
    dsimp only [Pi.add_apply]
    rw [max_def]
    split_ifs with h
    · rw [abs_of_nonpos h]; ring
    · rw [abs_of_pos (not_le.mp h)]; ring
  have hminus : MeasureTheory.IntegrableOn
      (fun τ => cosTransform g τ ^ 2 * max (-(collapsedMultiplier x τ)) 0)
      (Set.Ioi 0) := by
    refine ((hmabs.sub hm).div_const 2).congr
      (Filter.Eventually.of_forall fun τ => ?_)
    dsimp only [Pi.sub_apply]
    rw [max_def]
    split_ifs with h
    · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ collapsedMultiplier x τ)]; ring
    · rw [abs_of_neg (by linarith [not_le.mp h] :
        collapsedMultiplier x τ < 0)]; ring
  -- the split
  have hsplit : (∫ τ in Set.Ioi (0 : ℝ),
      cosTransform g τ ^ 2 * collapsedMultiplier x τ)
      = (∫ τ in Set.Ioi (0 : ℝ),
          cosTransform g τ ^ 2 * max (collapsedMultiplier x τ) 0)
        - ∫ τ in Set.Ioi (0 : ℝ),
            cosTransform g τ ^ 2 * max (-(collapsedMultiplier x τ)) 0 := by
    rw [← MeasureTheory.integral_sub hplus hminus]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    have : max (collapsedMultiplier x τ) 0 - max (-(collapsedMultiplier x τ)) 0
        = collapsedMultiplier x τ := by
      rcases le_total (collapsedMultiplier x τ) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    rw [← mul_sub, this]
  rw [weilForm_eq_diagonal_plus_pole hx hg, hsplit, surplusForm, deficitForm]
  ring

/-- **Stability in the solved coordinates** — the payment closes it:
if at every level and window the deficit is paid by the pole's square
plus the surplus, the vacuum is stable (hence RH through the one
citation). The hypothesis is pillar 3 stated on the collapsed form;
its ground: receipts 92 (the anatomy), 95/96 (one ghost, pole-aligned),
98 (one cell at every level), the kernel zero-mode bridge. -/
theorem stability_of_deficit_paid
    (h : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      deficitForm x g ≤ 2 * poleMoment g ^ 2 + surplusForm x g) :
    StabilityHypothesis := by
  intro x hx g hg
  rw [weilForm_eq_pole_add_surplus_sub_deficit hx hg]
  linarith [h x hx g hg]

/-- **Socket 5 (the payment — the FG-shape statement on the level axis;
statement fixed by 168e + receipts 161/114/165b):** past a threshold
level, the mirror-paid margin is nonnegative — the B-side capstone,
with the balance constant `2 + γ − ln 4π > 0` as the defined limit the
margin approaches (BalanceLimit.balance_constant, kernel). Together
with the A-side (`farPiece_nonneg`, proved) and the collapse (4b), this
closes `nearBlock`-free Stability through `stability_of_pieces`'s
diagonal refinement. -/
theorem mirror_margin_eventually_nonneg :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ hx : 1 < Real.exp L,
      0 ≤ 2 * poleMoment (Payment.mirrorMode (Real.exp L) hx) ^ 2
        + (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
            cosTransform (Payment.mirrorMode (Real.exp L) hx) τ ^ 2
              * collapsedMultiplier (Real.exp L) τ := by
  sorry

end RiemannHypothesis.Collapse
