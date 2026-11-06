/-
# PairGramExpansion — the window class is a subspace and W expands quadratically

The two named bricks of `PairGram.pair_cauchy_schwarz` (ledger
2026-07-11, driven by the main session): `hclosed` (windows are closed
under linear combination) and `hexp` (the quadratic expansion of
`weilForm` along a pencil g₁ + t·g₂), from the bilinearity of the
three ingredients — poleMoment and cosTransform are integrals of
g-linear integrands; autocorr is an integral of a g-bilinear
integrand; primeComb is a finite sum of autocorr values. Integrability
throughout from smooth + compactly-supported (the `IsWindow` fields,
via `Continuous.integrable_of_hasCompactSupport`).
Background lane: no root-socket claim.
-/
import RiemannHypothesis.PairGram
import RiemannHypothesis.ArchIntegrability

namespace RiemannHypothesis.PairGramExpansion

open MeasureTheory
open scoped ArithmeticFunction

/-! ## Stage 1 — window structure: compact support, integrability, closure -/

/-- A window has compact support (as `HasCompactSupport`). -/
theorem isWindow_hasCompactSupport {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    HasCompactSupport g := by
  refine HasCompactSupport.intro
    (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2)) ?_
  intro w hw
  apply hg.support
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
  rcases hw with h | h
  · calc Real.log x / 2 < -w := by linarith
      _ ≤ |w| := neg_le_abs w
  · exact lt_of_lt_of_le h (le_abs_self w)

/-- A window times any continuous function is integrable. -/
theorem isWindow_integrable_mul {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Integrable (fun w => g w * φ w) := by
  have hc : Continuous fun w => g w * φ w := hg.smooth.continuous.mul hφ
  have hs : HasCompactSupport fun w => g w * φ w :=
    (isWindow_hasCompactSupport hg).mul_right
  exact hc.integrable_of_hasCompactSupport hs

/-- **Window closure**: the window class at level `x` is closed under
the pencil `g₁ + t·g₂`. -/
theorem isWindow_pencil {x : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂) (t : ℝ) :
    IsWindow x (fun w => g₁ w + t * g₂ w) where
  smooth := h₁.smooth.add (contDiff_const.mul h₂.smooth)
  even := fun w => by simp [h₁.even w, h₂.even w]
  support := fun w hw => by simp [h₁.support w hw, h₂.support w hw]

/-! ## Stage 2 — linearity of the two linear legs -/

theorem poleMoment_pencil {x : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂) (t : ℝ) :
    poleMoment (fun w => g₁ w + t * g₂ w)
      = poleMoment g₁ + t * poleMoment g₂ := by
  unfold poleMoment
  have i₁ := isWindow_integrable_mul h₁ (fun w => Real.exp (-w / 2))
    (by continuity)
  have i₂ := isWindow_integrable_mul h₂ (fun w => Real.exp (-w / 2))
    (by continuity)
  rw [show (fun w => (g₁ w + t * g₂ w) * Real.exp (-w / 2))
      = fun w => g₁ w * Real.exp (-w / 2) + t * (g₂ w * Real.exp (-w / 2))
    from funext fun w => by ring]
  rw [integral_add i₁ (i₂.const_mul t), integral_const_mul]

theorem cosTransform_pencil {x : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂) (t τ : ℝ) :
    cosTransform (fun w => g₁ w + t * g₂ w) τ
      = cosTransform g₁ τ + t * cosTransform g₂ τ := by
  unfold cosTransform
  have i₁ := isWindow_integrable_mul h₁ (fun w => Real.cos (τ * w))
    (by continuity)
  have i₂ := isWindow_integrable_mul h₂ (fun w => Real.cos (τ * w))
    (by continuity)
  rw [show (fun w => (g₁ w + t * g₂ w) * Real.cos (τ * w))
      = fun w => g₁ w * Real.cos (τ * w) + t * (g₂ w * Real.cos (τ * w))
    from funext fun w => by ring]
  rw [integral_add i₁ (i₂.const_mul t), integral_const_mul]

/-! ## Stage 3 — the bilinear legs: cross-correlation and autocorr expansion -/

/-- The symmetrized cross-correlation of two windows. -/
noncomputable def crossCorr (g₁ g₂ : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ w, (g₁ w * g₂ (w + u) + g₂ w * g₁ (w + u)) / 2

theorem isWindow_integrable_shift_mul {x : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂) (u : ℝ) :
    Integrable (fun w => g₁ w * g₂ (w + u)) := by
  have hc : Continuous fun w => g₁ w * g₂ (w + u) :=
    h₁.smooth.continuous.mul (h₂.smooth.continuous.comp
      (by continuity : Continuous fun w : ℝ => w + u))
  have hs : HasCompactSupport fun w => g₁ w * g₂ (w + u) :=
    (isWindow_hasCompactSupport h₁).mul_right
  exact hc.integrable_of_hasCompactSupport hs

theorem autocorr_pencil {x : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂) (t u : ℝ) :
    autocorr (fun w => g₁ w + t * g₂ w) u
      = autocorr g₁ u + t * (2 * crossCorr g₁ g₂ u) + t ^ 2 * autocorr g₂ u := by
  unfold autocorr crossCorr
  have i₁₁ := isWindow_integrable_shift_mul h₁ h₁ u
  have i₁₂ := isWindow_integrable_shift_mul h₁ h₂ u
  have i₂₁ := isWindow_integrable_shift_mul h₂ h₁ u
  have i₂₂ := isWindow_integrable_shift_mul h₂ h₂ u
  rw [show (fun w => (g₁ w + t * g₂ w) * (g₁ (w + u) + t * g₂ (w + u)))
      = fun w => g₁ w * g₁ (w + u)
          + t * (g₁ w * g₂ (w + u) + g₂ w * g₁ (w + u))
          + t ^ 2 * (g₂ w * g₂ (w + u))
    from funext fun w => by ring]
  have hY : Integrable (fun w => t * (g₁ w * g₂ (w + u) + g₂ w * g₁ (w + u))) :=
    (i₁₂.add i₂₁).const_mul t
  have hXY : Integrable (fun w => g₁ w * g₁ (w + u)
      + t * (g₁ w * g₂ (w + u) + g₂ w * g₁ (w + u))) := i₁₁.add hY
  have hZ : Integrable (fun w => t ^ 2 * (g₂ w * g₂ (w + u))) :=
    i₂₂.const_mul (t ^ 2)
  have hhalf : (∫ w, (g₁ w * g₂ (w + u) + g₂ w * g₁ (w + u)) / 2)
      = (1 / 2) * ((∫ w, g₁ w * g₂ (w + u)) + ∫ w, g₂ w * g₁ (w + u)) := by
    rw [← integral_add i₁₂ i₂₁, ← integral_const_mul]
    congr 1; funext w; ring
  rw [integral_add hXY hZ, integral_add i₁₁ hY, integral_const_mul,
    integral_const_mul, integral_add i₁₂ i₂₁, hhalf]
  ring

theorem primeComb_pencil {x' x : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂) (t : ℝ) :
    primeComb x' (fun w => g₁ w + t * g₂ w)
      = primeComb x' g₁
        + t * (2 * ∑ n ∈ Finset.Icc 1 ⌊x'⌋₊,
            Λ n / Real.sqrt (n : ℝ) * crossCorr g₁ g₂ (Real.log (n : ℝ)))
        + t ^ 2 * primeComb x' g₂ := by
  unfold primeComb
  have hsum : ∀ n ∈ Finset.Icc 1 ⌊x'⌋₊,
      Λ n / Real.sqrt (n : ℝ)
          * autocorr (fun w => g₁ w + t * g₂ w) (Real.log (n : ℝ))
        = Λ n / Real.sqrt (n : ℝ) * autocorr g₁ (Real.log (n : ℝ))
          + t * (2 * (Λ n / Real.sqrt (n : ℝ)
              * crossCorr g₁ g₂ (Real.log (n : ℝ))))
          + t ^ 2 * (Λ n / Real.sqrt (n : ℝ)
              * autocorr g₂ (Real.log (n : ℝ))) := by
    intro n _
    rw [autocorr_pencil h₁ h₂ t (Real.log (n : ℝ))]; ring
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]

/-! ## Stage 4 — the arch leg, the full expansion, the unconditional Cauchy–Schwarz -/

/-- Cross-term integrability on the arch side, by AM–GM domination
against the two diagonal integrabilities (`arch_integrable`). -/
theorem arch_cross_integrable (x : ℝ) (hx : 1 < x) {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂) :
    IntegrableOn
      (fun τ => cosTransform g₁ τ * cosTransform g₂ τ * archKernel τ)
      (Set.Ioi 0) := by
  have i₁ := (TheProof.arch_integrable x hx g₁ h₁).abs
  have i₂ := (TheProof.arch_integrable x hx g₂ h₂).abs
  have hcont : Continuous
      (fun τ => cosTransform g₁ τ * cosTransform g₂ τ * archKernel τ) :=
    ((TheProof.cosTransform_continuous x hx g₁ h₁).mul
      (TheProof.cosTransform_continuous x hx g₂ h₂)).mul
      ArchKernel.archKernel_continuous
  refine Integrable.mono' ((i₁.add i₂).const_mul (1 / 2))
    hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun τ => ?_
  have habs : |cosTransform g₁ τ * cosTransform g₂ τ * archKernel τ|
      = |cosTransform g₁ τ| * |cosTransform g₂ τ| * |archKernel τ| := by
    rw [abs_mul, abs_mul]
  have h1 : |cosTransform g₁ τ ^ 2 * archKernel τ|
      = |cosTransform g₁ τ| ^ 2 * |archKernel τ| := by
    rw [abs_mul, abs_pow]
  have h2 : |cosTransform g₂ τ ^ 2 * archKernel τ|
      = |cosTransform g₂ τ| ^ 2 * |archKernel τ| := by
    rw [abs_mul, abs_pow]
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [habs, h1, h2]
  nlinarith [sq_nonneg (|cosTransform g₁ τ| - |cosTransform g₂ τ|),
    abs_nonneg (archKernel τ), abs_nonneg (cosTransform g₁ τ),
    abs_nonneg (cosTransform g₂ τ),
    mul_nonneg (abs_nonneg (cosTransform g₁ τ)) (abs_nonneg (cosTransform g₂ τ))]

/-- The arch leg's pencil expansion. -/
theorem archLeg_pencil (x : ℝ) (hx : 1 < x) {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂) (t : ℝ) :
    (∫ τ in Set.Ioi (0 : ℝ),
        cosTransform (fun w => g₁ w + t * g₂ w) τ ^ 2 * archKernel τ)
      = (∫ τ in Set.Ioi (0 : ℝ), cosTransform g₁ τ ^ 2 * archKernel τ)
        + t * (2 * ∫ τ in Set.Ioi (0 : ℝ),
            cosTransform g₁ τ * cosTransform g₂ τ * archKernel τ)
        + t ^ 2 * (∫ τ in Set.Ioi (0 : ℝ),
            cosTransform g₂ τ ^ 2 * archKernel τ) := by
  have i₁ := TheProof.arch_integrable x hx g₁ h₁
  have i₂ := TheProof.arch_integrable x hx g₂ h₂
  have ic := arch_cross_integrable x hx h₁ h₂
  have hY : IntegrableOn (fun τ => t * (2 * (cosTransform g₁ τ
      * cosTransform g₂ τ * archKernel τ))) (Set.Ioi 0) :=
    (ic.const_mul 2).const_mul t
  have hXY : IntegrableOn (fun τ => cosTransform g₁ τ ^ 2 * archKernel τ
      + t * (2 * (cosTransform g₁ τ * cosTransform g₂ τ * archKernel τ)))
      (Set.Ioi 0) := i₁.add hY
  have hZ : IntegrableOn
      (fun τ => t ^ 2 * (cosTransform g₂ τ ^ 2 * archKernel τ))
      (Set.Ioi 0) := i₂.const_mul (t ^ 2)
  rw [show (fun τ => cosTransform (fun w => g₁ w + t * g₂ w) τ ^ 2
        * archKernel τ)
      = fun τ => cosTransform g₁ τ ^ 2 * archKernel τ
          + t * (2 * (cosTransform g₁ τ * cosTransform g₂ τ * archKernel τ))
          + t ^ 2 * (cosTransform g₂ τ ^ 2 * archKernel τ)
    from funext fun τ => by rw [cosTransform_pencil h₁ h₂ t τ]; ring]
  rw [integral_add hXY hZ, integral_add i₁ hY, integral_const_mul,
    integral_const_mul, integral_const_mul]

/-- **The full quadratic expansion of the Weil form along a pencil**,
in the shape `pair_cauchy_schwarz` consumes. -/
theorem weilForm_pencil (x : ℝ) (hx : 1 < x) {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂) (t : ℝ) :
    weilForm x (fun w => g₁ w + t * g₂ w)
      = weilForm x g₂ * t ^ 2
        + 2 * PairGram.weilFormBilinear x g₁ g₂ * t + weilForm x g₁ := by
  have key : ∀ s : ℝ, weilForm x (fun w => g₁ w + s * g₂ w)
      = weilForm x g₁
        + s * (2 * (2 * poleMoment g₁ * poleMoment g₂
            + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ),
                cosTransform g₁ τ * cosTransform g₂ τ * archKernel τ)
            - 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
                Λ n / Real.sqrt (n : ℝ)
                  * crossCorr g₁ g₂ (Real.log (n : ℝ))))
        + s ^ 2 * weilForm x g₂ := by
    intro s
    unfold weilForm
    rw [poleMoment_pencil h₁ h₂ s, archLeg_pencil x hx h₁ h₂ s,
      primeComb_pencil (x' := x) h₁ h₂ s]
    ring
  have hB : PairGram.weilFormBilinear x g₁ g₂
      = 2 * poleMoment g₁ * poleMoment g₂
        + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ),
            cosTransform g₁ τ * cosTransform g₂ τ * archKernel τ)
        - 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            Λ n / Real.sqrt (n : ℝ) * crossCorr g₁ g₂ (Real.log (n : ℝ)) := by
    unfold PairGram.weilFormBilinear
    have h1 : (fun w => g₁ w + g₂ w) = fun w => g₁ w + 1 * g₂ w := by
      funext w; ring
    rw [h1, key 1]
    ring
  rw [key t, hB]
  ring

/-- **Cauchy–Schwarz for the Weil form, UNCONDITIONAL** — both bricks
discharged: Stability forces the 2×2 minor inequality for every pair
of windows. Contrapositive: the pair-Gram knife. -/
theorem pair_cauchy_schwarz (x : ℝ) (hx : 1 < x)
    (hstab : StabilityHypothesis) {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂) :
    PairGram.weilFormBilinear x g₁ g₂ ^ 2
      ≤ weilForm x g₁ * weilForm x g₂ :=
  PairGram.pair_cauchy_schwarz x hx hstab g₁ g₂
    (weilForm_pencil x hx h₁ h₂) (fun t => isWindow_pencil h₁ h₂ t)

end RiemannHypothesis.PairGramExpansion
