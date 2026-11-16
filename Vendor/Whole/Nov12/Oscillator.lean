-- VENDORED from intake/raw/plans_2026-11-12/p2_theta/Oscillator.lean@e1886351 (whole file, sealed as it is; source sha256 6a09cffeb7233056d6ef1bf2d77fbeb25667c5b5c420c231dc167f31a98cccc5): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Definitions.Def_RH_Thesis_Zeros

/-!
# The mirror oscillator — sockets 1 & 2 of the certificate assembly

Bench-fixed shapes (168a/168a′, sealed 2026-07-04): pairing = plain L²;
grading = PARITY (the window twin of Fischer's `Pk → Pk±2`); ladder
`A = ∂w − ½tanh(w/2)` mapping even → odd with adjoint
`A† = −∂w − ½tanh(w/2)` (machine zero across the grading); ground state
= the mirror mode `cosh(w/2)` (Payment's carrier — the paid line); and
the EXACT Casimir factorization

    A†A = −∂²w + ¼,   spectral symbol τ² + ¼ = s(1−s) on Re s = ½,

from the identity `th² + th′ = ¼` (no numerics). Positivity of the
critical-line quadratic becomes the manifest square `‖Af‖²` with kernel
exactly the paid line.
-/

namespace RH.Thesis.Oscillator

open MeasureTheory

/-- The superpotential: `th w = ½·tanh(w/2)` — the mirror mode's
logarithmic derivative. -/
noncomputable def th (w : ℝ) : ℝ := Real.tanh (w / 2) / 2

/-- The annihilator `A = ∂w − th·` (even → odd). -/
noncomputable def annA (f : ℝ → ℝ) (w : ℝ) : ℝ := deriv f w - th w * f w

/-- The creator `A† = −∂w − th·` (odd → even). -/
noncomputable def creA (f : ℝ → ℝ) (w : ℝ) : ℝ := -deriv f w - th w * f w

/-- **The ground-state identity (socket 2)**: the mirror mode's
derivative equals `th` times itself — `A` kills `cosh(w/2)` pointwise. -/
lemma annA_mirror (w : ℝ) : annA (fun w => Real.cosh (w / 2)) w = 0 := by
  unfold annA th
  have hh : HasDerivAt (fun w : ℝ => w / 2) (1 / 2 : ℝ) w := by
    simpa using (hasDerivAt_id w).div_const 2
  have hd : HasDerivAt (fun w : ℝ => Real.cosh (w / 2)) (Real.sinh (w / 2) * (1 / 2)) w :=
    HasDerivAt.cosh hh
  rw [hd.deriv, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos (w / 2)).ne']
  ring

/-- The superpotential's derivative in closed form: `th′ = ¼ − th²`
(the Riccati form of the quarter identity). -/
lemma hasDerivAt_th (w : ℝ) : HasDerivAt th (1 / 4 - th w ^ 2) w := by
  have hcosh : Real.cosh (w / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hh : HasDerivAt (fun w : ℝ => w / 2) (1 / 2 : ℝ) w := by
    simpa using (hasDerivAt_id w).div_const 2
  have hs : HasDerivAt (fun w : ℝ => Real.sinh (w / 2)) (Real.cosh (w / 2) * (1 / 2)) w :=
    HasDerivAt.sinh hh
  have hc : HasDerivAt (fun w : ℝ => Real.cosh (w / 2)) (Real.sinh (w / 2) * (1 / 2)) w :=
    HasDerivAt.cosh hh
  have htanh : HasDerivAt (fun w : ℝ => Real.tanh (w / 2))
      ((Real.cosh (w / 2) * (1 / 2) * Real.cosh (w / 2) -
        Real.sinh (w / 2) * (Real.sinh (w / 2) * (1 / 2))) / Real.cosh (w / 2) ^ 2) w := by
    have heq : (fun w : ℝ => Real.tanh (w / 2))
        = fun w : ℝ => Real.sinh (w / 2) / Real.cosh (w / 2) := by
      funext v; rw [Real.tanh_eq_sinh_div_cosh]
    rw [heq]
    exact hs.div hc hcosh
  have hth := htanh.div_const 2
  have hval :
      ((Real.cosh (w / 2) * (1 / 2) * Real.cosh (w / 2) -
        Real.sinh (w / 2) * (Real.sinh (w / 2) * (1 / 2))) / Real.cosh (w / 2) ^ 2) / 2
        = 1 / 4 - th w ^ 2 := by
    unfold th
    rw [Real.tanh_eq_sinh_div_cosh]
    have hpyth := Real.cosh_sq_sub_sinh_sq (w / 2)
    field_simp
    nlinarith [hpyth, Real.cosh_pos (w / 2)]
  rw [hval] at hth
  unfold th
  exact hth

/-- **The quarter identity (the Casimir's heart)**: `th² + th′ = ¼`
exactly — `tanh² + sech² = 1` in disguise. -/
lemma th_sq_add_deriv (w : ℝ) : th w ^ 2 + deriv th w = 1 / 4 := by
  rw [(hasDerivAt_th w).deriv]
  ring

/-- **The Casimir factorization (socket 1's landing)**: on twice
differentiable `f`, `A†(A f) = −f″ + ¼·f` pointwise — from the Riccati
form of the quarter identity and the product rule. -/
lemma creA_annA (f : ℝ → ℝ) (hf1 : Differentiable ℝ f)
    (hf2 : Differentiable ℝ (deriv f)) (w : ℝ) :
    creA (annA f) w = -(deriv (deriv f)) w + (1 / 4) * f w := by
  unfold creA annA
  have hprod : HasDerivAt (fun v => th v * f v)
      ((1 / 4 - th w ^ 2) * f w + th w * deriv f w) w :=
    (hasDerivAt_th w).mul (hf1 w).hasDerivAt
  have hsub : HasDerivAt (fun v => deriv f v - th v * f v)
      (deriv (deriv f) w - ((1 / 4 - th w ^ 2) * f w + th w * deriv f w)) w :=
    (hf2 w).hasDerivAt.sub hprod
  rw [hsub.deriv]
  ring

/-- Continuity of the superpotential. -/
lemma th_continuous : Continuous th := by
  have h : Differentiable ℝ th := fun w => (hasDerivAt_th w).differentiableAt
  exact h.continuous

/-- **Adjointness across the parity grading (socket 1)**: the `th`-terms
cancel pointwise into `(fg)′`, whose integral vanishes —
`⟨Af, g⟩ = ⟨f, A†g⟩` under plain L². -/
lemma annA_adjoint (f g : ℝ → ℝ)
    (hf1 : Differentiable ℝ f) (hg1 : Differentiable ℝ g)
    (hfd : Continuous (deriv f)) (hgd : Continuous (deriv g))
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    ∫ w : ℝ, annA f w * g w = ∫ w : ℝ, f w * creA g w := by
  have hfg_deriv : ∀ w : ℝ, HasDerivAt (fun v => f v * g v)
      (deriv f w * g w + f w * deriv g w) w :=
    fun w => (hf1 w).hasDerivAt.mul (hg1 w).hasDerivAt
  have hint_d : MeasureTheory.Integrable (fun w => deriv f w * g w + f w * deriv g w) := by
    have h1 : Continuous fun w => deriv f w * g w + f w * deriv g w :=
      (hfd.mul hg1.continuous).add (hf1.continuous.mul hgd)
    have hsupp : HasCompactSupport fun w => deriv f w * g w + f w * deriv g w :=
      (hgc.mul_left).add (hfc.mul_right)
    exact h1.integrable_of_hasCompactSupport hsupp
  have hint_fg : MeasureTheory.Integrable (fun w => f w * g w) :=
    (hf1.continuous.mul hg1.continuous).integrable_of_hasCompactSupport (hfc.mul_right)
  have hzero : ∫ w : ℝ, (deriv f w * g w + f w * deriv g w) = 0 :=
    MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hfg_deriv hint_d hint_fg
  have hAcont : Continuous (annA f) := by
    unfold annA
    exact hfd.sub (th_continuous.mul hf1.continuous)
  have hCcont : Continuous (creA g) := by
    unfold creA
    exact (hgd.neg).sub (th_continuous.mul hg1.continuous)
  have hintA : MeasureTheory.Integrable (fun w => annA f w * g w) :=
    (hAcont.mul hg1.continuous).integrable_of_hasCompactSupport (hgc.mul_left)
  have hintB : MeasureTheory.Integrable (fun w => f w * creA g w) :=
    (hf1.continuous.mul hCcont).integrable_of_hasCompactSupport (hfc.mul_right)
  calc ∫ w : ℝ, annA f w * g w
      = ∫ w : ℝ, ((deriv f w * g w + f w * deriv g w) + f w * creA g w) := by
        congr 1
        funext w
        unfold annA creA
        ring
    _ = (∫ w : ℝ, (deriv f w * g w + f w * deriv g w)) + ∫ w : ℝ, f w * creA g w :=
        MeasureTheory.integral_add hint_d hintB
    _ = ∫ w : ℝ, f w * creA g w := by
        rw [hzero, zero_add]

/-- The companion adjunction: `⟨A†h, f⟩ = ⟨h, Af⟩` — same cancellation,
opposite sign: the terms collapse to `−(hf)′`. -/
lemma creA_adjoint (h f : ℝ → ℝ)
    (hh1 : Differentiable ℝ h) (hf1 : Differentiable ℝ f)
    (hhd : Continuous (deriv h)) (hfd : Continuous (deriv f))
    (hhc : HasCompactSupport h) (hfc : HasCompactSupport f) :
    ∫ w : ℝ, creA h w * f w = ∫ w : ℝ, h w * annA f w := by
  have hfg_deriv : ∀ w : ℝ, HasDerivAt (fun v => h v * f v)
      (deriv h w * f w + h w * deriv f w) w :=
    fun w => (hh1 w).hasDerivAt.mul (hf1 w).hasDerivAt
  have hint_d : MeasureTheory.Integrable (fun w => deriv h w * f w + h w * deriv f w) := by
    have h1 : Continuous fun w => deriv h w * f w + h w * deriv f w :=
      (hhd.mul hf1.continuous).add (hh1.continuous.mul hfd)
    have hsupp : HasCompactSupport fun w => deriv h w * f w + h w * deriv f w :=
      (hfc.mul_left).add (hhc.mul_right)
    exact h1.integrable_of_hasCompactSupport hsupp
  have hint_hf : MeasureTheory.Integrable (fun w => h w * f w) :=
    (hh1.continuous.mul hf1.continuous).integrable_of_hasCompactSupport (hhc.mul_right)
  have hzero : ∫ w : ℝ, (deriv h w * f w + h w * deriv f w) = 0 :=
    MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hfg_deriv hint_d hint_hf
  have hCcont : Continuous (creA h) := by
    unfold creA
    exact (hhd.neg).sub (th_continuous.mul hh1.continuous)
  have hAcont : Continuous (annA f) := by
    unfold annA
    exact hfd.sub (th_continuous.mul hf1.continuous)
  have hintA : MeasureTheory.Integrable (fun w => creA h w * f w) :=
    (hCcont.mul hf1.continuous).integrable_of_hasCompactSupport (hfc.mul_left)
  have hintB : MeasureTheory.Integrable (fun w => h w * annA f w) :=
    (hh1.continuous.mul hAcont).integrable_of_hasCompactSupport (hhc.mul_right)
  calc ∫ w : ℝ, creA h w * f w
      = ∫ w : ℝ, (-(deriv h w * f w + h w * deriv f w) + h w * annA f w) := by
        congr 1
        funext w
        unfold creA annA
        ring
    _ = (∫ w : ℝ, -(deriv h w * f w + h w * deriv f w)) + ∫ w : ℝ, h w * annA f w :=
        MeasureTheory.integral_add hint_d.neg hintB
    _ = ∫ w : ℝ, h w * annA f w := by
        rw [MeasureTheory.integral_neg, hzero, neg_zero, zero_add]

/-- **The factorized positivity (the certificate's arch frame)**: the
critical-line quadratic form is a manifest square —
`∫ (−f″ + ¼f)·f = ∫ (Af)² ≥ 0`. -/
lemma casimir_nonneg (f : ℝ → ℝ)
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f))
    (hfd2 : Continuous (deriv (deriv f))) (hfc : HasCompactSupport f) :
    0 ≤ ∫ w : ℝ, (-(deriv (deriv f)) w + (1 / 4) * f w) * f w := by
  have hthd : Differentiable ℝ th := fun w => (hasDerivAt_th w).differentiableAt
  have hAf1 : Differentiable ℝ (annA f) := by
    unfold annA
    exact hf2.sub (hthd.mul hf1)
  have hAfc : HasCompactSupport (annA f) := by
    unfold annA
    exact (hfc.deriv).sub (hfc.mul_left)
  have hAfd : Continuous (deriv (annA f)) := by
    have hAd : deriv (annA f) = fun w =>
        deriv (deriv f) w - ((1 / 4 - th w ^ 2) * f w + th w * deriv f w) := by
      funext w
      have hprod : HasDerivAt (fun v => th v * f v)
          ((1 / 4 - th w ^ 2) * f w + th w * deriv f w) w :=
        (hasDerivAt_th w).mul (hf1 w).hasDerivAt
      exact ((hf2 w).hasDerivAt.sub hprod).deriv
    rw [hAd]
    exact hfd2.sub
      (((continuous_const.sub (th_continuous.pow 2)).mul hf1.continuous).add
        (th_continuous.mul hf2.continuous))
  have hpoint : (fun w : ℝ => (-(deriv (deriv f)) w + (1 / 4) * f w) * f w)
      = fun w : ℝ => creA (annA f) w * f w := by
    funext w
    rw [creA_annA f hf1 hf2 w]
  rw [hpoint,
    creA_adjoint (annA f) f hAf1 hf1 hAfd hf2.continuous hAfc hfc]
  exact MeasureTheory.integral_nonneg fun w => mul_self_nonneg _

end RH.Thesis.Oscillator
