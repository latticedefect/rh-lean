-- GENERATED from intake/raw/plans_2026-10-31/connes_consani/Prolate.lean@fec890b (namespace RH.Thesis.CC.Prolate) :: RH.Thesis.CC.Prolate.fourier_prolateOp
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Prolate.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Prolate = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_CC_Prolate_fourier_prolateOp.solution`;
-- 5 inline helper(s) kept `private` in their source namespaces: ['fourier_eq_int', 'integrable', 'mulx', 'deriv_fourier_cs', 'contDiff_fourier'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_CC_Prolate_contDiff_cexp_mul', 'RH_Thesis_CC_Prolate_prolateOp_cexp', 'RH_Thesis_CC_Prolate_prolateOp_expand', 'RH_Thesis_CC_Prolate_prolateOp_sym']; bundles: ['Def_RH_Thesis_CC_Prolate'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit16.json (gen.py --units unit16).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_CC_Prolate
import Theorems.Thm_RH_Thesis_CC_Prolate_contDiff_cexp_mul
import Theorems.Thm_RH_Thesis_CC_Prolate_prolateOp_cexp
import Theorems.Thm_RH_Thesis_CC_Prolate_prolateOp_expand
import Theorems.Thm_RH_Thesis_CC_Prolate_prolateOp_sym
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Notation
import Mathlib.Order.TypeTags
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

section

/-!

`W_λ f = −((λ² − x²) f')' + (2πλx)² f` on smooth functions of the additive line, with the Fourier
transform `𝓕 f(y) = ∫ f(x) e^{−2πixy} dx` (Mathlib's).

Proved here (direct computation, no spectral theory):
* `prolateOp_expand`            `W f = (x² − λ²) f'' + 2x f' + (2πλx)² f`
* `kernel_miracle`              `W_x e^{−2πixy} = W_y e^{−2πixy}`   (the Slepian miracle at the level of the kernel)
* `prolateOp_sym_interval`      `∫_{−λ}^{λ} (W f) g = ∫_{−λ}^{λ} f (W g)` for **all** `C²` `f, g`
                                (no boundary condition: this is the commutation of `W` with the time-limiting `P_λ`)
* `prolateOp_sym`               `∫ (W f) g = ∫ f (W g)` for `C^∞` `f` with compact support
* `fourier_prolateOp`           `𝓕 (W f) = W (𝓕 f)` for `C^∞` compactly supported `f`  (commutation with `𝔽`,
                                hence with the band-limiting `P̂_λ = 𝔽 P_λ 𝔽⁻¹`).
-/

open MeasureTheory Real Complex

namespace RH.Thesis.CC.Prolate

section fourier

open scoped FourierTransform

private lemma fourier_eq_int (φ : ℝ → ℂ) (y : ℝ) :
    𝓕 φ y = ∫ x : ℝ, cexp ((-(2 * π * I * y)) * (x : ℂ)) * φ x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1; funext x
  rw [smul_eq_mul]; congr 2; push_cast; ring

private lemma CS.integrable {φ : ℝ → ℂ} (h : CS φ) : Integrable φ :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.supp

private lemma CS.mulx {φ : ℝ → ℂ} (h : CS φ) (c : ℂ) : CS (fun x : ℝ => (c * (x : ℂ)) * φ x) :=
  ⟨(contDiff_const.mul Complex.ofRealCLM.contDiff).mul h.smooth, h.supp.mul_left⟩

private lemma deriv_fourier_cs {φ : ℝ → ℂ} (h : CS φ) :
    deriv (𝓕 φ) = 𝓕 (fun x : ℝ => (-(2 * π * I) * (x : ℂ)) * φ x) := by
  have h1 : Integrable φ := h.integrable
  have h2 : Integrable (fun x : ℝ => (x : ℝ) • φ x) := by
    have := (h.mulx 1).integrable
    simpa [Complex.real_smul] using this
  have := Real.deriv_fourier h1 h2
  rw [this]
  congr 1; funext x
  simp only [smul_eq_mul, Complex.real_smul]
  ring_nf

private lemma CS.contDiff_fourier {φ : ℝ → ℂ} (h : CS φ) : ContDiff ℝ (⊤ : ℕ∞) (𝓕 φ) := by
  apply Real.contDiff_fourier
  intro n _
  have hc : Continuous (fun v : ℝ => ‖v‖ ^ n * ‖φ v‖) := by
    have := h.smooth.continuous
    fun_prop
  apply hc.integrable_of_hasCompactSupport
  exact (h.supp.norm).mul_left

/-- **Slepian: `W_λ` commutes with the Fourier transform**, for smooth compactly supported `f`:
`𝓕 (W f) = W (𝓕 f)`.  (Hence it commutes with `P̂_λ = 𝔽 P_λ 𝔽⁻¹` on these functions, given `prolateOp_sym_interval`.) -/
theorem _root_.P2MW.S_RH_Thesis_CC_Prolate_fourier_prolateOp.solution (l : ℝ) {f : ℝ → ℂ} (hf : CS f) (y : ℝ) :
    𝓕 (prolateOp l f) y = prolateOp l (𝓕 f) y := by
  set ek : ℝ → ℂ := fun x => cexp ((-(2 * π * I * y)) * (x : ℂ)) with hek
  have hekS : ContDiff ℝ (⊤ : ℕ∞) ek := RH.Thesis.CC.Prolate.contDiff_cexp_mul _
  -- left side
  have hL : 𝓕 (prolateOp l f) y = ∫ x, f x * prolateOp l ek x := by
    rw [fourier_eq_int, ← RH.Thesis.CC.Prolate.prolateOp_sym l hf.smooth hf.supp hekS]
    congr 1; funext x; simp only [hek]; ring
  -- right side
  have h1 : CS (fun x : ℝ => (-(2 * π * I) * (x : ℂ)) * f x) := hf.mulx _
  have h2 : CS (fun x : ℝ => (-(2 * π * I) * (x : ℂ)) * ((-(2 * π * I) * (x : ℂ)) * f x)) := h1.mulx _
  have hF1 : deriv (𝓕 f) = 𝓕 (fun x : ℝ => (-(2 * π * I) * (x : ℂ)) * f x) := deriv_fourier_cs hf
  have hF2 : deriv (deriv (𝓕 f)) = 𝓕 (fun x : ℝ => (-(2 * π * I) * (x : ℂ)) * ((-(2 * π * I) * (x : ℂ)) * f x)) := by
    rw [hF1]; exact deriv_fourier_cs h1
  rw [RH.Thesis.CC.Prolate.prolateOp_expand l hf.contDiff_fourier, hF2, hF1, fourier_eq_int (fun x : ℝ => (-(2 * π * I) * (x : ℂ)) * ((-(2 * π * I) * (x : ℂ)) * f x)),
    fourier_eq_int (fun x : ℝ => (-(2 * π * I) * (x : ℂ)) * f x), fourier_eq_int f, hL]
  have i0 : Integrable (fun x : ℝ => ek x * f x) := by
    have : Continuous (fun x : ℝ => ek x * f x) := hekS.continuous.mul hf.smooth.continuous
    exact this.integrable_of_hasCompactSupport hf.supp.mul_left
  have i1 : Integrable (fun x : ℝ => ek x * ((-(2 * π * I) * (x : ℂ)) * f x)) := by
    have : Continuous (fun x : ℝ => ek x * ((-(2 * π * I) * (x : ℂ)) * f x)) := hekS.continuous.mul h1.smooth.continuous
    exact this.integrable_of_hasCompactSupport h1.supp.mul_left
  have i2 : Integrable (fun x : ℝ => ek x * ((-(2 * π * I) * (x : ℂ)) * ((-(2 * π * I) * (x : ℂ)) * f x))) := by
    have : Continuous (fun x : ℝ => ek x * ((-(2 * π * I) * (x : ℂ)) * ((-(2 * π * I) * (x : ℂ)) * f x))) :=
      hekS.continuous.mul h2.smooth.continuous
    exact this.integrable_of_hasCompactSupport h2.supp.mul_left
  have hint : ∫ x, f x * prolateOp l ek x
      = ∫ x, ((((y ^ 2 - l ^ 2 : ℝ)) : ℂ) * (ek x * ((-(2 * π * I) * (x : ℂ)) * ((-(2 * π * I) * (x : ℂ)) * f x)))
          + ((2 * y : ℝ) : ℂ) * (ek x * ((-(2 * π * I) * (x : ℂ)) * f x)))
          + (((2 * π * l * y) ^ 2 : ℝ) : ℂ) * (ek x * f x) := by
    congr 1; funext x
    simp only [hek, RH.Thesis.CC.Prolate.prolateOp_cexp]
    push_cast
    have hI : I ^ 2 = -1 := Complex.I_sq
    linear_combination (f x * cexp (-(2 * π * I * y) * x) * (4 * (π : ℂ) ^ 2 * (l : ℂ) ^ 2 * ((x : ℂ) ^ 2 - (y : ℂ) ^ 2)
      + 0)) * hI
  have e2 := integral_add ((i2.const_mul (((y ^ 2 - l ^ 2 : ℝ)) : ℂ)).add (i1.const_mul (((2 * y : ℝ)) : ℂ)))
    (i0.const_mul ((((2 * π * l * y) ^ 2 : ℝ)) : ℂ))
  have e1 := integral_add (i2.const_mul (((y ^ 2 - l ^ 2 : ℝ)) : ℂ)) (i1.const_mul (((2 * y : ℝ)) : ℂ))
  simp only [Pi.add_apply] at e2 e1
  rw [hint, e2, e1, integral_const_mul, integral_const_mul, integral_const_mul]

end fourier

end RH.Thesis.CC.Prolate

end
