-- GENERATED from intake/raw/plans_2026-10-31/connes_consani/Prolate.lean@fec890b (namespace RH.Thesis.CC.Prolate) :: RH.Thesis.CC.Prolate.prolateOp_cexp
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Prolate.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Prolate = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_CC_Prolate_prolateOp_cexp.solution`;
-- 3 inline helper(s) kept `private` in their source namespaces: ['hasDerivAt_cexp_mul', 'deriv_cexp_mul', 'deriv_const_mul_cexp'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_CC_Prolate_contDiff_cexp_mul', 'RH_Thesis_CC_Prolate_prolateOp_expand']; bundles: ['Def_RH_Thesis_CC_Prolate'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit16.json (gen.py --units unit16).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_CC_Prolate
import Theorems.Thm_RH_Thesis_CC_Prolate_contDiff_cexp_mul
import Theorems.Thm_RH_Thesis_CC_Prolate_prolateOp_expand
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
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
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Algebra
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

private lemma hasDerivAt_cexp_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (c * (t : ℂ))) (c * cexp (c * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
  have := h1.cexp
  convert this using 1; ring

private lemma deriv_cexp_mul (c : ℂ) : deriv (fun t : ℝ => cexp (c * (t : ℂ))) = fun t : ℝ => c * cexp (c * (t : ℂ)) :=
  funext fun t => (hasDerivAt_cexp_mul c t).deriv

private lemma deriv_const_mul_cexp (c : ℂ) :
    deriv (fun t : ℝ => c * cexp (c * (t : ℂ))) = fun t : ℝ => c * (c * cexp (c * (t : ℂ))) :=
  funext fun t => ((hasDerivAt_cexp_mul c t).const_mul c).deriv

/-- `W` on a complex exponential. -/
theorem _root_.P2MW.S_RH_Thesis_CC_Prolate_prolateOp_cexp.solution (l : ℝ) (c : ℂ) (x : ℝ) :
    prolateOp l (fun t : ℝ => cexp (c * (t : ℂ))) x
      = ((((x ^ 2 - l ^ 2 : ℝ)) : ℂ) * c ^ 2 + ((2 * x : ℝ) : ℂ) * c + (((2 * π * l * x) ^ 2 : ℝ) : ℂ))
          * cexp (c * (x : ℂ)) := by
  rw [RH.Thesis.CC.Prolate.prolateOp_expand l (RH.Thesis.CC.Prolate.contDiff_cexp_mul c) x, deriv_cexp_mul, deriv_const_mul_cexp]
  ring

end RH.Thesis.CC.Prolate

end
