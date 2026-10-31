-- GENERATED from intake/raw/plans_2026-10-31/connes_consani/Prolate.lean@fec890b (namespace RH.Thesis.CC.Prolate) :: RH.Thesis.CC.Prolate.prolate_lagrange
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Prolate.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Prolate = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_CC_Prolate_prolate_lagrange.solution`;
-- 1 inline helper(s) kept `private` in their source namespaces: ['hasDerivAt_of_smooth'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_CC_Prolate_deriv_smooth', 'RH_Thesis_CC_Prolate_prolateOp_expand']; bundles: ['Def_RH_Thesis_CC_Prolate'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit16.json (gen.py --units unit16).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_CC_Prolate
import Theorems.Thm_RH_Thesis_CC_Prolate_deriv_smooth
import Theorems.Thm_RH_Thesis_CC_Prolate_prolateOp_expand
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Real.Basic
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

private lemma hasDerivAt_of_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ) :
    HasDerivAt f (deriv f x) x :=
  ((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt

/-- Lagrange identity: `(W f) g − f (W g) = −d/dx[(λ² − x²)(f'g − fg')]`. -/
theorem _root_.P2MW.S_RH_Thesis_CC_Prolate_prolate_lagrange.solution (l : ℝ) {f g : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((l ^ 2 - t ^ 2 : ℝ)) : ℂ) * (deriv f t * g t - f t * deriv g t))
      (-(prolateOp l f x * g x - f x * prolateOp l g x)) x := by
  have a : HasDerivAt (fun t : ℝ => (((l ^ 2 - t ^ 2 : ℝ)) : ℂ)) (((-(2 * x) : ℝ)) : ℂ) x := by
    have := ((hasDerivAt_pow 2 x).const_sub (l ^ 2)).ofReal_comp
    simpa using this
  have hf1 := hasDerivAt_of_smooth hf x
  have hg1 := hasDerivAt_of_smooth hg x
  have hf2 := hasDerivAt_of_smooth (RH.Thesis.CC.Prolate.deriv_smooth hf) x
  have hg2 := hasDerivAt_of_smooth (RH.Thesis.CC.Prolate.deriv_smooth hg) x
  have b := (hf2.mul hg1).sub (hf1.mul hg2)
  have u := a.mul b
  refine u.congr_deriv ?_
  rw [RH.Thesis.CC.Prolate.prolateOp_expand l hf x, RH.Thesis.CC.Prolate.prolateOp_expand l hg x]
  simp only [Pi.sub_apply, Pi.mul_apply]
  push_cast
  ring

end RH.Thesis.CC.Prolate

end
