-- GENERATED from intake/raw/plans_2026-10-31/connes_consani/Prolate.lean@fec890b (namespace RH.Thesis.CC.Prolate) :: RH.Thesis.CC.Prolate.prolateOp_sym_interval
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Prolate.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Prolate = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_CC_Prolate_prolateOp_sym_interval.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_CC_Prolate_continuous_prolateOp', 'RH_Thesis_CC_Prolate_prolate_lagrange']; bundles: ['Def_RH_Thesis_CC_Prolate'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit16.json (gen.py --units unit16).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_CC_Prolate
import Theorems.Thm_RH_Thesis_CC_Prolate_continuous_prolateOp
import Theorems.Thm_RH_Thesis_CC_Prolate_prolate_lagrange
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Interval.Set.UnorderedInterval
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
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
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

/-- **`W_λ` commutes with the time-limiting projection `P_λ`** (in form sense): for *all* smooth `f, g` (no boundary
condition), `∫_{−λ}^{λ} (W f) g = ∫_{−λ}^{λ} f (W g)`, because the weight `λ² − x²` kills the boundary terms. -/
theorem _root_.P2MW.S_RH_Thesis_CC_Prolate_prolateOp_sym_interval.solution (l : ℝ) {f g : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∫ x in (-l)..l, prolateOp l f x * g x = ∫ x in (-l)..l, f x * prolateOp l g x := by
  have c1 : Continuous (fun x => prolateOp l f x * g x) := (RH.Thesis.CC.Prolate.continuous_prolateOp l hf).mul hg.continuous
  have c2 : Continuous (fun x => f x * prolateOp l g x) := hf.continuous.mul (RH.Thesis.CC.Prolate.continuous_prolateOp l hg)
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -l) (b := l)
    (f := fun t : ℝ => (((l ^ 2 - t ^ 2 : ℝ)) : ℂ) * (deriv f t * g t - f t * deriv g t))
    (f' := fun x => -(prolateOp l f x * g x - f x * prolateOp l g x))
    (fun x _ => RH.Thesis.CC.Prolate.prolate_lagrange l hf hg x)
    ((c1.sub c2).neg.intervalIntegrable _ _)
  have h0 : (((l ^ 2 - l ^ 2 : ℝ)) : ℂ) = 0 := by simp
  have h1 : (((l ^ 2 - (-l) ^ 2 : ℝ)) : ℂ) = 0 := by simp
  simp only [h0, h1, zero_mul, sub_zero] at key
  rw [intervalIntegral.integral_neg] at key
  simpa using key

end RH.Thesis.CC.Prolate

end
