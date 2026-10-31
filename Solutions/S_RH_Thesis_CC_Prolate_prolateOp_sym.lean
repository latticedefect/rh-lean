-- GENERATED from intake/raw/plans_2026-10-31/connes_consani/Prolate.lean@fec890b (namespace RH.Thesis.CC.Prolate) :: RH.Thesis.CC.Prolate.prolateOp_sym
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Prolate.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Prolate = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_CC_Prolate_prolateOp_sym.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_CC_Prolate_continuous_prolateOp', 'RH_Thesis_CC_Prolate_prolateOp_expand', 'RH_Thesis_CC_Prolate_prolate_lagrange']; bundles: ['Def_RH_Thesis_CC_Prolate'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit16.json (gen.py --units unit16).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_CC_Prolate
import Theorems.Thm_RH_Thesis_CC_Prolate_continuous_prolateOp
import Theorems.Thm_RH_Thesis_CC_Prolate_prolateOp_expand
import Theorems.Thm_RH_Thesis_CC_Prolate_prolate_lagrange
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Lattice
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
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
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

/-- **Global symmetry of `W_λ`** for `f` smooth with compact support and `g` smooth. -/
theorem _root_.P2MW.S_RH_Thesis_CC_Prolate_prolateOp_sym.solution (l : ℝ) {f g : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∫ x, prolateOp l f x * g x = ∫ x, f x * prolateOp l g x := by
  have c1 : Continuous (fun x => prolateOp l f x * g x) := (RH.Thesis.CC.Prolate.continuous_prolateOp l hf).mul hg.continuous
  have c2 : Continuous (fun x => f x * prolateOp l g x) := hf.continuous.mul (RH.Thesis.CC.Prolate.continuous_prolateOp l hg)
  have hc' : HasCompactSupport (deriv f) := hc.deriv
  have s1 : HasCompactSupport (fun x => prolateOp l f x * g x) := by
    have : HasCompactSupport (prolateOp l f) := by
      have e : prolateOp l f = fun x => (((x ^ 2 - l ^ 2 : ℝ)) : ℂ) * deriv (deriv f) x
          + ((2 * x : ℝ) : ℂ) * deriv f x + (((2 * π * l * x) ^ 2 : ℝ) : ℂ) * f x := funext (RH.Thesis.CC.Prolate.prolateOp_expand l hf)
      rw [e]
      exact ((hc'.deriv.mul_left).add hc'.mul_left).add hc.mul_left
    exact this.mul_right
  have s2 : HasCompactSupport (fun x => f x * prolateOp l g x) := hc.mul_right
  have i1 : Integrable (fun x => prolateOp l f x * g x) := c1.integrable_of_hasCompactSupport s1
  have i2 : Integrable (fun x => f x * prolateOp l g x) := c2.integrable_of_hasCompactSupport s2
  rw [← sub_eq_zero, ← integral_sub i1 i2]
  have hu : HasCompactSupport (fun t : ℝ => (((l ^ 2 - t ^ 2 : ℝ)) : ℂ) * (deriv f t * g t - f t * deriv g t)) :=
    (hc'.mul_right.sub hc.mul_right).mul_left
  have key := integral_of_hasDerivAt_of_tendsto (m := 0) (n := 0)
    (f := fun t : ℝ => (((l ^ 2 - t ^ 2 : ℝ)) : ℂ) * (deriv f t * g t - f t * deriv g t))
    (f' := fun x => -(prolateOp l f x * g x - f x * prolateOp l g x))
    (fun x => RH.Thesis.CC.Prolate.prolate_lagrange l hf hg x)
    ((i1.sub i2).neg)
    (hu.is_zero_at_infty.mono_left atBot_le_cocompact) (hu.is_zero_at_infty.mono_left atTop_le_cocompact)
  rw [integral_neg] at key
  simpa using key

end RH.Thesis.CC.Prolate

end
