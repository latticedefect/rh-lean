-- GENERATED from intake/raw/plans_2026-10-31/connes_consani/Prolate.lean@fec890b (namespace RH.Thesis.CC.Prolate) :: RH.Thesis.CC.Prolate.contDiff_cexp_mul
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Prolate.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Prolate = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_CC_Prolate_contDiff_cexp_mul.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit16.json (gen.py --units unit16).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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

lemma _root_.P2MW.S_RH_Thesis_CC_Prolate_contDiff_cexp_mul.solution (c : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => cexp (c * (t : ℂ))) :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

end RH.Thesis.CC.Prolate

end
