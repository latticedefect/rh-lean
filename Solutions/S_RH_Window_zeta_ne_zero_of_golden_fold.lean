-- GENERATED from dag/plans/2026-10-30_window_doors.md@efba052 §2 :: RH.Window.zeta_ne_zero_of_golden_fold
-- (intake copy intake/raw/plans_2026-10-30/window_doors/Krein.lean: the plan's code block verbatim; compiled at the pin as module RHWindow.Krein = the
-- config preamble + lines 6-71 of with source patch(es) ['drop_duplicate_leaf', 'krein_cites_leaf', 'photon_cites_leaf', 'close_namespace'] the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Window_zeta_ne_zero_of_golden_fold.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Window_zeta_ne_zero_of_krein_double']; bundles: ['Def_RH_Thesis_WeilForm'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit11.json (gen.py --units unit11).
-- Renaming: namespace `RiemannHypothesis` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Window_zeta_ne_zero_of_krein_double
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Real.GoldenRatio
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

namespace RH.Window

open RH.Thesis

/-- **The golden fold.** The negative (internal, perpendicular-space) part is the positive part contracted by the golden
unit: `‖K v‖ ≤ φ⁻¹ ‖v‖` (cut-and-project: `φ` stretches physical space by `φ`, shrinks internal space by `1/φ`). Then the
form is not only `≥ 0` but `≥ (1 − φ⁻²)‖A g‖² = φ⁻¹‖A g‖²`, a uniform gap. -/
theorem _root_.P2MW.S_RH_Window_zeta_ne_zero_of_golden_fold.solution
    (Hp Hm : Type*) [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
    [NormedAddCommGroup Hm] [InnerProductSpace ℝ Hm]
    (A : ℝ → (ℝ → ℝ) → Hp) (K : ℝ → Hp → Hm)
    (hK : ∀ x : ℝ, 1 < x → ∀ v : Hp, ‖K x v‖ ≤ Real.goldenRatio⁻¹ * ‖v‖)
    (hW : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g = ‖A x g‖ ^ 2 - ‖K x (A x g)‖ ^ 2) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  refine RH.Window.zeta_ne_zero_of_krein_double Hp Hm A K (fun x hx v => ?_) hW
  have h := hK x hx v
  have hφ : Real.goldenRatio⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.one_lt_goldenRatio])
  calc ‖K x v‖ ≤ Real.goldenRatio⁻¹ * ‖v‖ := h
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
    _ = ‖v‖ := one_mul _

end RH.Window

end
