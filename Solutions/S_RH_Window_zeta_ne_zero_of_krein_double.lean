-- GENERATED from dag/plans/2026-10-30_window_doors.md@efba052 §2 :: RH.Window.zeta_ne_zero_of_krein_double
-- (intake copy intake/raw/plans_2026-10-30/window_doors/Krein.lean: the plan's code block verbatim; compiled at the pin as module RHWindow.Krein = the
-- config preamble + lines 6-71 of with source patch(es) ['drop_duplicate_leaf', 'krein_cites_leaf', 'photon_cites_leaf', 'close_namespace'] the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Window_zeta_ne_zero_of_krein_double.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_TheSwing_stability_iff_rh', 'RH_Window_leaf_of_thesisRH']; bundles: ['Def_RH_Thesis_WeilForm', 'Def_RH_Thesis_Zeros'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit11.json (gen.py --units unit11).
-- Renaming: namespace `RiemannHypothesis` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Zeros
import Theorems.Thm_RH_Thesis_TheSwing_stability_iff_rh
import Theorems.Thm_RH_Window_leaf_of_thesisRH
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.NumberTheory.LSeries.RiemannZeta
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

/-- **Krein double.** Weil's window form is a difference of squares `‖A g‖² − ‖B g‖²` (a Krein space with fundamental
decomposition `H₊ ⊕ H₋`) whose negative part is a contraction of its positive part: `B = K ∘ A` with `‖K v‖ ≤ ‖v‖`. -/
theorem _root_.P2MW.S_RH_Window_zeta_ne_zero_of_krein_double.solution
    (Hp Hm : Type*) [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
    [NormedAddCommGroup Hm] [InnerProductSpace ℝ Hm]
    (A : ℝ → (ℝ → ℝ) → Hp) (K : ℝ → Hp → Hm)
    (hK : ∀ x : ℝ, 1 < x → ∀ v : Hp, ‖K x v‖ ≤ ‖v‖)
    (hW : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g = ‖A x g‖ ^ 2 - ‖K x (A x g)‖ ^ 2) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 :=
  RH.Window.leaf_of_thesisRH (RH.Thesis.TheSwing.stability_iff_rh.mp fun x hx g hg => by
    rw [hW x hx g hg]
    have h1 := hK x hx (A x g)
    have h0 : 0 ≤ ‖K x (A x g)‖ := norm_nonneg _
    nlinarith)

end RH.Window

end
