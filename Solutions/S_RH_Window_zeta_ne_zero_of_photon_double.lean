-- GENERATED from dag/plans/2026-10-30_window_doors.md@efba052 §2 :: RH.Window.zeta_ne_zero_of_photon_double
-- (intake copy intake/raw/plans_2026-10-30/window_doors/Krein.lean: the plan's code block verbatim; compiled at the pin as module RHWindow.Krein = the
-- config preamble + lines 6-71 of with source patch(es) ['drop_duplicate_leaf', 'krein_cites_leaf', 'photon_cites_leaf', 'close_namespace'] the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Window_zeta_ne_zero_of_photon_double.solution`;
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
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Lattice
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

/-- **The photon double (Pontryagin Π₁).** One negative direction: `W_x(g) = ‖A g‖² − ⟪u, A g⟫²` with `‖u‖ ≤ 1` — the
photon as the single negative square; positivity is Cauchy–Schwarz. -/
theorem _root_.P2MW.S_RH_Window_zeta_ne_zero_of_photon_double.solution
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : ℝ → (ℝ → ℝ) → H) (u : ℝ → H) (hu : ∀ x : ℝ, 1 < x → ‖u x‖ ≤ 1)
    (hW : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g = ‖A x g‖ ^ 2 - (inner ℝ (u x) (A x g)) ^ 2) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 :=
  RH.Window.leaf_of_thesisRH (RH.Thesis.TheSwing.stability_iff_rh.mp fun x hx g hg => by
    rw [hW x hx g hg]
    have hcs : |inner ℝ (u x) (A x g)| ≤ ‖u x‖ * ‖A x g‖ := abs_real_inner_le_norm _ _
    have hn : 0 ≤ ‖A x g‖ := norm_nonneg _
    have hu' := hu x hx
    have hun : 0 ≤ ‖u x‖ := norm_nonneg _
    have h2 : |inner ℝ (u x) (A x g)| ≤ ‖A x g‖ := hcs.trans (by nlinarith)
    have h3 : (inner ℝ (u x) (A x g)) ^ 2 ≤ ‖A x g‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith)

end RH.Window

end
