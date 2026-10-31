-- GENERATED from intake/raw/plans_2026-10-31/throat/ThroatGram.lean@9f5eb57 (namespace RH.Thesis.Throat) :: RH.Thesis.Throat.zeta_ne_zero_of_throat_gram
-- (intake copy intake/raw/plans_2026-10-31/throat/ThroatGram.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.ThroatGram = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Throat_zeta_ne_zero_of_throat_gram.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_Throat_arch_split']; bundles: ['Def_RH_Thesis_Throat'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Throat
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_Throat_arch_split
import Theorems.Thm_RH_Thesis_weil_criterion_windows_proved
import Theorems.Thm_RH_Window_leaf_of_thesisRH
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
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
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Interval.Set.Defs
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

section

/-!

The archimedean form split into a positive throat square and a negative band (`arch_split`); the negative band confined
to low frequency (`kNeg_eq_zero_of_ge`) and bounded by the zero-frequency depth (`kNeg_le`, `negBand_le`); and the door:
positive side a squared norm, negative side (negative band + prime comb) at most the photon's square ⇒ the leaf
(`zeta_ne_zero_of_throat_gram`). LSP-checked at the pin, pure trio. Intake (not built).

K3 (the window form as a Gram matrix of level vectors with a throat component) is as hard as RH itself: the level sees ζ only through its Eisenstein (photon) vector, whose data are special values of ζ, never its zeros, so an identity built from level data alone that carried level positivity onto ζ's window form would prove RH from theorems already proved; the new input must come on the throat side or in the prime comb.
-/

open RH.Thesis MeasureTheory

namespace RH.Thesis.Throat

theorem _root_.P2MW.S_RH_Thesis_Throat_zeta_ne_zero_of_throat_gram.solution (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : ℝ → (ℝ → ℝ) → H) (u : ℝ → H) (hu : ∀ x, 1 < x → ‖u x‖ ≤ 1)
    (hint : ∀ x, 1 < x → ∀ g, IsWindow x g →
      IntegrableOn (fun τ => cosTransform g τ ^ 2 * kPos τ) (Set.Ioi 0) ∧
      IntegrableOn (fun τ => cosTransform g τ ^ 2 * kNeg τ) (Set.Ioi 0))
    (hpos : ∀ x, 1 < x → ∀ g, IsWindow x g →
      2 * poleMoment g ^ 2 + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * kPos τ) = ‖A x g‖ ^ 2)
    (hneg : ∀ x, 1 < x → ∀ g, IsWindow x g →
      (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * kNeg τ) + 2 * primeComb x g
        ≤ (inner ℝ (u x) (A x g)) ^ 2) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  apply RH.Window.leaf_of_thesisRH
  apply RH.Thesis.weil_criterion_windows_proved
  intro x hx g hg
  obtain ⟨hP, hN⟩ := hint x hx g hg
  have hcs : (inner ℝ (u x) (A x g)) ^ 2 ≤ ‖A x g‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm (u x) (A x g)
    have h2 : ‖u x‖ * ‖A x g‖ ≤ ‖A x g‖ := by
      have := hu x hx
      nlinarith [norm_nonneg (A x g), norm_nonneg (u x)]
    have h3 : |inner ℝ (u x) (A x g)| ≤ ‖A x g‖ := le_trans h1 h2
    calc (inner ℝ (u x) (A x g)) ^ 2 = |inner ℝ (u x) (A x g)| ^ 2 := (sq_abs _).symm
      _ ≤ ‖A x g‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  unfold weilForm
  rw [RH.Thesis.Throat.arch_split g hP hN]
  have := hpos x hx g hg
  have := hneg x hx g hg
  nlinarith

end RH.Thesis.Throat

end
