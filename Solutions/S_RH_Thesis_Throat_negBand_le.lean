-- GENERATED from intake/raw/plans_2026-10-31/throat/ThroatGram.lean@9f5eb57 (namespace RH.Thesis.Throat) :: RH.Thesis.Throat.negBand_le
-- (intake copy intake/raw/plans_2026-10-31/throat/ThroatGram.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.ThroatGram = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Throat_negBand_le.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_Throat_kNeg_eq_zero_of_ge', 'RH_Thesis_Throat_kNeg_le']; bundles: ['Def_RH_Thesis_Throat'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Throat
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_Throat_kNeg_eq_zero_of_ge
import Theorems.Thm_RH_Thesis_Throat_kNeg_le
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Basic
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
import Mathlib.Topology.Order.OrderClosed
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

theorem _root_.P2MW.S_RH_Thesis_Throat_negBand_le.solution (g : ℝ → ℝ) {τ₁ : ℝ} (h0 : 0 ≤ τ₁) (hk : 0 ≤ archKernel τ₁)
    (hN : IntegrableOn (fun τ => cosTransform g τ ^ 2 * kNeg τ) (Set.Ioi 0))
    (hL : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioo 0 τ₁)) :
    (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * kNeg τ)
      ≤ max (-archKernel 0) 0 * ∫ τ in Set.Ioo (0 : ℝ) τ₁, cosTransform g τ ^ 2 := by
  have hind : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * kNeg τ)
      = ∫ τ in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) τ₁).indicator (fun τ => cosTransform g τ ^ 2 * kNeg τ) τ := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro τ hτ
    by_cases h : τ ∈ Set.Ioo (0 : ℝ) τ₁
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      simp only [Set.mem_Ioo, not_and, not_lt] at h
      show cosTransform g τ ^ 2 * kNeg τ = 0
      rw [RH.Thesis.Throat.kNeg_eq_zero_of_ge h0 hk (h hτ), mul_zero]
  have hset : Set.Ioi (0 : ℝ) ∩ Set.Ioo (0 : ℝ) τ₁ = Set.Ioo 0 τ₁ :=
    Set.inter_eq_right.mpr (fun τ hτ => hτ.1)
  have hsplit : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * kNeg τ)
      = ∫ τ in Set.Ioo (0 : ℝ) τ₁, cosTransform g τ ^ 2 * kNeg τ := by
    rw [hind, setIntegral_indicator measurableSet_Ioo, hset]
  rw [hsplit, ← integral_const_mul]
  apply setIntegral_mono_on (hN.mono_set (fun τ hτ => hτ.1)) (hL.const_mul _) measurableSet_Ioo
  intro τ hτ
  rw [mul_comm (max _ _)]
  exact mul_le_mul_of_nonneg_left (RH.Thesis.Throat.kNeg_le hτ.1.le).2 (sq_nonneg _)

end RH.Thesis.Throat

end
