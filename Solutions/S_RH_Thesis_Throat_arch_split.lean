-- GENERATED from intake/raw/plans_2026-10-31/throat/ThroatGram.lean@9f5eb57 (namespace RH.Thesis.Throat) :: RH.Thesis.Throat.arch_split
-- (intake copy intake/raw/plans_2026-10-31/throat/ThroatGram.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.ThroatGram = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Throat_arch_split.solution`;
-- 1 inline helper(s) kept `private` in their source namespaces: ['k_eq'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_Throat'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Throat
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs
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

private lemma k_eq (τ : ℝ) : archKernel τ = kPos τ - kNeg τ := by
  unfold kPos kNeg
  rcases le_total 0 (archKernel τ) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem _root_.P2MW.S_RH_Thesis_Throat_arch_split.solution (g : ℝ → ℝ)
    (hP : IntegrableOn (fun τ => cosTransform g τ ^ 2 * kPos τ) (Set.Ioi 0))
    (hN : IntegrableOn (fun τ => cosTransform g τ ^ 2 * kNeg τ) (Set.Ioi 0)) :
    (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * kPos τ)
        - ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * kNeg τ := by
  rw [← integral_sub hP hN]
  congr 1; funext τ; rw [k_eq]; ring

end RH.Thesis.Throat

end
