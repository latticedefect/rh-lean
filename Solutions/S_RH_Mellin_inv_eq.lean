-- GENERATED from intake/raw/plans_2026-10-31/six/Mellin.lean@0d333c7 (namespace RH.Mellin) :: RH.Mellin.inv_eq
-- (intake copy intake/raw/plans_2026-10-31/six/Mellin.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Mellin = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Mellin_inv_eq.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit15.json (gen.py --units unit15).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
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
`ι g = u⁻² g(1/u)` is `s ↦ 2 − s` on the Mellin side (`mellin_cpow_smul`, `mellin_comp_inv`, congruence on `Ioi 0`);
for a real `ι`-fixed `g`, `M(s) = M(2 − s) = M(s̄) = conj M(s)` on `Re s = 1`. LSP-checked at the pin, pure trio.
Intake (not built).
-/

open Complex MeasureTheory Set

namespace RH.Mellin

theorem _root_.P2MW.S_RH_Mellin_inv_eq.solution (g : ℝ → ℂ) (s : ℂ) :
    mellin (fun u : ℝ => (u : ℂ)⁻¹ ^ 2 * g u⁻¹) s = mellin g (2 - s) := by
  have h : mellin (fun u : ℝ => (u : ℂ)⁻¹ ^ 2 * g u⁻¹) s
      = mellin (fun u : ℝ => (u : ℂ) ^ (-2 : ℂ) • g u⁻¹) s := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp only [smul_eq_mul]
    congr 2
    rw [Complex.cpow_neg, inv_pow]
    norm_cast
  rw [h, mellin_cpow_smul, mellin_comp_inv]
  congr 1; ring

end RH.Mellin

end
