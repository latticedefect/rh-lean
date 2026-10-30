-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §5 :: RH.Shot.zeta_ne_zero_of_goldenEulerProduct
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S05_GoldenDoor.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S05_GoldenDoor = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_zeta_ne_zero_of_goldenEulerProduct.solution`;
-- 1 inline helper(s) kept `private` in their source namespaces: ['goldenPartial'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Shot_goldenRH_of_eulerProduct_converges']; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Golden_Chi5
import Theorems.Thm_RH_Shot_goldenRH_of_eulerProduct_converges
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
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
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

section

open Filter Topology Set

namespace RH.Shot

private noncomputable def goldenPartial (N : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ N.primesBelow, ((1 - (p : ℂ) ^ (-s)) * (1 - RH.Golden.chi5 p * (p : ℂ) ^ (-s)))

/-- **And the root's leaf.** -/
theorem _root_.P2MW.S_RH_Shot_zeta_ne_zero_of_goldenEulerProduct.solution {g : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn goldenPartial g atTop {s : ℂ | 1 / 2 < s.re})
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  left_ne_zero_of_mul (RH.Shot.goldenRH_of_eulerProduct_converges hconv s hs)

end RH.Shot

end
