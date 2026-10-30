-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §6 :: RH.Shot.re_eq_half_of_eigen_of_ge_quarter
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S06_HSP.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S06_HSP = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_re_eq_half_of_eigen_of_ge_quarter.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Shot_eigenvalue_im_eq_zero']; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Theorems.Thm_RH_Shot_eigenvalue_im_eq_zero
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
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
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Defs

section

open scoped InnerProductSpace

namespace RH.Shot

theorem _root_.P2MW.S_RH_Shot_re_eq_half_of_eigen_of_ge_quarter.solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ v : E, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re)
    (ρ : ℂ) {v : E} (hv : v ≠ 0) (hAv : A v = (ρ * (1 - ρ)) • v) : ρ.re = 1 / 2 := by
  have him := RH.Shot.eigenvalue_im_eq_zero A hA hv hAv
  have hn : 0 < ‖v‖ ^ 2 := by positivity
  have hinner : (⟪v, A v⟫_ℂ).re = (ρ * (1 - ρ)).re * ‖v‖ ^ 2 := by
    rw [hAv, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [Complex.mul_re, him]
    left; norm_cast
  have hge : 1 / 4 ≤ (ρ * (1 - ρ)).re := by
    have := hpos v; rw [hinner] at this; nlinarith
  have hre : (ρ * (1 - ρ)).re = ρ.re * (1 - ρ.re) + ρ.im ^ 2 := by
    simp [Complex.mul_re]; ring
  have himf : (ρ * (1 - ρ)).im = ρ.im * (1 - 2 * ρ.re) := by
    simp [Complex.mul_im]; ring
  rw [himf] at him
  rcases mul_eq_zero.mp him with h | h
  · rw [hre, h] at hge
    nlinarith [sq_nonneg (ρ.re - 1 / 2)]
  · linarith

end RH.Shot

end
