-- GENERATED from new-physics/brandt_bridge/BrandtBridge/SymmetricLevels.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_SymmetricLevels_SymmetricLevelTower: SymmetricLevelTower.
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_PhotonSector_Leta0
import Definitions.Def_RH_DualCancel_Coeffs
import Definitions.Def_RH_PhotonSector_PhotonTower
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Definitions.Def_RH_PhotonRenorm_E
import Definitions.Def_RH_PhotonRenorm_Ward
import Definitions.Def_RH_PhotonRenorm_Lstar
import Definitions.Def_RH_PhotonRenorm_RenormalizedTower
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH

noncomputable section
open Filter Topology Complex

namespace SymmetricLevels
open PhotonSector PhotonRenorm

/-- **Symmetric photon levels with their visible zeros on the line.** -/
structure SymmetricLevelTower where
  Ξ : ℕ → ℂ → ℂ
  analytic : ∀ k, DifferentiableOn ℂ (Ξ k) U
  sym : ∀ k s, Ξ k (1 - s) = Ξ k s
  real_coeffs : ∀ k s, Ξ k (starRingEnd ℂ s) = starRingEnd ℂ (Ξ k s)
  g : ℂ → ℂ
  g_analytic : DifferentiableOn ℂ g U
  g_ne : ∀ s ∈ U, g s ≠ 0
  converges : TendstoLocallyUniformlyOn Ξ
    (fun s => g s * (regularizedL s * E s)) atTop U
  H : ℕ → ℝ
  H_tendsto : Tendsto H atTop atTop
  /-- **The level-intrinsic field:** the zeros the level can see lie on the line. -/
  visible_on_line : ∀ k s, |s.im| < H k → Ξ k s = 0 → s.re = 1 / 2

end SymmetricLevels

end

end RH
