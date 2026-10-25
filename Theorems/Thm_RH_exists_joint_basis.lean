-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Spectral.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.exists_joint_basis as RH.exists_joint_basis (proof cut at `:=`, `by sorry`).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_exists_joint_basis
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

open Module in
/-- **Joint orthonormal eigenbasis** of a commuting family of symmetric operators on a finite-dimensional complex
inner product space, for an arbitrary index type of operators. (Mathlib's
`directSum_isInternal_of_pairwise_commute` indexes by all of `I → ℂ`, which is not a `Fintype`; the joint eigenspaces
that are nonzero are finitely many, `iSupIndep.fintypeNeBotOfFiniteDimensional`, and the subordinate basis is built
on those.) -/
@[blueprint "thm:joint-basis"]
theorem exists_joint_basis {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {I : Type*} (T : I → V →ₗ[ℂ] V) (hs : ∀ i, (T i).IsSymmetric)
    (hc : Pairwise (Function.onFun Commute T)) :
    ∃ b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V, ∀ a i, ∃ c : ℂ, T i (b a) = c • b a := by p2m_exact_reverting @P2MW.S_RH_exists_joint_basis.solution

end

end RH
