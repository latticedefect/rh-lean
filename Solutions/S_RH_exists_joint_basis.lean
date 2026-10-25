-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Spectral.lean @ 677706748 :: BrandtBridge.exists_joint_basis
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_exists_joint_basis.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.Algebra.NoZeroSMulDivisors.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Order.Notation
import Mathlib.Order.SetNotation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from Spectral.lean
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
theorem _root_.P2MW.S_RH_exists_joint_basis.solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {I : Type*} (T : I → V →ₗ[ℂ] V) (hs : ∀ i, (T i).IsSymmetric)
    (hc : Pairwise (Function.onFun Commute T)) :
    ∃ b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V, ∀ a i, ∃ c : ℂ, T i (b a) = c • b a := by
  classical
  set W : (I → ℂ) → Submodule ℂ V := fun α => ⨅ j, Module.End.eigenspace (T j) (α j) with hW
  have hint := LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hs hc
  have hV' := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hs
  have hint' : DirectSum.IsInternal (fun α : {α : I → ℂ // W α ≠ ⊥} => W α) :=
    DirectSum.isInternal_ne_bot_iff.mpr hint
  have hV'' : OrthogonalFamily ℂ (fun α : {α : I → ℂ // W α ≠ ⊥} => W α)
      (fun α => (W α).subtypeₗᵢ) := hV'.comp Subtype.val_injective
  have : Fintype {α : I → ℂ // W α ≠ ⊥} := hV'.independent.fintypeNeBotOfFiniteDimensional
  refine ⟨hint'.subordinateOrthonormalBasis rfl hV'', fun a i => ?_⟩
  have h1 := hint'.subordinateOrthonormalBasis_subordinate rfl a hV''
  have h := (Submodule.mem_iInf _).1 h1 i
  rw [Module.End.mem_eigenspace_iff] at h
  exact ⟨_, h⟩

end

end RH
