-- GENERATED definitions from intake/raw/plans_2026-10-31/cfsg/Dickson.lean@505ddc6 (namespaces CFSG.* -> RH.CFSG.*, and RH.Wiring) :: CFSG.BenderSuzuki.MatrixGroups.PSL2MatrixGroup, CFSG.IsElementaryAbelian.mk, CFSG.IsElementaryAbelian, CFSG.IsElementaryAbelian.exponent_dvd_p, CFSG.IsElementaryAbelian.casesOn, CFSG.IsElementaryAbelian.rec, CFSG.IsElementaryAbelian.recOn, CFSG.IsElementaryAbelian.toIsMulCommutative, CFSG.GorensteinWalter.PSL2, CFSG.GorensteinWalter.IsOddPrimePower
-- (intake copy intake/raw/plans_2026-10-31/cfsg/Dickson.lean; laid out at the pin as module Plans.Oct31.Dickson = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Logic.Basic
import Mathlib.Logic.Nontrivial.Defs
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Disjoint
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.RelIso.Basic
import Mathlib.SetTheory.Cardinal.Finite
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

namespace RH.CFSG.BenderSuzuki.MatrixGroups

section
open RH.CFSG
open scoped MatrixGroups
universe w

/-- The actual projective special linear matrix group `PSL(2,F)`. -/
abbrev PSL2MatrixGroup (F : Type w) [Field F] :=
  Matrix.ProjectiveSpecialLinearGroup (Fin 2) F

end

end RH.CFSG.BenderSuzuki.MatrixGroups

section
open RH.CFSG
open scoped IsMulCommutative
universe u

/-- An *elementary abelian* `p`-group: a commutative group whose exponent divides `p`. -/
class RH.CFSG.IsElementaryAbelian (p : ℕ) (G : Type u) [Group G] : Prop
    extends IsMulCommutative G where
  exponent_dvd_p (p) (G) : Monoid.exponent G ∣ p

end

namespace RH.CFSG.GorensteinWalter

section
open Matrix
universe u

/-- `PSL(2,K)`. -/
abbrev PSL2 (K : Type u) [CommRing K] :=
  ProjectiveSpecialLinearGroup (Fin 2) K

end

end RH.CFSG.GorensteinWalter

namespace RH.CFSG.GorensteinWalter

section
open Matrix
universe u

/-- A positive power of an odd prime. -/
def IsOddPrimePower (q : ℕ) : Prop :=
  ∃ p n : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ n ∧ q = p ^ n

end

end RH.CFSG.GorensteinWalter
