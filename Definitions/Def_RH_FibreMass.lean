-- GENERATED definitions from intake/raw/plans_2026-11-06/flt_laws/FibreMass.lean@8d421c36 (whole file; commit 8d421c36, fibre masses: the sum over a fibre of 1/|Gamma cap U'^g| is [U:U']/|Gamma cap U^x|) :: RH.FLTLaws.Hx, RH.FLTLaws.conj_mem, RH.FLTLaws.φx, RH.FLTLaws.instMulActionSubtypeMemSubgroupHxQuotientSubgroupOf, RH.FLTLaws.toFibre
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/FibreMass.lean; laid out at the pin as module Plans.Nov06.FibreMass = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Hom
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Subsemigroup.Defs
import Mathlib.Algebra.Quotient
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.Quotient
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

namespace RH.FLTLaws

section
variable {G : Type*} [Group G] (Γ U' U : Subgroup G) (x : G)

/-- The stabiliser of the class of `x` at level `U`: `Γ ∩ x U x⁻¹`. -/
def Hx : Subgroup G := Γ ⊓ U.map (MulAut.conj x).toMonoidHom

end

end RH.FLTLaws

namespace RH.FLTLaws

section
variable {G : Type*} [Group G] (Γ U' U : Subgroup G) (x : G)

theorem conj_mem {x h : G} (hh : h ∈ U.map (MulAut.conj x).toMonoidHom) : x⁻¹ * h * x ∈ U := by
  obtain ⟨u, hu, rfl⟩ := hh
  simpa [MulAut.conj_apply, mul_assoc] using hu

end

end RH.FLTLaws

namespace RH.FLTLaws

section
variable {G : Type*} [Group G] (Γ U' U : Subgroup G) (x : G)

/-- `h ↦ x⁻¹ h x`, from `Hx` into `U`. -/
def φx : Hx Γ U x →* U where
  toFun h := ⟨x⁻¹ * h * x, conj_mem U h.2.2⟩
  map_one' := by ext; simp
  map_mul' h k := by ext; simp [mul_assoc]

end

end RH.FLTLaws

namespace RH.FLTLaws

section
variable {G : Type*} [Group G] (Γ U' U : Subgroup G) (x : G)

instance : MulAction (Hx Γ U x) (U ⧸ U'.subgroupOf U) := MulAction.compHom _ (φx Γ U x)

end

end RH.FLTLaws

namespace RH.FLTLaws

section
variable {G : Type*} [Group G] (Γ U' U : Subgroup G) (x : G)

/-- `[u] ↦ Γ x u U'`, from `U / U'` to the level-`U'` classes. -/
def toFibre : U ⧸ U'.subgroupOf U → DoubleCoset.Quotient (Γ : Set G) (U' : Set G) :=
  Quotient.lift (fun u : U => DoubleCoset.mk Γ U' (x * u)) (fun u v h => by
    have h' : u⁻¹ * v ∈ U'.subgroupOf U := QuotientGroup.leftRel_apply.mp h
    rw [DoubleCoset.eq]
    refine ⟨1, one_mem _, (u : G)⁻¹ * v, h', ?_⟩
    simp [mul_assoc])

end

end RH.FLTLaws
