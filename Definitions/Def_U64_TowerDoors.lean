-- GENERATED definitions from intake/raw/plans_2026-11-21/tower_doors/TowerDoors.lean@12354f5e3 (whole file; commit 12354f5e3, plans 2026-11-21/tower doors: TowerDoors) :: RH.TowerDoors.familyPencil, RH.TowerDoors.Tower, RH.TowerDoors.Tower.casesOn, RH.TowerDoors.Tower.noConfusion, RH.TowerDoors.Tower.rec, RH.TowerDoors.Tower.mk, RH.TowerDoors.Tower.mk.noConfusion, RH.TowerDoors.Tower.ι, RH.TowerDoors.Tower.fin, RH.TowerDoors.Tower.page, RH.TowerDoors.IcosianIwasawa.casesOn, RH.TowerDoors.IcosianIwasawa.rec, RH.TowerDoors.IcosianIwasawa.noConfusion, RH.TowerDoors.IcosianIwasawa, RH.TowerDoors.IcosianIwasawa.toTower, RH.TowerDoors.IcosianIwasawa.mk.noConfusion, RH.TowerDoors.IcosianIwasawa.mk, RH.TowerDoors.IcosianIwasawa.normP, RH.TowerDoors.IcosianIwasawa.totalMass
-- (intake copy intake/raw/plans_2026-11-21/tower_doors/TowerDoors.lean; laid out at the pin as module Plans.Nov21.TowerDoors = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U64_LatticeClasses
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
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

namespace RH.TowerDoors

noncomputable section
open YangMills Filter Topology

/-- The pencil of a family at its prime `q`: `4q Σ m_i u_i² − Σ m_i (Σ_j count i j · u_j)²`. On the proof path it is the
level's side of the deficit door, the finite counterpart of `ζ`'s deficit `4q·W(v) − W(T_q v)`. -/
def familyPencil {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (u : ι → ℝ) : ℝ :=
  4 * (F.q : ℝ) * ∑ i, F.mass i * u i ^ 2 - ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2

end

end RH.TowerDoors

namespace RH.TowerDoors

noncomputable section
open YangMills Filter Topology

/-- A tower of half-step families at one prime `q`: page `n` is a family on its own finite set of classes, with the bound
of Ramanujan. On the proof path: the levels of a tower door, rational Brandt levels or the icosian levels `𝔭ⁿ`. -/
structure Tower (q : ℕ) where
  ι : ℕ → Type
  fin : ∀ n, Fintype (ι n)
  page : ∀ n, @HalfStepFamily (ι n) (fin n)
  page_q : ∀ n, (page n).q = q
  ramanujan : ∀ n, (page n).Ramanujan

attribute [instance] Tower.fin

end

end RH.TowerDoors

namespace RH.TowerDoors

noncomputable section
open YangMills Filter Topology

open Classical in
/-- **The icosian Iwasawa tower at the prime `q`.** Page `n` is the icosian level `𝔭ⁿ⁺¹`: a tower of families at `q` (the
classes of the icosian Eichler orders of level `𝔭ⁿ⁺¹` in the quaternion algebra over `ℚ(√5)` ramified at the two infinite
places, the half-steps the ideals of norm `q` above a split prime, the masses `1/|units|`), with the norm `N𝔭`, and the
degeneracy maps `down n : page (n + 1) → page n` sending each class to the class of its order of level `𝔭ⁿ⁺¹`. Between
levels `𝔭ᵏ` and `𝔭ᵏ⁺¹` with `k ≥ 1` an Eichler order has `N𝔭` suborders, so the masses over a class add up to `N𝔭` times its
mass (from the maximal order to level `𝔭` it would be `N𝔭 + 1`, which is why page 0 is level `𝔭`). On the proof path: the
levels of the tower door along one prime of `ℤ[φ]`, in place of the rational levels. -/
structure IcosianIwasawa (q : ℕ) extends Tower q where
  normP : ℕ
  normP_gt : 1 < normP
  down : ∀ n, ι (n + 1) → ι n
  /-- The masses of the classes over one class of page `n` add up to its mass times `N𝔭`. -/
  mass_down : ∀ n (i : ι n), ∑ j ∈ Finset.univ.filter (fun j => down n j = i), (page (n + 1)).mass j =
    (normP : ℝ) * (page n).mass i

end

end RH.TowerDoors

namespace RH.TowerDoors

noncomputable section
open YangMills Filter Topology

/-- The total mass of page `n`. -/
def IcosianIwasawa.totalMass {q : ℕ} (T : IcosianIwasawa q) (n : ℕ) : ℝ := ∑ i, (T.page n).mass i

end

end RH.TowerDoors
