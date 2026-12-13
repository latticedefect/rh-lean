-- GENERATED definitions from intake/raw/plans_2026-12-12/glued_genus/IndexTwo.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: IndexTwo) :: RH.GluedGenus.mul_inv_mem_of_not_mem, RH.GluedGenus.extendOne, RH.GluedGenus.extendOne_of_mem, RH.GluedGenus.extendOne_mul, RH.GluedGenus.extendIndexTwo
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/IndexTwo.lean; laid out at the pin as module Plans.Dec12.IndexTwo = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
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
import Mathlib.Tactic.Group

namespace RH.GluedGenus

section
open scoped Classical
variable {G : Type*} [Group G] {H : Subgroup G} {M : Type*} [Group M]

theorem mul_inv_mem_of_not_mem (hH : H.index = 2) {g g0 : G} (hg : g ∉ H) (hg0 : g0 ∉ H) : g * g0⁻¹ ∈ H := by
  rw [Subgroup.mul_mem_iff_of_index_two hH]
  simp [hg, hg0]

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open scoped Classical
variable {G : Type*} [Group G] {H : Subgroup G} {M : Type*} [Group M]

/-- `ρ` on `H`, `1` off it. -/
noncomputable def extendOne (ρ : H →* M) (g : G) : M := if hg : g ∈ H then ρ ⟨g, hg⟩ else 1

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open scoped Classical
variable {G : Type*} [Group G] {H : Subgroup G} {M : Type*} [Group M]

theorem extendOne_of_mem (ρ : H →* M) {g : G} (hg : g ∈ H) : extendOne ρ g = ρ ⟨g, hg⟩ := dif_pos hg

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open scoped Classical
variable {G : Type*} [Group G] {H : Subgroup G} {M : Type*} [Group M]

theorem extendOne_mul (ρ : H →* M) {x y : G} (hx : x ∈ H) (hy : y ∈ H) :
    extendOne ρ (x * y) = extendOne ρ x * extendOne ρ y := by
  rw [extendOne_of_mem ρ hx, extendOne_of_mem ρ hy, extendOne_of_mem ρ (H.mul_mem hx hy), ← map_mul]
  rfl

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open scoped Classical
variable {G : Type*} [Group G] {H : Subgroup G} {M : Type*} [Group M]

/-- **The extension from an index-2 subgroup.** Given `ρ : H →* M`, `g₀ ∉ H` and `B` with `ρ(g₀ h g₀⁻¹) = B ρ(h) B⁻¹`
for `h ∈ H` and `B² = ρ(g₀²)`: the homomorphism `g ↦ ρ(g)` on `H`, `g ↦ ρ(g g₀⁻¹) B` off it. -/
noncomputable def extendIndexTwo (hH : H.index = 2) {g0 : G} (hg0 : g0 ∉ H) (ρ : H →* M) (B : M)
    (hconj : ∀ h, h ∈ H → extendOne ρ (g0 * h * g0⁻¹) = B * extendOne ρ h * B⁻¹)
    (hsq : B * B = extendOne ρ (g0 * g0)) : G →* M where
  toFun g := if g ∈ H then extendOne ρ g else extendOne ρ (g * g0⁻¹) * B
  map_one' := by
    simp only [H.one_mem, if_true, extendOne_of_mem ρ H.one_mem]
    exact map_one ρ
  map_mul' g g' := by
    have hnorm : H.Normal := Subgroup.normal_of_index_eq_two hH
    have hsqm : g0 * g0 ∈ H := by rw [Subgroup.mul_mem_iff_of_index_two hH]
    have hcomm : ∀ h, h ∈ H → B * extendOne ρ h = extendOne ρ (g0 * h * g0⁻¹) * B := fun h hh => by
      rw [hconj h hh]; group
    by_cases hg : g ∈ H <;> by_cases hg' : g' ∈ H
    · simp only [hg, hg', H.mul_mem hg hg', if_true]
      exact extendOne_mul ρ hg hg'
    · have h1 : g * g' ∉ H := by rw [Subgroup.mul_mem_iff_of_index_two hH]; simp [hg, hg']
      simp only [hg, hg', h1, if_true, if_false]
      rw [← mul_assoc, ← extendOne_mul ρ hg (mul_inv_mem_of_not_mem hH hg' hg0), mul_assoc]
    · have h1 : g * g' ∉ H := by rw [Subgroup.mul_mem_iff_of_index_two hH]; simp [hg, hg']
      simp only [hg, hg', h1, if_true, if_false]
      have hc : g0 * g' * g0⁻¹ ∈ H := hnorm.conj_mem g' hg' g0
      rw [mul_assoc (extendOne ρ (g * g0⁻¹)) B, hcomm g' hg', ← mul_assoc,
        ← extendOne_mul ρ (mul_inv_mem_of_not_mem hH hg hg0) hc]
      congr 2
      group
    · have h1 : g * g' ∈ H := by rw [Subgroup.mul_mem_iff_of_index_two hH]; simp [hg, hg']
      simp only [hg, hg', h1, if_true, if_false]
      have ha := mul_inv_mem_of_not_mem hH hg hg0
      have hb := mul_inv_mem_of_not_mem hH hg' hg0
      have hc : g0 * (g' * g0⁻¹) * g0⁻¹ ∈ H := hnorm.conj_mem _ hb g0
      have hd : g0 * (g' * g0⁻¹) * g0⁻¹ * (g0 * g0) ∈ H := H.mul_mem hc hsqm
      calc extendOne ρ (g * g')
          = extendOne ρ (g * g0⁻¹) * (extendOne ρ (g0 * (g' * g0⁻¹) * g0⁻¹) * extendOne ρ (g0 * g0)) := by
            rw [← extendOne_mul ρ hc hsqm, ← extendOne_mul ρ ha hd]
            congr 1
            group
        _ = extendOne ρ (g * g0⁻¹) * B * (extendOne ρ (g' * g0⁻¹) * B) := by
            rw [← hsq, ← mul_assoc (extendOne ρ (g0 * (g' * g0⁻¹) * g0⁻¹)), ← hcomm _ hb]
            group

end

end RH.GluedGenus
