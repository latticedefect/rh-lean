-- GENERATED definitions from intake/raw/plans_2026-11-07/natural_hodge/TowerLimit.lean@20af1c27 (whole file; commit 20af1c27, plans 2026-11-07/natural hodge: TowerLimit) :: RH.TowerLimit.ub, RH.TowerLimit.le_ub_left, RH.TowerLimit.le_ub_right, RH.TowerLimit.BrandtSystem, RH.TowerLimit.BrandtSystem.rec, RH.TowerLimit.BrandtSystem.casesOn, RH.TowerLimit.BrandtSystem.noConfusion, RH.TowerLimit.BrandtSystem.mk.noConfusion, RH.TowerLimit.BrandtSystem.mk, RH.TowerLimit.BrandtSystem.B, RH.TowerLimit.BrandtSystem.hH, RH.TowerLimit.BrandtSystem.F, RH.TowerLimit.BrandtSystem.map_map, RH.TowerLimit.BrandtSystem.G, RH.TowerLimit.BrandtSystem.f, RH.TowerLimit.BrandtSystem.Lim, RH.TowerLimit.BrandtSystem.form_indep, RH.TowerLimit.BrandtSystem.pairAt, RH.TowerLimit.BrandtSystem.pairAt_eq, RH.TowerLimit.BrandtSystem.pairAt_compat, RH.TowerLimit.BrandtSystem.pairLim, RH.TowerLimit.BrandtSystem.pairLim_of, RH.TowerLimit.BrandtSystem.pairLimLin, RH.TowerLimit.BrandtSystem.pairLimLin_compat, RH.TowerLimit.BrandtSystem.limForm, RH.TowerLimit.BrandtSystem.photonLim
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/TowerLimit.lean; laid out at the pin as module Plans.Nov07.TowerLimit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_NaturalHodgeWiring
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Colimit.Module
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Nonempty
import Mathlib.Order.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Directed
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
import Theorems.Thm_RH_NaturalHodgeWiring_FibreMap_brandtForm_ι
import Theorems.Thm_RH_NaturalHodgeWiring_FibreMap_ι_unitPhoton
import Theorems.Thm_RH_NaturalHodgeWiring_brandtForm_symm
import Theorems.Thm_RH_NaturalHodgeWiring_brandtForm_unit_pos
import Theorems.Thm_RH_NaturalHodgeWiring_brandtLevel_hodgeHyp

namespace RH.TowerLimit

section
open Matrix
open RH.NaturalHodgeWiring RH.BrandtTower

/-- A choice of upper bound of two indices of a directed order. -/
noncomputable def ub {ι : Type} [Preorder ι] [IsDirectedOrder ι] (i k : ι) : ι := (exists_ge_ge i k).choose

end

end RH.TowerLimit

namespace RH.TowerLimit

section
open Matrix
open RH.NaturalHodgeWiring RH.BrandtTower

lemma le_ub_left {ι : Type} [Preorder ι] [IsDirectedOrder ι] (i k : ι) : i ≤ ub i k := (exists_ge_ge i k).choose_spec.1

end

end RH.TowerLimit

namespace RH.TowerLimit

section
open Matrix
open RH.NaturalHodgeWiring RH.BrandtTower

lemma le_ub_right {ι : Type} [Preorder ι] [IsDirectedOrder ι] (i k : ι) : k ≤ ub i k :=
  (exists_ge_ge i k).choose_spec.2

end

end RH.TowerLimit

namespace RH.TowerLimit

section
open Matrix
open RH.NaturalHodgeWiring RH.BrandtTower

/-- A directed system of Brandt levels of one prime level `p`, joined by functorial fibre maps: level `i` sits inside
level `j ≥ i` through the scaling map `ι` of the fibre map from `j` to `i`. -/
structure BrandtSystem (p : ℕ) (ι : Type) [Preorder ι] where
  B : ι → BrandtTower p
  hH : ∀ i, 0 < (B i).H
  F : ∀ i j, i ≤ j → FibreMap (B j) (B i)
  map_map : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k) (x : Fin (B i).H → ℂ),
    (F j k hjk).ι ((F i j hij).ι x) = (F i k (hij.trans hjk)).ι x

end

end RH.TowerLimit

namespace RH.TowerLimit.BrandtSystem

section
open Matrix
open RH.NaturalHodgeWiring RH.BrandtTower
variable {p : ℕ} {ι : Type} [Preorder ι] (S : BrandtSystem p ι)

/-- The Brandt module of level `i`. -/
abbrev G (i : ι) : Type := Fin (S.B i).H → ℂ

end

end RH.TowerLimit.BrandtSystem

namespace RH.TowerLimit.BrandtSystem

section
open Matrix
open RH.NaturalHodgeWiring RH.BrandtTower
variable {p : ℕ} {ι : Type} [Preorder ι] (S : BrandtSystem p ι)

/-- The scaling map from level `i` to level `j ≥ i`. -/
noncomputable def f (i j : ι) (h : i ≤ j) : S.G i →ₗ[ℝ] S.G j := (S.F i j h).ι

end

end RH.TowerLimit.BrandtSystem

namespace RH.TowerLimit.BrandtSystem

section
open Matrix
open RH.NaturalHodgeWiring RH.BrandtTower
variable {p : ℕ} {ι : Type} [Preorder ι] (S : BrandtSystem p ι)
variable [DecidableEq ι]

/-- The limit of the Brandt levels: the direct limit of the Brandt modules along the scaling maps. -/
abbrev Lim : Type := Module.DirectLimit S.G S.f

end

end RH.TowerLimit.BrandtSystem

namespace RH.TowerLimit.BrandtSystem

section
open Matrix
open RH.NaturalHodgeWiring RH.BrandtTower
variable {p : ℕ} {ι : Type} [Preorder ι] (S : BrandtSystem p ι)
variable [DecidableEq ι]
variable [IsDirectedOrder ι]

/-- The value of the Brandt form on two vectors of two levels does not depend on the common level they are compared at. -/
lemma form_indep {i k j j' : ι} (hij : i ≤ j) (hkj : k ≤ j) (hij' : i ≤ j') (hkj' : k ≤ j') (a : S.G i) (b : S.G k) :
    brandtForm (S.B j) (S.f i j hij a) (S.f k j hkj b) = brandtForm (S.B j') (S.f i j' hij' a) (S.f k j' hkj' b) := by
  obtain ⟨m, hjm, hj'm⟩ := exists_ge_ge j j'
  rw [← (S.F j m hjm).brandtForm_ι (S.hH j) (S.f i j hij a) (S.f k j hkj b),
    ← (S.F j' m hj'm).brandtForm_ι (S.hH j') (S.f i j' hij' a) (S.f k j' hkj' b)]
  simp only [f, S.map_map]

end

end RH.TowerLimit.BrandtSystem

namespace RH.TowerLimit.BrandtSystem

section
open Matrix
open RH.NaturalHodgeWiring RH.BrandtTower
variable {p : ℕ} {ι : Type} [Preorder ι] (S : BrandtSystem p ι)
variable [DecidableEq ι]
variable [IsDirectedOrder ι]

/-- Pairing a vector of level `i` with the vectors of level `k`, at the chosen common level. -/
noncomputable def pairAt (i : ι) (a : S.G i) (k : ι) : S.G k →ₗ[ℝ] ℝ :=
  (brandtForm (S.B (ub i k)) (S.f i (ub i k) (le_ub_left i k) a)).comp (S.f k (ub i k) (le_ub_right i k))

end

end RH.TowerLimit.BrandtSystem

namespace RH.TowerLimit.BrandtSystem

section
open Matrix
open RH.NaturalHodgeWiring RH.BrandtTower
variable {p : ℕ} {ι : Type} [Preorder ι] (S : BrandtSystem p ι)
variable [DecidableEq ι]
variable [IsDirectedOrder ι]

lemma pairAt_eq (i : ι) (a : S.G i) (k j : ι) (hij : i ≤ j) (hkj : k ≤ j) (b : S.G k) :
    S.pairAt i a k b = brandtForm (S.B j) (S.f i j hij a) (S.f k j hkj b) :=
  S.form_indep _ _ _ _ a b

end

end RH.TowerLimit.BrandtSystem

namespace RH.TowerLimit.BrandtSystem

section
open Matrix
open RH.NaturalHodgeWiring RH.BrandtTower
variable {p : ℕ} {ι : Type} [Preorder ι] (S : BrandtSystem p ι)
variable [DecidableEq ι]
variable [IsDirectedOrder ι]

lemma pairAt_compat (i : ι) (a : S.G i) (k k' : ι) (h : k ≤ k') (b : S.G k) :
    S.pairAt i a k' (S.f k k' h b) = S.pairAt i a k b := by
  rw [S.pairAt_eq i a k' (ub i k') (le_ub_left i k') (le_ub_right i k'),
    S.pairAt_eq i a k (ub i k') (le_ub_left i k') (h.trans (le_ub_right i k'))]
  simp only [f, S.map_map]

end

end RH.TowerLimit.BrandtSystem

namespace RH.TowerLimit.BrandtSystem

section
open Matrix
open RH.NaturalHodgeWiring RH.BrandtTower
variable {p : ℕ} {ι : Type} [Preorder ι] (S : BrandtSystem p ι)
variable [DecidableEq ι]
variable [IsDirectedOrder ι]

/-- Pairing a vector of level `i` with the limit. -/
noncomputable def pairLim (i : ι) (a : S.G i) : S.Lim →ₗ[ℝ] ℝ :=
  Module.DirectLimit.lift ℝ ι S.G S.f (S.pairAt i a) (fun k k' h b => S.pairAt_compat i a k k' h b)

end

end RH.TowerLimit.BrandtSystem

namespace RH.TowerLimit.BrandtSystem

section
open Matrix
open RH.NaturalHodgeWiring RH.BrandtTower
variable {p : ℕ} {ι : Type} [Preorder ι] (S : BrandtSystem p ι)
variable [DecidableEq ι]
variable [IsDirectedOrder ι]

lemma pairLim_of (i : ι) (a : S.G i) (k : ι) (b : S.G k) :
    S.pairLim i a (Module.DirectLimit.of ℝ ι S.G S.f k b) = S.pairAt i a k b := by
  simp [pairLim, Module.DirectLimit.lift_of]

end

end RH.TowerLimit.BrandtSystem

namespace RH.TowerLimit.BrandtSystem

section
open Matrix
open RH.NaturalHodgeWiring RH.BrandtTower
variable {p : ℕ} {ι : Type} [Preorder ι] (S : BrandtSystem p ι)
variable [DecidableEq ι]
variable [IsDirectedOrder ι]

/-- `pairLim i` is linear in its vector. -/
noncomputable def pairLimLin (i : ι) : S.G i →ₗ[ℝ] (S.Lim →ₗ[ℝ] ℝ) where
  toFun := S.pairLim i
  map_add' a a' := by
    refine Module.DirectLimit.hom_ext fun k => LinearMap.ext fun b => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, pairLim_of, pairAt, map_add, LinearMap.add_apply]
  map_smul' c a := by
    refine Module.DirectLimit.hom_ext fun k => LinearMap.ext fun b => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, pairLim_of, pairAt, map_smul, LinearMap.smul_apply,
      RingHom.id_apply]

end

end RH.TowerLimit.BrandtSystem

namespace RH.TowerLimit.BrandtSystem

section
open Matrix
open RH.NaturalHodgeWiring RH.BrandtTower
variable {p : ℕ} {ι : Type} [Preorder ι] (S : BrandtSystem p ι)
variable [DecidableEq ι]
variable [IsDirectedOrder ι]

lemma pairLimLin_compat (i i' : ι) (h : i ≤ i') (a : S.G i) :
    S.pairLimLin i' (S.f i i' h a) = S.pairLimLin i a := by
  refine Module.DirectLimit.hom_ext fun k => LinearMap.ext fun b => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  change S.pairLim i' (S.f i i' h a) (Module.DirectLimit.of ℝ ι S.G S.f k b) =
    S.pairLim i a (Module.DirectLimit.of ℝ ι S.G S.f k b)
  rw [pairLim_of, pairLim_of, S.pairAt_eq i' _ k (ub i' k) (le_ub_left i' k) (le_ub_right i' k),
    S.pairAt_eq i a k (ub i' k) (h.trans (le_ub_left i' k)) (le_ub_right i' k)]
  simp only [f, S.map_map]

end

end RH.TowerLimit.BrandtSystem

namespace RH.TowerLimit.BrandtSystem

section
open Matrix
open RH.NaturalHodgeWiring RH.BrandtTower
variable {p : ℕ} {ι : Type} [Preorder ι] (S : BrandtSystem p ι)
variable [DecidableEq ι]
variable [IsDirectedOrder ι]

/-- **The form of the limit.** The Brandt forms of the levels, glued along the isometric scaling maps. -/
noncomputable def limForm : LinearMap.BilinForm ℝ S.Lim :=
  Module.DirectLimit.lift ℝ ι S.G S.f S.pairLimLin (fun i i' h a => S.pairLimLin_compat i i' h a)

end

end RH.TowerLimit.BrandtSystem

namespace RH.TowerLimit.BrandtSystem

section
open Matrix
open RH.NaturalHodgeWiring RH.BrandtTower
variable {p : ℕ} {ι : Type} [Preorder ι] (S : BrandtSystem p ι)
variable [DecidableEq ι]
variable [IsDirectedOrder ι]
variable [Nonempty ι]

/-- **The photon of the limit**: the unit photon of any level. -/
noncomputable def photonLim : S.Lim :=
  Module.DirectLimit.of ℝ ι S.G S.f (Classical.arbitrary ι) (unitPhoton (S.B (Classical.arbitrary ι)))

end

end RH.TowerLimit.BrandtSystem
