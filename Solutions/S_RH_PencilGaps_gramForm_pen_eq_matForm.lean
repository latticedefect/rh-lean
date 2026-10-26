-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PencilGaps.lean @ 406163015 :: BrandtBridge.Bridge.PencilGaps.gramForm_pen_eq_matForm
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['pen_sum_left', 'pen_sum_right', 'pen_zero_right'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_PencilGaps_gramForm_pen_eq_matForm.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_ip_def', 'RH_BrandtTower_pen_add_left', 'RH_BrandtTower_pen_add_right', 'RH_BrandtTower_pen_smul_left', 'RH_BrandtTower_pen_smul_right', 'RH_BrandtTower_pen_zero_left'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Definitions.Def_RH_BrandtProbe_DualRow
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Definitions.Def_RH_BrandtTower_Pencil
import Definitions.Def_RH_BrandtTower_NegPlaneG
import Definitions.Def_RH_BrandtTower_NegPlane
import Definitions.Def_RH_BrandtTower_GramForm
import Theorems.Thm_RH_BrandtTower_ip_def
import Theorems.Thm_RH_BrandtTower_pen_add_left
import Theorems.Thm_RH_BrandtTower_pen_add_right
import Theorems.Thm_RH_BrandtTower_pen_smul_left
import Theorems.Thm_RH_BrandtTower_pen_smul_right
import Theorems.Thm_RH_BrandtTower_pen_zero_left
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from PencilGaps.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix Filter

namespace PencilGaps
open BrandtTower WeilWindow CMStrip

/-! ## 0. A vector of prescribed Eichler square -/

/-! ## 1. WeilWindow -/

/-! ## 2. WeilParity -/

/-! ## 3. The Π₁ side -/

section PiOne
variable {p : ℕ} (B : BrandtTower p)

private lemma pen_zero_right (ℓ : ℕ) (u : Fin B.H → ℂ) : B.pen ℓ u 0 = 0 := by
  simp [BrandtTower.pen, BrandtTower.ip_def]

private lemma pen_sum_right (ℓ : ℕ) {m : ℕ} (u : Fin B.H → ℂ) (w : Fin m → (Fin B.H → ℂ)) (b : Fin m → ℂ) :
    B.pen ℓ u (∑ j, b j • w j) = ∑ j, b j * B.pen ℓ u (w j) := by
  classical
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simpa using pen_zero_right B ℓ u
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, B.pen_add_right, B.pen_smul_right, ih]

private lemma pen_sum_left (ℓ : ℕ) {m : ℕ} (w : Fin m → (Fin B.H → ℂ)) (a : Fin m → ℂ) (v : Fin B.H → ℂ) :
    B.pen ℓ (∑ i, a i • w i) v = ∑ i, (starRingEnd ℂ) (a i) * B.pen ℓ (w i) v := by
  classical
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simpa using B.pen_zero_left ℓ v
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, B.pen_add_left, B.pen_smul_left, ih]

/-- The Gram form of the pencil is the sesquilinear form of the matrix `(pen ℓ (vecᵢ) (vecⱼ))`. -/
lemma _root_.P2MW.S_RH_PencilGaps_gramForm_pen_eq_matForm.solution (ℓ : ℕ) {m : ℕ} (vec : Fin m → (Fin B.H → ℂ)) :
    ∀ a b : Fin m → ℂ, gramForm (B.pen ℓ) vec a b =
      matForm (Matrix.of fun i j => B.pen ℓ (vec i) (vec j)) a b := by
  intro a b
  simp only [gramForm, matForm, pen_sum_right, pen_sum_left, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Pi.star_apply, Complex.star_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end PiOne

/-! ## 4. HilbertPolya: the Brandt side of Lemma A -/

end PencilGaps

end

end RH
