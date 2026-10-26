-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PontryaginPencil.lean @ 406163015 :: BrandtBridge.Bridge.BrandtTower.pen_cusp_nonneg
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['pen_self_re_eq'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_pen_cusp_nonneg.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_cusp_norm_bound', 'RH_BrandtTower_ip_self_re_eq'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtTower_Pencil
import Definitions.Def_RH_BrandtTower_NegPlaneG
import Definitions.Def_RH_BrandtTower_NegPlane
import Definitions.Def_RH_BrandtTower_GramForm
import Theorems.Thm_RH_BrandtTower_cusp_norm_bound
import Theorems.Thm_RH_BrandtTower_ip_self_re_eq
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from PontryaginPencil.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### 1. The pencil form -/

private lemma pen_self_re_eq (ℓ : ℕ) (w : Fin B.H → ℂ) :
    (B.pen ℓ w w).re = 4 * ℓ * ‖B.toE w‖ ^ 2 - ‖B.toE (B.T ℓ *ᵥ w)‖ ^ 2 := by
  have h1 := B.ip_self_re_eq w
  have h2 := B.ip_self_re_eq (B.T ℓ *ᵥ w)
  have : (B.pen ℓ w w).re = 4 * ℓ * (B.ip w w).re - (B.ip (B.T ℓ *ᵥ w) (B.T ℓ *ᵥ w)).re := by
    simp only [pen, Complex.sub_re]
    have : (4 * (ℓ : ℂ) * B.ip w w).re = 4 * ℓ * (B.ip w w).re := by
      have e : (4 * (ℓ : ℂ)) = ((4 * ℓ : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.re_ofReal_mul]
    rw [this]
  rw [this, h1, h2]

/-! ### 2. Nonnegative on the cusp space -/

/-- **Nonnegative on the cusp hyperplane** (Deligne at the prime `ℓ`). -/
theorem _root_.P2MW.S_RH_BrandtTower_pen_cusp_nonneg.solution (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) : 0 ≤ (B.pen ℓ w w).re := by
  have h := B.cusp_norm_bound ℓ hℓ.pos hℓp w hw
  have hd : (ℓ.divisors.card : ℝ) = 2 := by
    rw [Nat.Prime.divisors hℓ]
    have : ({1, ℓ} : Finset ℕ).card = 2 := Finset.card_pair hℓ.one_lt.ne
    exact_mod_cast this
  rw [hd] at h
  rw [pen_self_re_eq]
  have hs : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt (by positivity)
  have h0 : 0 ≤ ‖B.toE (B.T ℓ *ᵥ w)‖ := norm_nonneg _
  have h2 : ‖B.toE (B.T ℓ *ᵥ w)‖ ^ 2 ≤ (2 * Real.sqrt ℓ * ‖B.toE w‖) ^ 2 :=
    pow_le_pow_left₀ h0 h 2
  have : (2 * Real.sqrt ℓ * ‖B.toE w‖) ^ 2 = 4 * ℓ * ‖B.toE w‖ ^ 2 := by
    rw [mul_pow, mul_pow, hs]; ring
  linarith

/-! ### 3. The photon is an eigenvector at a prime -/

/-! ### 4. Negative on the photon -/

/-! ### 5. Negative planes -/

/-! ### 6. The theorem: one negative square -/

/-! ### 7. Gram matrices -/

/-! ### 8. Hermitian matrices: negative eigenvalues give negative planes -/

end BrandtTower

end

end RH
