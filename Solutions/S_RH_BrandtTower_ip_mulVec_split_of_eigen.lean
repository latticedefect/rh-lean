-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelFull.lean @ 406163015 :: BrandtBridge.Bridge.BrandtTower.ip_mulVec_split_of_eigen
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['cusp_add_photon', 'ip_add_left', 'ip_cusp_photon', 'ip_photon_cusp'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_ip_mulVec_split_of_eigen.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_ip_add_right', 'RH_BrandtTower_ip_conj', 'RH_BrandtTower_ip_def', 'RH_BrandtTower_ip_mulVec_left', 'RH_BrandtTower_ip_photon_photon', 'RH_BrandtTower_ip_smul_left', 'RH_BrandtTower_ip_smul_right', 'RH_BrandtTower_ip_sub_right', 'RH_BrandtTower_mass_pos'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Theorems.Thm_RH_BrandtTower_ip_add_right
import Theorems.Thm_RH_BrandtTower_ip_conj
import Theorems.Thm_RH_BrandtTower_ip_def
import Theorems.Thm_RH_BrandtTower_ip_mulVec_left
import Theorems.Thm_RH_BrandtTower_ip_photon_photon
import Theorems.Thm_RH_BrandtTower_ip_smul_left
import Theorems.Thm_RH_BrandtTower_ip_smul_right
import Theorems.Thm_RH_BrandtTower_ip_sub_right
import Theorems.Thm_RH_BrandtTower_mass_pos
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from BrandtTower.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### The Eichler inner product -/

private lemma ip_add_left (u v w : Fin B.H → ℂ) : B.ip (u + v) w = B.ip u w + B.ip v w := by
  simp only [ip_def, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-! ### Self-adjointness and the photon -/

/-! ### The exact photon/cusp split -/

private lemma ip_photon_cusp (hH : 0 < B.H) (v : Fin B.H → ℂ) : B.ip (photon B.H) (B.cusp v) = 0 := by
  have hm : (B.mass : ℂ) ≠ 0 := by exact_mod_cast (B.mass_pos hH).ne'
  simp only [cusp, ip_sub_right, ip_smul_right, ip_photon_photon, photonCoeff]
  rw [div_mul_cancel₀ _ hm, sub_self]

private lemma ip_cusp_photon (hH : 0 < B.H) (v : Fin B.H → ℂ) : B.ip (B.cusp v) (photon B.H) = 0 := by
  rw [← ip_conj, ip_photon_cusp B hH, map_zero]

private lemma cusp_add_photon (v : Fin B.H → ℂ) : v = B.cusp v + B.photonCoeff v • photon B.H := by
  simp [cusp]

/-! ### The Chebyshev bound for a symmetric operator (real-variable and spectral parts) -/

/-! ### Transport to Mathlib's Euclidean space -/

end BrandtTower

end

end RH


-- ---- from LevelFull.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-- The exact split with an arbitrary real photon eigenvalue `c` in place of `σ₁(n)`. -/
theorem _root_.P2MW.S_RH_BrandtTower_ip_mulVec_split_of_eigen.solution (hH : 0 < B.H) (n : ℕ) (c : ℝ)
    (hc : B.T n *ᵥ photon B.H = ((c : ℝ) : ℂ) • photon B.H) (v : Fin B.H → ℂ) :
    B.ip v (B.T n *ᵥ v) =
      ((c * ‖B.ip (photon B.H) v‖ ^ 2 / B.mass : ℝ) : ℂ) +
        B.ip (B.cusp v) (B.T n *ᵥ B.cusp v) := by
  have hm : (B.mass : ℂ) ≠ 0 := by exact_mod_cast (B.mass_pos hH).ne'
  have hPT : ∀ u : Fin B.H → ℂ, B.ip (photon B.H) (B.T n *ᵥ u) = (c : ℂ) * B.ip (photon B.H) u := by
    intro u
    rw [← ip_mulVec_left, hc, ip_smul_left, Complex.conj_ofReal]
  have hTP : ∀ u : Fin B.H → ℂ, B.ip u (B.T n *ᵥ photon B.H) = (c : ℂ) * B.ip u (photon B.H) := by
    intro u
    rw [hc, ip_smul_right]
  set a := B.photonCoeff v with ha
  set c' := B.cusp v with hc'
  have hv : v = c' + a • photon B.H := B.cusp_add_photon v
  have hTv : B.T n *ᵥ v = B.T n *ᵥ c' + a • (B.T n *ᵥ photon B.H) := by
    rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul]
  have h1 : B.ip c' (photon B.H) = 0 := B.ip_cusp_photon hH v
  have h2 : B.ip (photon B.H) c' = 0 := B.ip_photon_cusp hH v
  calc B.ip v (B.T n *ᵥ v)
      = B.ip (c' + a • photon B.H) (B.T n *ᵥ c' + a • (B.T n *ᵥ photon B.H)) := by rw [← hTv, ← hv]
    _ = B.ip c' (B.T n *ᵥ c') + a * B.ip c' (B.T n *ᵥ photon B.H)
          + (starRingEnd ℂ) a * B.ip (photon B.H) (B.T n *ᵥ c')
          + (starRingEnd ℂ) a * (a * B.ip (photon B.H) (B.T n *ᵥ photon B.H)) := by
        simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right]
        ring
    _ = B.ip c' (B.T n *ᵥ c') + (starRingEnd ℂ) a * a * (c : ℂ) * (B.mass : ℂ) := by
        rw [hTP, hPT, hPT, h1, h2, ip_photon_photon]
        ring
    _ = ((c * ‖B.ip (photon B.H) v‖ ^ 2 / B.mass : ℝ) : ℂ) + B.ip c' (B.T n *ᵥ c') := by
        have : (starRingEnd ℂ) a * a = ((‖B.ip (photon B.H) v‖ ^ 2 / B.mass ^ 2 : ℝ) : ℂ) := by
          rw [ha, photonCoeff, Complex.conj_mul']
          push_cast
          rw [Complex.norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (B.mass_pos hH)]
          push_cast
          ring
        rw [this]
        push_cast
        field_simp
        ring

end BrandtTower

end

end RH
