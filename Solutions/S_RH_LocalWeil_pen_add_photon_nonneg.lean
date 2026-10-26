-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LocalWeil.lean @ 406163015 :: BrandtBridge.Bridge.LocalWeil.pen_add_photon_nonneg
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['cusp_add_photon', 'ip_cusp_photon', 'ip_photon_cusp', 'pen_cusp_photon', 'pen_photon_cusp', 'pen_self_re'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_LocalWeil_pen_add_photon_nonneg.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_T_photon', 'RH_BrandtTower_ip_conj', 'RH_BrandtTower_ip_mulVec_left', 'RH_BrandtTower_ip_photon_photon', 'RH_BrandtTower_ip_smul_right', 'RH_BrandtTower_ip_sub_right', 'RH_BrandtTower_mass_pos', 'RH_BrandtTower_pen_add_left', 'RH_BrandtTower_pen_add_right', 'RH_BrandtTower_pen_conj', 'RH_BrandtTower_pen_cusp_nonneg', 'RH_BrandtTower_pen_photon', 'RH_BrandtTower_pen_smul_left', 'RH_BrandtTower_pen_smul_right'].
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
import Theorems.Thm_RH_BrandtTower_T_photon
import Theorems.Thm_RH_BrandtTower_ip_conj
import Theorems.Thm_RH_BrandtTower_ip_mulVec_left
import Theorems.Thm_RH_BrandtTower_ip_photon_photon
import Theorems.Thm_RH_BrandtTower_ip_smul_right
import Theorems.Thm_RH_BrandtTower_ip_sub_right
import Theorems.Thm_RH_BrandtTower_mass_pos
import Theorems.Thm_RH_BrandtTower_pen_add_left
import Theorems.Thm_RH_BrandtTower_pen_add_right
import Theorems.Thm_RH_BrandtTower_pen_conj
import Theorems.Thm_RH_BrandtTower_pen_cusp_nonneg
import Theorems.Thm_RH_BrandtTower_pen_photon
import Theorems.Thm_RH_BrandtTower_pen_smul_left
import Theorems.Thm_RH_BrandtTower_pen_smul_right
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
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

/-- `pen ℓ u u` is real. -/
private lemma pen_self_re (ℓ : ℕ) (u : Fin B.H → ℂ) : B.pen ℓ u u = ((B.pen ℓ u u).re : ℂ) := by
  have h := B.pen_conj ℓ u u
  exact (Complex.conj_eq_iff_re.1 h).symm

/-! ### 2. Nonnegative on the cusp space -/

/-! ### 3. The photon is an eigenvector at a prime -/

/-! ### 4. Negative on the photon -/

/-! ### 5. Negative planes -/

/-! ### 6. The theorem: one negative square -/

/-! ### 7. Gram matrices -/

/-! ### 8. Hermitian matrices: negative eigenvalues give negative planes -/

end BrandtTower

end

end RH


-- ---- from BrandtTower.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### The Eichler inner product -/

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


-- ---- from LocalWeil.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix
open scoped ComplexOrder

namespace LocalWeil
open BrandtTower WeilWindow BrandtProbe CMStrip

variable {p : ℕ} (B : BrandtTower p)

/-! ### 0. Small inner-product lemmas -/

/-- The cross terms between the cusp space and the photon vanish for `pen ℓ`. -/
private lemma pen_cusp_photon (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (w : Fin B.H → ℂ)
    (hw : B.ip w (photon B.H) = 0) : B.pen ℓ w (photon B.H) = 0 := by
  have h2 : B.ip (B.T ℓ *ᵥ w) (photon B.H) = 0 := by
    rw [ip_mulVec_left, B.T_photon ℓ hℓ hℓp, ip_smul_right, hw, mul_zero]
  simp [pen, B.T_photon ℓ hℓ hℓp, ip_smul_right, hw, h2]

private lemma pen_photon_cusp (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) : B.pen ℓ (photon B.H) w = 0 := by
  have h : B.ip w (photon B.H) = 0 := by rw [← ip_conj, hw, map_zero]
  rw [← pen_conj, pen_cusp_photon B ℓ hℓ hℓp w h, map_zero]

/-! ### 1. Pole-paid positivity -/

/-- **Pole-paid positivity at the level.** For every `u`, the pencil form plus the pole payment
`(ℓ−1)² |⟪𝟙, u⟫|² / ⟪𝟙, 𝟙⟫` is nonnegative. -/
theorem _root_.P2MW.S_RH_LocalWeil_pen_add_photon_nonneg.solution (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    (u : Fin B.H → ℂ) :
    0 ≤ (B.pen ℓ u u).re + ((ℓ : ℝ) - 1) ^ 2 * ‖B.ip (photon B.H) u‖ ^ 2 / B.mass := by
  have hm : (0 : ℝ) < B.mass := B.mass_pos hH
  set a := B.photonCoeff u with ha
  set c := B.cusp u with hcdef
  have hu : u = c + a • photon B.H := B.cusp_add_photon u
  have hc : B.ip (photon B.H) c = 0 := B.ip_photon_cusp hH u
  have hc' : B.ip c (photon B.H) = 0 := B.ip_cusp_photon hH u
  have h1 := B.pen_cusp_nonneg ℓ hℓ hℓp c hc
  have hexp : B.pen ℓ u u = B.pen ℓ c c +
      (starRingEnd ℂ) a * a * B.pen ℓ (photon B.H) (photon B.H) := by
    calc B.pen ℓ u u = B.pen ℓ (c + a • photon B.H) (c + a • photon B.H) := by rw [← hu]
      _ = _ := by
        simp only [pen_add_left, pen_add_right, pen_smul_left, pen_smul_right,
          pen_cusp_photon B ℓ hℓ hℓp c hc', pen_photon_cusp B ℓ hℓ hℓp c hc]
        ring
  have hP := B.pen_photon ℓ hℓ hℓp
  have hPc := B.pen_self_re ℓ (photon B.H)
  have hna : Complex.normSq a = ‖B.ip (photon B.H) u‖ ^ 2 / B.mass ^ 2 := by
    rw [ha, photonCoeff, Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq]
    ring
  have hre : ((starRingEnd ℂ) a * a * B.pen ℓ (photon B.H) (photon B.H)).re =
      Complex.normSq a * (-((ℓ : ℝ) - 1) ^ 2 * B.mass) := by
    rw [← Complex.normSq_eq_conj_mul_self, hPc, ← Complex.ofReal_mul, Complex.ofReal_re, hP]
  rw [hexp, Complex.add_re, hre, hna]
  have e : ‖B.ip (photon B.H) u‖ ^ 2 / B.mass ^ 2 * (-((ℓ : ℝ) - 1) ^ 2 * B.mass) =
      -(((ℓ : ℝ) - 1) ^ 2 * ‖B.ip (photon B.H) u‖ ^ 2 / B.mass) := by
    field_simp
  rw [e]
  linarith

/-! ### 2. The Fricke-odd sector and photon-free vectors -/

/-! ### 3. The Hecke relation at a prime `ℓ ∤ p` -/

/-! ### 3b. The pencil Gram of a Hecke orbit is a local Weil (Chebyshev) form -/

section Orbit
variable {ℓ : ℕ}

/-! ### 4. Positivity of the orbit Gram matrix -/

/-! ### 5. The named recipe: Fricke-parity Gram (a definition, not a theorem) -/

end Orbit

end LocalWeil

end

end RH
