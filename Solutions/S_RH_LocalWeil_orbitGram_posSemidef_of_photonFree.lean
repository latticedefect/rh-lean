-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LocalWeil.lean @ 406163015 :: BrandtBridge.Bridge.LocalWeil.orbitGram_posSemidef_of_photonFree
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['ip_photon_T_cusp', 'ip_photon_orbit', 'ip_sum_smul_right', 'pen_self_im'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_LocalWeil_orbitGram_posSemidef_of_photonFree.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_ip_add_right', 'RH_BrandtTower_ip_def', 'RH_BrandtTower_ip_photon_mulVec_cusp', 'RH_BrandtTower_ip_smul_right', 'RH_BrandtTower_pen_conj', 'RH_BrandtTower_pen_cusp_nonneg', 'RH_PencilGaps_gramForm_pen_eq_matForm'].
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
import Theorems.Thm_RH_BrandtTower_ip_add_right
import Theorems.Thm_RH_BrandtTower_ip_def
import Theorems.Thm_RH_BrandtTower_ip_photon_mulVec_cusp
import Theorems.Thm_RH_BrandtTower_ip_smul_right
import Theorems.Thm_RH_BrandtTower_pen_conj
import Theorems.Thm_RH_BrandtTower_pen_cusp_nonneg
import Theorems.Thm_RH_PencilGaps_gramForm_pen_eq_matForm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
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

private lemma pen_self_im (ℓ : ℕ) (u : Fin B.H → ℂ) : (B.pen ℓ u u).im = 0 := by
  have h := B.pen_conj ℓ u u
  exact Complex.conj_eq_iff_im.1 h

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


-- ---- from LocalWeil.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix
open scoped ComplexOrder

namespace LocalWeil
open BrandtTower PencilGaps WeilWindow BrandtProbe CMStrip

variable {p : ℕ} (B : BrandtTower p)

/-! ### 0. Small inner-product lemmas -/

private lemma ip_sum_smul_right {m : ℕ} (u : Fin B.H → ℂ) (a : Fin m → ℂ) (w : Fin m → (Fin B.H → ℂ)) :
    B.ip u (∑ i, a i • w i) = ∑ i, a i * B.ip u (w i) := by
  classical
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [ip_def]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ip_add_right, ip_smul_right, ih]

/-! ### 1. Pole-paid positivity -/

/-! ### 2. The Fricke-odd sector and photon-free vectors -/

/-! ### 3. The Hecke relation at a prime `ℓ ∤ p` -/

/-! ### 3b. The pencil Gram of a Hecke orbit is a local Weil (Chebyshev) form -/

section Orbit
variable {ℓ : ℕ}

/-! ### 4. Positivity of the orbit Gram matrix -/

/-- The cusp space is `T`-stable: `⟪𝟙, v⟫ = 0 ⟹ ⟪𝟙, T n v⟫ = 0` for `n` prime to the level (the photon eigenvalue is
`σ₁(n)`). -/
private lemma ip_photon_T_cusp (n : ℕ) (hn : Nat.Coprime n p) (v : Fin B.H → ℂ) (hv : B.ip (photon B.H) v = 0) :
    B.ip (photon B.H) (B.T n *ᵥ v) = 0 :=
  B.ip_photon_mulVec_cusp n hn v hv

/-- Every `T(ℓ^j) v` of a photon-free `v` is photon-free. -/
private lemma ip_photon_orbit (ℓ : ℕ) (hℓp : Nat.Coprime ℓ p) (v : Fin B.H → ℂ) (hv : B.ip (photon B.H) v = 0)
    (j : ℕ) : B.ip (photon B.H) (B.T (ℓ ^ j) *ᵥ v) = 0 :=
  ip_photon_T_cusp B _ (Nat.Coprime.pow_left j hℓp) v hv

/-- **The orbit Gram matrix of a photon-free vector is positive semidefinite** (η rows: `⟪𝟙, v⟫ = 0`). The matrix is
`(pen ℓ (T(ℓ^j) v) (T(ℓ^k) v))_{j,k<m}`. -/
theorem _root_.P2MW.S_RH_LocalWeil_orbitGram_posSemidef_of_photonFree.solution (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p)
    (v : Fin B.H → ℂ) (hv : B.ip (photon B.H) v = 0) (m : ℕ) :
    (Matrix.of fun j k : Fin m => B.pen ℓ (B.T (ℓ ^ (j : ℕ)) *ᵥ v) (B.T (ℓ ^ (k : ℕ)) *ᵥ v)).PosSemidef := by
  set M : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun j k : Fin m => B.pen ℓ (B.T (ℓ ^ (j : ℕ)) *ᵥ v) (B.T (ℓ ^ (k : ℕ)) *ᵥ v) with hMdef
  have hH : M.IsHermitian := by
    ext i j
    simp [hMdef, Matrix.conjTranspose_apply, B.pen_conj]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun a => ?_
  have hform : star a ⬝ᵥ (M *ᵥ a) =
      B.pen ℓ (∑ i, a i • (B.T (ℓ ^ (i : ℕ)) *ᵥ v)) (∑ i, a i • (B.T (ℓ ^ (i : ℕ)) *ᵥ v)) := by
    have := gramForm_pen_eq_matForm B ℓ (fun i : Fin m => B.T (ℓ ^ (i : ℕ)) *ᵥ v) a a
    rw [matForm] at this
    exact this.symm
  rw [hform]
  set w : Fin B.H → ℂ := ∑ i, a i • (B.T (ℓ ^ (i : ℕ)) *ᵥ v) with hw
  have hwp : B.ip (photon B.H) w = 0 := by
    rw [hw, ip_sum_smul_right]
    exact Finset.sum_eq_zero fun i _ => by rw [ip_photon_orbit B ℓ hℓp v hv, mul_zero]
  have h1 := B.pen_cusp_nonneg ℓ hℓ hℓp w hwp
  rw [Complex.nonneg_iff]
  exact ⟨h1, (B.pen_self_im ℓ w).symm⟩

/-! ### 5. The named recipe: Fricke-parity Gram (a definition, not a theorem) -/

end Orbit

end LocalWeil

end

end RH
