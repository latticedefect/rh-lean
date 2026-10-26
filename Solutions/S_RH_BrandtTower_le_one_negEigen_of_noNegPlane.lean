-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PontryaginPencil.lean @ 406163015 :: BrandtBridge.Bridge.BrandtTower.le_one_negEigen_of_noNegPlane
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_le_one_negEigen_of_noNegPlane.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtTower_Pencil
import Definitions.Def_RH_BrandtTower_NegPlaneG
import Definitions.Def_RH_BrandtTower_NegPlane
import Definitions.Def_RH_BrandtTower_GramForm
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.Pi
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Order.Lattice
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

/-! ### 2. Nonnegative on the cusp space -/

/-! ### 3. The photon is an eigenvector at a prime -/

/-! ### 4. Negative on the photon -/

/-! ### 5. Negative planes -/

/-! ### 6. The theorem: one negative square -/

/-! ### 7. Gram matrices -/

/-! ### 8. Hermitian matrices: negative eigenvalues give negative planes -/

/-- **Two negative eigenvalues of a Hermitian matrix give a negative-definite plane** for `matForm M` (spanned by the
two eigenvectors), so `NoNegPlane` for the form means at most one negative eigenvalue. -/
theorem _root_.P2MW.S_RH_BrandtTower_le_one_negEigen_of_noNegPlane.solution {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (hM : M.IsHermitian)
    (h : ∀ u v : Fin m → ℂ, ¬ NegPlaneG (matForm M) u v) :
    ∀ i j, i ≠ j → ¬ (hM.eigenvalues i < 0 ∧ hM.eigenvalues j < 0) := by
  intro i j hij ⟨hi, hj⟩
  set u : Fin m → ℂ := ⇑(hM.eigenvectorBasis i) with hu
  set v : Fin m → ℂ := ⇑(hM.eigenvectorBasis j) with hv
  have hMu : M *ᵥ u = (hM.eigenvalues i : ℂ) • u := hM.mulVec_eigenvectorBasis i
  have hMv : M *ᵥ v = (hM.eigenvalues j : ℂ) • v := hM.mulVec_eigenvectorBasis j
  have hdot : ∀ k l : Fin m, star (⇑(hM.eigenvectorBasis k) : Fin m → ℂ) ⬝ᵥ ⇑(hM.eigenvectorBasis l) =
      if k = l then 1 else 0 := by
    intro k l
    have h1 : inner ℂ (hM.eigenvectorBasis k) (hM.eigenvectorBasis l) = if k = l then 1 else 0 := by
      simpa using hM.eigenvectorBasis.inner_eq_ite k l
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    rw [dotProduct_comm]
    exact h1
  have huu : star u ⬝ᵥ u = 1 := by simpa [hu] using hdot i i
  have hvv : star v ⬝ᵥ v = 1 := by simpa [hv] using hdot j j
  have huv : star u ⬝ᵥ v = 0 := by simpa [hu, hv, hij] using hdot i j
  have hvu : star v ⬝ᵥ u = 0 := by simpa [hu, hv, hij.symm] using hdot j i
  have hform : ∀ a b : ℂ, matForm M (a • u + b • v) (a • u + b • v) =
      (starRingEnd ℂ) a * a * (hM.eigenvalues i : ℂ) + (starRingEnd ℂ) b * b * (hM.eigenvalues j : ℂ) := by
    intro a b
    simp only [matForm, Matrix.mulVec_add, Matrix.mulVec_smul, hMu, hMv, smul_smul, star_add, star_smul,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, huu, hvv, huv, hvu,
      Complex.star_def]
    ring
  have hre : ∀ a b : ℂ, (a, b) ≠ 0 →
      (matForm M (a • u + b • v) (a • u + b • v)).re < 0 := by
    intro a b hab
    rw [hform]
    have hn : 0 < Complex.normSq a + Complex.normSq b := by
      by_contra hc
      apply hab
      have ha : Complex.normSq a = 0 := by linarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b]
      have hb : Complex.normSq b = 0 := by linarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b]
      exact Prod.ext (Complex.normSq_eq_zero.1 ha) (Complex.normSq_eq_zero.1 hb)
    have e : ∀ z : ℂ, (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := fun z => Complex.normSq_eq_conj_mul_self.symm ▸ rfl
    simp only [e, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
    rcases (Complex.normSq_nonneg a).eq_or_lt with ha | ha <;>
    rcases (Complex.normSq_nonneg b).eq_or_lt with hb | hb
    · rw [← ha] at hn; rw [← hb] at hn; simp at hn
    · rw [← ha]; nlinarith
    · rw [← hb]; nlinarith
    · nlinarith
  apply h u v
  refine ⟨?_, hre⟩
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_contra hne
  have hne' : (s, t) ≠ 0 := by
    intro h0; apply hne; exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
  have h1 := hre s t hne'
  rw [hst] at h1
  simp [matForm] at h1

end BrandtTower

end

end RH
