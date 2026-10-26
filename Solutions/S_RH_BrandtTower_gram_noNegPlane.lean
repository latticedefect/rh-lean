-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PontryaginPencil.lean @ 406163015 :: BrandtBridge.Bridge.BrandtTower.gram_noNegPlane
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['gram_comb'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_gram_noNegPlane.solution`;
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.Basic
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

private lemma gram_comb {V : Type*} [AddCommGroup V] [Module ℂ V] {m : ℕ} (vec : Fin m → V)
    (a b : Fin m → ℂ) (c d : ℂ) :
    ∑ i, (c • a + d • b) i • vec i = c • ∑ i, a i • vec i + d • ∑ i, b i • vec i := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib,
    Finset.smul_sum]

/-- **Gram matrices inherit the bound.** If `f` (with `f 0 0 = 0`; this hypothesis is needed, otherwise a constant
negative `f` on the zero family is a counterexample) has no negative-definite plane, then neither does the Gram form of
any finite family. -/
theorem _root_.P2MW.S_RH_BrandtTower_gram_noNegPlane.solution {V : Type*} [AddCommGroup V] [Module ℂ V] (f : V → V → ℂ) (h0 : f 0 0 = 0)
    (hf : ∀ u v : V, ¬ NegPlaneG f u v) {m : ℕ} (vec : Fin m → V) :
    ∀ a b : Fin m → ℂ, ¬ NegPlaneG (gramForm f vec) a b := by
  intro a b ⟨hind, hneg⟩
  set A := ∑ i, a i • vec i with hA
  set Bv := ∑ i, b i • vec i with hBv
  have hcomb : ∀ c d : ℂ, gramForm f vec (c • a + d • b) (c • a + d • b) =
      f (c • A + d • Bv) (c • A + d • Bv) := by
    intro c d
    simp only [gramForm, gram_comb]
    rfl
  apply hf A Bv
  refine ⟨?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    by_contra hne
    have hne' : (s, t) ≠ 0 := by
      intro h; apply hne; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have := hneg s t hne'
    rw [hcomb, hst, h0] at this
    simp at this
  · intro c d hcd
    have := hneg c d hcd
    rwa [hcomb] at this

/-! ### 8. Hermitian matrices: negative eigenvalues give negative planes -/

end BrandtTower

end

end RH
