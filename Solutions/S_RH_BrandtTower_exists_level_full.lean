-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelFull.lean @ 677706748 :: BrandtBridge.Bridge.BrandtTower.exists_level_full
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_exists_level_full.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_exists_cusp_spectral_data_full'].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Theorems.Thm_RH_BrandtTower_exists_cusp_spectral_data_full
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from LevelFull.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-- **O0.8** A `CMWindow.Level` whose coefficients are the pairings of a cusp vector `P` of mass `6` at every `n ≥ 1`,
with coefficient `0` at `n = 0` (`Level.deligne` forces `lam f 0 = 0`). -/
theorem _root_.P2MW.S_RH_BrandtTower_exists_level_full.solution (hH : 0 < B.H) (P : Fin B.H → ℂ) (hP : B.ip (photon B.H) P = 0)
    (hmass : (B.ip P P).re = 6) :
    ∃ L : CMWindow.Level, L.coeff 0 = 0 ∧ ∀ n, 0 < n → L.coeff n = B.ip P (B.T n *ᵥ P) := by
  classical
  obtain ⟨m, w, lam, hw0, hsum, hl1, hdel, hpair⟩ := B.exists_cusp_spectral_data_full hH P hP
  let lam' : Fin m → ℕ → ℝ := fun f n => if 0 < n then lam f n else 0
  refine ⟨{ iota := Fin m
            w := w
            w_nonneg := hw0
            mass := by rw [hsum, hmass]
            lam := lam'
            lam_one := fun f => by
              simp only [lam', if_pos Nat.one_pos]
              exact hl1 f
            deligne := fun f n => by
              by_cases h : 0 < n
              · simp only [lam', if_pos h]
                exact hdel f n h
              · simp only [lam', if_neg h, abs_zero]
                positivity }, ?_, ?_⟩
  · show ∑ f, ((w f : ℝ) : ℂ) * ((lam' f 0 : ℝ) : ℂ) = 0
    simp [lam']
  · intro n hn0
    rw [hpair n hn0]
    show ∑ f, ((w f : ℝ) : ℂ) * ((lam' f n : ℝ) : ℂ) = _
    simp only [lam', if_pos hn0]
    push_cast
    rfl

end BrandtTower

end

end RH
