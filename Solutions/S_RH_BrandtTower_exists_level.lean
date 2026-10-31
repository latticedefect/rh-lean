-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Spectral.lean @ 406163015 :: BrandtBridge.Bridge.BrandtTower.exists_level
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_exists_level.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_exists_cusp_spectral_data'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Theorems.Thm_RH_BrandtTower_exists_cusp_spectral_data
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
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

-- ---- from Spectral.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-- **O2.2** A `CMWindow.Level` whose coefficients are the pairings of `P`, when the cusp mass is `6`. The eigenvalues at
indices not coprime to `p` (and at `0`) may be set to anything satisfying `Level.deligne`, e.g. `0`. -/
theorem _root_.P2MW.S_RH_BrandtTower_exists_level.solution (hH : 0 < B.H) (P : Fin B.H → ℂ) (hP : B.ip (photon B.H) P = 0)
    (hmass : (B.ip P P).re = 6) :
    ∃ L : CMWindow.Level, ∀ n, 0 < n → Nat.Coprime n p → L.coeff n = B.ip P (B.T n *ᵥ P) := by
  classical
  obtain ⟨m, w, lam, hw0, hsum, hl1, hdel, hpair⟩ := B.exists_cusp_spectral_data hH P hP
  let lam' : Fin m → ℕ → ℝ := fun f n => if 0 < n ∧ Nat.Coprime n p then lam f n else 0
  refine ⟨{ iota := Fin m
            w := w
            w_nonneg := hw0
            mass := by rw [hsum, hmass]
            lam := lam'
            lam_one := fun f => by
              have h1 : 0 < 1 ∧ Nat.Coprime 1 p := ⟨Nat.one_pos, Nat.coprime_one_left p⟩
              simp only [lam', if_pos h1]
              exact hl1 f
            deligne := fun f n => by
              by_cases h : 0 < n ∧ Nat.Coprime n p
              · simp only [lam', if_pos h]
                exact hdel f n h.1 h.2
              · simp only [lam', if_neg h, abs_zero]
                positivity }, ?_⟩
  intro n hn0 hn
  have h : 0 < n ∧ Nat.Coprime n p := ⟨hn0, hn⟩
  rw [hpair n hn0 hn]
  show ∑ f, ((w f : ℝ) : ℂ) * ((lam' f n : ℝ) : ℂ) = _
  simp only [lam', if_pos h]
  push_cast
  rfl

end BrandtTower

end

end RH
