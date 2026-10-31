-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PhotonSector.lean @ 406163015 :: BrandtBridge.Bridge.DualCancel.sum_mul_char_eq_zero_of_antisymm
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_DualCancel_sum_mul_char_eq_zero_of_antisymm.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_DualCancel_sum_B_mul_char'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_PhotonSector_Leta0
import Definitions.Def_RH_DualCancel_Coeffs
import Definitions.Def_RH_PhotonSector_PhotonTower
import Theorems.Thm_RH_DualCancel_sum_B_mul_char
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

-- ---- from PhotonSector.lean
/-! ## `DualCancel` (ported verbatim)

# Which characters a CM vector can carry with its dual cancelled; ζ lives in the photon (2026-10-20)

`G` is the class group `Pic(O_c)` (written additively), and the CM points form a `G`-torsor. A vector on
the CM orbit is `c : G → ℂ`. On the CM window, `#Hom_n(E_x, E_y) = R(y − x)` depends only on the class
difference, with `R(−g) = R(g)`. Frobenius (the Atkin–Lehner `W`) acts on the CM points by `x ↦ −x`. So
the level's main and dual coefficients on the window are
`S = Σ_{x,y} c̄(x) c(y) R(y − x)` and `D = Σ_{x,y} c̄(x) c(−y) R(y − x)`.

* `mainCoeff_eq`, `dualCoeff_eq`: `S = Σ_g A(g) R(g)` and `D = Σ_g B(g) R(g)`, where
  `A(g) = Σ_x c̄(x) c(x + g)` and `B(g) = Σ_x c̄(x) c(−(x + g))`.
* `dualCoeff_eq_zero_of_antisymm`: if `B` is odd, the dual vanishes for every symmetric `R`.
* **The real-character obstruction** (`sum_mul_char_eq_zero_of_antisymm`,
  `main_weight_real_char_eq_zero`). If the dual cancels, then `Σ_x c(x) χ(x) = 0` for every real
  character `χ`, so `S` carries no weight on `χ`. For the trivial character, `Σ_x c(x) = 0`. A CM vector
  with cancelled dual therefore cannot reach `ζ_K` or any real-character L-function. `ζ` has to come
  from outside the CM cusp vectors: from the photon (Eisenstein) sector, whose L-function is `ζ(s)ζ(s−1)`.
* **The complex characters cancel** (`B_char_eq_zero`, `dualCoeff_char_eq_zero`, `mainCoeff_char`). For
  `c = ψ` a character with `ψ² ≠ 1`, `B ≡ 0` and `S = |G| Σ_g ψ(g) R(g)`. This is the cubic ring class
  case, measured exactly (`D(n) = 0` on the window at `p = 5003, 20021, 50021`).
-/

namespace RH.DualCancel

open scoped ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **The real-character obstruction.** If the dual cancels, the vector has no component on any real
character: `Σ_x c(x) χ(x) = 0`. -/
theorem _root_.P2MW.S_RH_DualCancel_sum_mul_char_eq_zero_of_antisymm.solution (c : G → ℂ) (hB : ∀ g, B c (-g) = -B c g)
    (χ : AddChar G ℂ) (hχ : ∀ g, χ (-g) = χ g) : ∑ x, c x * χ x = 0 := by
  have hzero : ∑ g, B c g * χ g = 0 := by
    have h : ∑ g, B c g * χ g = ∑ g, B c (-g) * χ (-g) :=
      (Fintype.sum_equiv (Equiv.neg G) _ _ (fun g => by simp)).symm
    have h2 : ∑ g, B c (-g) * χ (-g) = -∑ g, B c g * χ g := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun g _ => by rw [hB, hχ]; ring)
    have : ∑ g, B c g * χ g = -∑ g, B c g * χ g := h.trans h2
    linear_combination this / 2
  rw [sum_B_mul_char c χ hχ] at hzero
  rcases mul_eq_zero.mp hzero with h | h
  · exact (map_eq_zero (starRingEnd ℂ)).mp h
  · exact h

/-! ## The complex characters cancel -/

end RH.DualCancel

namespace RH

noncomputable section
open Filter Topology ArithmeticFunction

namespace PhotonSector

/-! ## The target `L(η₀, s) = ζ(s)·L(χ₋₃, s)`, from Mathlib -/

end PhotonSector

end

end RH
