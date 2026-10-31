-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PhotonSector.lean @ 406163015 :: BrandtBridge.Bridge.PhotonSector.cm_char_cusp
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_PhotonSector_cm_char_cusp.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_DualCancel_dualCoeff_char_eq_zero', 'RH_DualCancel_mainCoeff_char'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_PhotonSector_Leta0
import Definitions.Def_RH_DualCancel_Coeffs
import Definitions.Def_RH_PhotonSector_PhotonTower
import Theorems.Thm_RH_DualCancel_dualCoeff_char_eq_zero
import Theorems.Thm_RH_DualCancel_mainCoeff_char
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Filter.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal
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

/-! ## The complex characters cancel -/

end RH.DualCancel

namespace RH

noncomputable section
open Filter Topology ArithmeticFunction

namespace PhotonSector

/-! ## The target `L(η₀, s) = ζ(s)·L(χ₋₃, s)`, from Mathlib -/

/-- **The complex characters are the CM cusp side.** For `c = ψ` with `ψ² ≠ 1`, the dual cancels identically and the
main coefficient is `|G|·Σ_g ψ(g) R(g)`, the coefficient of `L(ψ, s)`; and `Σ_x ψ(x) = 0`, orthogonal to the photon. -/
theorem _root_.P2MW.S_RH_PhotonSector_cm_char_cusp.solution {G : Type*} [AddCommGroup G] [Fintype G] (ψ : AddChar G ℂ) (hψ : ψ * ψ ≠ 1)
    (R : G → ℂ) :
    DualCancel.dualCoeff (fun x => ψ x) R = 0 ∧
      DualCancel.mainCoeff (fun x => ψ x) R = (Fintype.card G : ℂ) * ∑ g, ψ g * R g ∧
      ∑ x, ψ x = 0 := by
  refine ⟨DualCancel.dualCoeff_char_eq_zero ψ hψ R, DualCancel.mainCoeff_char ψ R, ?_⟩
  apply AddChar.sum_eq_zero_of_ne_one
  rintro rfl
  exact hψ (by simp)

end PhotonSector

end

end RH
