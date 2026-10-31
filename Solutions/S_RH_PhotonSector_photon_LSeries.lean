-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PhotonSector.lean @ 406163015 :: BrandtBridge.Bridge.PhotonSector.photon_LSeries
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_PhotonSector_photon_LSeries.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_PhotonSector_Leta0
import Definitions.Def_RH_DualCancel_Coeffs
import Definitions.Def_RH_PhotonSector_PhotonTower
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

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

/-- **The photon's complex-time evolution is `ζ(s) ζ(s − 1)`.** The photon (the constant vector) has
Hecke eigenvalues `σ₁(n)`, and `Σ σ₁(n) n^{−s} = ζ(s) ζ(s−1)` on `Re s > 2`. -/
theorem _root_.P2MW.S_RH_PhotonSector_photon_LSeries.solution {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n => ((sigma 1 n : ℕ) : ℂ)) s = riemannZeta s * riemannZeta (s - 1) := by
  have h1 : 1 < s.re := by linarith
  have h2 : 1 < (s - 1).re := by simp; linarith
  have hzc : ⇑(zeta : ArithmeticFunction ℂ) = fun n => ((zeta n : ℕ) : ℂ) := by
    funext n; simp [natCoe_apply]
  have hσ : (fun n => ((sigma 1 n : ℕ) : ℂ)) =
      ⇑((zeta : ArithmeticFunction ℂ) * ((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) := by
    funext n
    rw [← natCoe_mul, ← zeta_mul_pow_eq_sigma]
    simp [natCoe_apply]
  have hz : LSeriesSummable ⇑(zeta : ArithmeticFunction ℂ) s := by
    rw [hzc]; exact LSeriesSummable_zeta_iff.mpr h1
  have hpow_term : ∀ n : ℕ, LSeries.term ⇑((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) s n =
      LSeries.term (fun n => ((zeta n : ℕ) : ℂ)) (s - 1) n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne']
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp [natCoe_apply, zeta_apply, hn.ne', Complex.cpow_sub _ _ hn0, Complex.cpow_one]
  have hpL : LSeries ⇑((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) s = riemannZeta (s - 1) := by
    rw [LSeries, tsum_congr hpow_term, ← LSeries]
    exact LSeries_zeta_eq_riemannZeta h2
  have hps : LSeriesSummable ⇑((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) s := by
    have := LSeriesSummable_zeta_iff.mpr h2
    unfold LSeriesSummable at this ⊢
    exact (summable_congr hpow_term).mpr this
  rw [hσ, LSeries_mul' hz hps, hpL, hzc, LSeries_zeta_eq_riemannZeta h1]

end PhotonSector

end

end RH
