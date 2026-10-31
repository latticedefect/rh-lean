-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PhotonSector.lean @ 406163015 :: BrandtBridge.Bridge.PhotonSector.riemannHypothesis_of_photonTower
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['riemannHypothesis_of_zeta_ne_zero'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_PhotonSector_riemannHypothesis_of_photonTower.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_Hurwitz_hurwitz_ne_zero_local', 'RH_PhotonSector_Leta0_ne_zero_of_one_lt_re', 'RH_PhotonSector_regularizedL_eq'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_PhotonSector_Leta0
import Definitions.Def_RH_DualCancel_Coeffs
import Definitions.Def_RH_PhotonSector_PhotonTower
import Theorems.Thm_RH_Hurwitz_hurwitz_ne_zero_local
import Theorems.Thm_RH_PhotonSector_Leta0_ne_zero_of_one_lt_re
import Theorems.Thm_RH_PhotonSector_regularizedL_eq
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

-- ---- from Hurwitz.lean
namespace RH

noncomputable section
open Filter Topology Metric

namespace Hurwitz

/-- `ζ ≠ 0` on `Re s > ½` gives Mathlib's `RiemannHypothesis`. Proved from the functional equation (the
OpenAI tree reached this through its `DeBruijnLadder`). -/
private theorem riemannHypothesis_of_zeta_ne_zero (hzf : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) :
    RiemannHypothesis := by
  intro s hs htriv hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs0 : s ≠ 0 := by
      intro h0; rw [h0, riemannZeta_zero] at hs; norm_num at hs
    have hn : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
      intro n h
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hfe := riemannZeta_one_sub (s := 1 - s) hn (by intro h; apply hs0; linear_combination -h)
    rw [sub_sub_cancel] at hfe
    have hre : 1 / 2 < (1 - s).re := by simp; linarith
    have hζ := hzf _ hre
    rw [hfe] at hs
    have hG : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hn
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have h3 : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) ≠ 0 := by
      apply (Complex.cpow_ne_zero_iff_of_exponent_ne_zero ?_).mpr
      · exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    have hc : Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) = 0 := by
      rcases mul_eq_zero.mp hs with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact absurd h h2
            · exact absurd h h3
          · exact absurd h hG
        · exact h
      · exact absurd h hζ
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsk : s = -2 * (k : ℂ) := by
      have : (Real.pi : ℂ) * (1 - s) = (Real.pi : ℂ) * (2 * k + 1) := by linear_combination 2 * hk
      have := mul_left_cancel₀ hpi this
      linear_combination -this
    have hk0 : (0 : ℤ) ≤ k := by
      have := congrArg Complex.re hsk
      simp at this
      by_contra hkn
      have hk1 : k ≤ -1 := by omega
      have : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
      linarith
    rcases hk0.eq_or_lt with h | h
    · apply hs0; rw [hsk, ← h]; simp
    · apply htriv
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk0
      refine ⟨m - 1, ?_⟩
      have hm1 : 1 ≤ m := by omega
      rw [hsk, hm]
      have : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
        rw [Nat.cast_sub hm1]; simp
      rw [this]; push_cast; ring
  · exact hzf s (by linarith) hs

end Hurwitz

end

end RH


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
open Hurwitz

/-! ## The target `L(η₀, s) = ζ(s)·L(χ₋₃, s)`, from Mathlib -/

/-- **The frame: an eventually zero-free photon tower gives RH.** -/
theorem _root_.P2MW.S_RH_PhotonSector_riemannHypothesis_of_photonTower.solution (T : PhotonTower) (hzf : T.LocallyZeroFree) :
    RiemannHypothesis := by
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have h21 : (2 : ℂ) ≠ 1 := by norm_num
  have hreg2 : regularizedL 2 ≠ 0 := by
    rw [regularizedL_eq h21]
    exact mul_ne_zero (by norm_num) (Leta0_ne_zero_of_one_lt_re (by norm_num))
  have hreg := hurwitz_ne_zero_local hU hUc T.analytic hzf T.converges
    (z₁ := 2) (by show (1 / 2 : ℝ) < (2 : ℂ).re; norm_num) hreg2
  apply riemannHypothesis_of_zeta_ne_zero
  intro s hs
  by_cases h1 : s = 1
  · simpa [h1] using riemannZeta_one_ne_zero
  have hR := hreg s hs
  rw [regularizedL_eq h1] at hR
  have hH : Leta0 s ≠ 0 := (mul_ne_zero_iff.mp hR).2
  exact (mul_ne_zero_iff.mp hH).1

end PhotonSector

end

end RH
