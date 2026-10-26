-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Theta.lean @ 406163015 :: BrandtBridge.Theta.ThetaAux.theta_bound
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_Theta_ThetaAux_theta_bound.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_Theta_ThetaAux_a_zero', 'RH_Theta_ThetaAux_exp_term', 'RH_Theta_ThetaAux_norm_le_sq', 'RH_Theta_ThetaAux_rate_pos'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Theta
import Theorems.Thm_RH_Theta_ThetaAux_a_zero
import Theorems.Thm_RH_Theta_ThetaAux_exp_term
import Theorems.Thm_RH_Theta_ThetaAux_norm_le_sq
import Theorems.Thm_RH_Theta_ThetaAux_rate_pos
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UniformSpace.Defs

-- ---- from Theta.lean
namespace RH

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace Theta

/-! ### Auxiliary analysis of the theta functions and the split Mellin integral -/

namespace ThetaAux

open Set

/-- **Exponential decay of the theta function on `[1, ∞)`.** -/
lemma _root_.P2MW.S_RH_Theta_ThetaAux_theta_bound.solution {a : ℕ → ℂ} (hb : ∀ n : ℕ, ‖a n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) {q : ℝ}
    (hq : 0 < q) {t : ℝ} (ht : 1 ≤ t) :
    ‖theta a q t‖ ≤
      (6 * Real.exp (2 * π / Real.sqrt q) *
        ∑' n : ℕ, (n : ℝ) ^ 2 * Real.exp (-(2 * π / Real.sqrt q) * n)) *
        Real.exp (-(2 * π / Real.sqrt q) * t) := by
  set ρ := 2 * π / Real.sqrt q with hρdef
  have hρ : 0 < ρ := rate_pos hq
  have hsum : Summable fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-ρ * n) :=
    Real.summable_pow_mul_exp_neg_nat_mul 2 hρ
  have hterm : ∀ n : ℕ, ‖a n * (Real.exp (-2 * π * n * t / Real.sqrt q) : ℝ)‖ ≤
      (6 * Real.exp ρ * Real.exp (-ρ * t)) * ((n : ℝ) ^ 2 * Real.exp (-ρ * n)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [a_zero hb]; simp only [zero_mul, norm_zero]; positivity
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, exp_term]
      have hexp : Real.exp (-(ρ * t) * n) ≤ Real.exp ρ * Real.exp (-ρ * t) * Real.exp (-ρ * n) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hρ.le (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ht))]
      calc ‖a n‖ * Real.exp (-(ρ * t) * n)
          ≤ (6 * (n : ℝ) ^ 2) * (Real.exp ρ * Real.exp (-ρ * t) * Real.exp (-ρ * n)) :=
            mul_le_mul (norm_le_sq hb n) hexp (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
  have := tsum_of_norm_bounded ((hsum.mul_left (6 * Real.exp ρ * Real.exp (-ρ * t))).hasSum) hterm
  unfold theta
  calc _ ≤ _ := this
    _ = _ := by rw [tsum_mul_left]; ring

end ThetaAux

end Theta

end

end RH
