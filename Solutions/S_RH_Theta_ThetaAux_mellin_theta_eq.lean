-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Theta.lean @ 406163015 :: BrandtBridge.Theta.ThetaAux.mellin_theta_eq
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['summable_term'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_Theta_ThetaAux_mellin_theta_eq.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_Theta_ThetaAux_a_zero', 'RH_Theta_ThetaAux_exp_term', 'RH_Theta_ThetaAux_norm_le_sq', 'RH_Theta_ThetaAux_rate_pos'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Theta
import Theorems.Thm_RH_Theta_ThetaAux_a_zero
import Theorems.Thm_RH_Theta_ThetaAux_exp_term
import Theorems.Thm_RH_Theta_ThetaAux_norm_le_sq
import Theorems.Thm_RH_Theta_ThetaAux_rate_pos
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Real

-- ---- from Theta.lean
namespace RH

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace Theta

/-! ### Auxiliary analysis of the theta functions and the split Mellin integral -/

namespace ThetaAux

open Set

private lemma summable_term {a : ℕ → ℂ} (hb : ∀ n : ℕ, ‖a n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) {q : ℝ}
    (hq : 0 < q) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => a n * (Real.exp (-2 * π * n * t / Real.sqrt q) : ℝ) := by
  have hr : 0 < 2 * π / Real.sqrt q * t := mul_pos (rate_pos hq) ht
  refine Summable.of_norm_bounded ((Real.summable_pow_mul_exp_neg_nat_mul 2 hr).mul_left 6)
    (fun n => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, exp_term]
  have := norm_le_sq hb n
  calc ‖a n‖ * Real.exp (-(2 * π / Real.sqrt q * t) * n)
      ≤ 6 * (n : ℝ) ^ 2 * Real.exp (-(2 * π / Real.sqrt q * t) * n) := by gcongr
    _ = 6 * ((n : ℝ) ^ 2 * Real.exp (-(2 * π / Real.sqrt q * t) * n)) := by ring

/-- **The Mellin transform of the theta function is the Dirichlet series.** -/
lemma _root_.P2MW.S_RH_Theta_ThetaAux_mellin_theta_eq.solution {a : ℕ → ℂ} (hb : ∀ n : ℕ, ‖a n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) {q : ℝ}
    (hq : 0 < q) {s : ℂ} (hs : 5 / 2 < s.re) :
    mellin (theta a q) s =
      Complex.Gamma s * (((2 * π / Real.sqrt q : ℝ) : ℂ)) ^ (-s) * LSeries a s := by
  set ρ := 2 * π / Real.sqrt q with hρdef
  have hρ : 0 < ρ := rate_pos hq
  have hs0 : 0 < s.re := by linarith
  have hp : ∀ i : ℕ, a i = 0 ∨ 0 < ρ * (i : ℝ) := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact Or.inl (a_zero hb)
    · exact Or.inr (mul_pos hρ (Nat.cast_pos.mpr hi))
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun i : ℕ => a i * (Real.exp (-(ρ * (i : ℝ)) * t) : ℝ)) (theta a q t) := by
    intro t ht
    have h := (summable_term hb hq (mem_Ioi.mp ht)).hasSum
    have hfun : (fun i : ℕ => a i * (Real.exp (-(ρ * (i : ℝ)) * t) : ℝ)) =
        fun n : ℕ => a n * (Real.exp (-2 * π * n * t / Real.sqrt q) : ℝ) := by
      funext i
      congr 3
      rw [hρdef]; ring
    rw [hfun]
    exact h
  have hsum : Summable fun i : ℕ => ‖a i‖ / (ρ * (i : ℝ)) ^ s.re := by
    have hg : Summable fun i : ℕ => (6 / ρ ^ s.re) * (i : ℝ) ^ ((3 : ℝ) / 2 - s.re) := by
      refine Summable.mul_left _ (Real.summable_nat_rpow.mpr ?_)
      linarith
    refine Summable.of_norm_bounded hg (fun i => ?_)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [a_zero hb]
      simp only [norm_zero, zero_div, norm_zero]
      positivity
    · have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
      have hρs : 0 < ρ ^ s.re := Real.rpow_pos_of_pos hρ _
      have his : 0 < (i : ℝ) ^ s.re := Real.rpow_pos_of_pos hipos _
      rw [Real.norm_of_nonneg (by positivity), Real.mul_rpow hρ.le hipos.le]
      calc ‖a i‖ / (ρ ^ s.re * (i : ℝ) ^ s.re)
          ≤ (6 * (i : ℝ) ^ ((3 : ℝ) / 2)) / (ρ ^ s.re * (i : ℝ) ^ s.re) :=
            div_le_div_of_nonneg_right (hb i) (by positivity)
        _ = (6 / ρ ^ s.re) * ((i : ℝ) ^ ((3 : ℝ) / 2) / (i : ℝ) ^ s.re) := by
            field_simp
        _ = (6 / ρ ^ s.re) * (i : ℝ) ^ ((3 : ℝ) / 2 - s.re) := by
            rw [Real.rpow_sub hipos]
  have h := hasSum_mellin (a := a) (p := fun i : ℕ => ρ * (i : ℝ)) (F := theta a q) (s := s)
    hp hs0 hF hsum
  have hρc : ((ρ : ℝ) : ℂ) ^ s ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (fun h => by simp [h] at hs0)).mpr
      (Complex.ofReal_ne_zero.mpr hρ.ne')
  have key : ∀ i : ℕ, Complex.Gamma s * a i / (((ρ * (i : ℝ) : ℝ)) : ℂ) ^ s =
      (Complex.Gamma s * ((ρ : ℝ) : ℂ) ^ (-s)) * LSeries.term a s i := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [a_zero hb, LSeries.term_zero]
    · have hic : ((i : ℝ) : ℂ) ^ s ≠ 0 :=
        (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (fun h => by simp [h] at hs0)).mpr
          (Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr hi).ne')
      rw [LSeries.term_of_ne_zero hi.ne', Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hρ.le (Nat.cast_nonneg i), Complex.cpow_neg]
      simp only [Complex.ofReal_natCast] at hic ⊢
      field_simp
  have := h.tsum_eq
  simp_rw [key] at this
  rw [tsum_mul_left] at this
  rw [← this]
  rfl

end ThetaAux

end Theta

end

end RH
