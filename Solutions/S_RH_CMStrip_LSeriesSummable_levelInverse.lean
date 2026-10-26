-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelLogDeriv.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.LSeriesSummable_levelInverse
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['inverse_window_bound_exp', 'inverse_window_bound_of_le', 'pt', 'sumsq'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_LSeriesSummable_levelInverse.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_StripLevel_levelArith_one', 'RH_CMWindow_Level_norm_coeff_le'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 2 (gen.py --units unit2,unit3 --wave 2).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Definitions.Def_RH_BrandtProbe_DualRow
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Definitions.Def_RH_CMStrip_DualR
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Definitions.Def_RH_CMStrip_LevelArith
import Theorems.Thm_RH_CMStrip_StripLevel_levelArith_one
import Theorems.Thm_RH_CMWindow_Level_norm_coeff_le
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Insert
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice
import Mathlib.Order.RelClasses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

-- ---- from Window.lean
namespace RH.BrandtProbe.Window

open ArithmeticFunction

/-- Pointwise inequality used in the induction for `inverse_window_bound_exp`. -/
private lemma pt {k K : ℝ} (hK : k + 2 ≤ K) {d n : ℝ} (hd : 2 ≤ d) (hn : 0 ≤ n) :
    d ^ k * (n / d) ^ K * ((2:ℝ) ^ (K - k - 2) * d ^ 2) ≤ n ^ K := by
  have hd0 : 0 < d := by linarith
  have hs : 0 ≤ K - k - 2 := by linarith
  have h2d : (2:ℝ) ^ (K - k - 2) ≤ d ^ (K - k - 2) := Real.rpow_le_rpow (by norm_num) hd hs
  have hdK : d ^ K = d ^ k * d ^ (K - k - 2) * d ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hd0, ← Real.rpow_add hd0]
    congr 1; ring
  have hdKpos : 0 < d ^ K := Real.rpow_pos_of_pos hd0 K
  rw [Real.div_rpow hn hd0.le]
  have hk0 : 0 < d ^ k := Real.rpow_pos_of_pos hd0 k
  have hs0 : 0 < d ^ (K - k - 2) := Real.rpow_pos_of_pos hd0 _
  have hnK : 0 ≤ n ^ K := Real.rpow_nonneg hn K
  calc d ^ k * (n ^ K / d ^ K) * ((2:ℝ) ^ (K - k - 2) * d ^ 2)
      ≤ d ^ k * (n ^ K / d ^ K) * (d ^ (K - k - 2) * d ^ 2) := by
        gcongr
    _ = n ^ K := by
        rw [hdK]; field_simp

/-- `∑_{d ∣ n, d > 1} d⁻² ≤ 1`. -/
private lemma sumsq (n : ℕ) : ∑ i ∈ n.divisors.erase 1, (((i : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 := by
  calc ∑ i ∈ n.divisors.erase 1, (((i : ℕ) : ℝ) ^ 2)⁻¹
      ≤ ∑ i ∈ Finset.Ioo 1 (n + 1), (((i : ℕ) : ℝ) ^ 2)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_Ioo] at hi ⊢
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hi.2.2) hi.2.1
          have : i ≠ 0 := fun h => by simp [h] at hi
          omega
        · intros; positivity
    _ ≤ 2 / ((1:ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le 1 (n + 1)
    _ = 1 := by norm_num

/-- **O3.2, provable form.** If `K ≥ k + 2` and `C / m ≤ 2 ^ (K - k - 2)` then `‖a' n‖ ≤ m⁻¹ n ^ K`.
The exponent must grow with `C / m`: see `inverse_window_bound` for why `k + 2` alone cannot work. -/
private theorem inverse_window_bound_exp {a a' : ArithmeticFunction ℂ} (ha : a * a' = 1) {C k : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ n, ‖a n‖ ≤ C * (n : ℝ) ^ k) {m : ℝ} (hm : 0 < m)
    (h1 : m ≤ ‖a 1‖) {K : ℝ} (hK : k + 2 ≤ K) (hCm : C / m ≤ (2:ℝ) ^ (K - k - 2)) :
    ∀ n, ‖a' n‖ ≤ (1 / m) * (n : ℝ) ^ K := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hs2 : (0:ℝ) < (2:ℝ) ^ (K - k - 2) := Real.rpow_pos_of_pos (by norm_num) _
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp only [ArithmeticFunction.map_zero, norm_zero, Nat.cast_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
    · have h := congrArg (fun f : ArithmeticFunction ℂ => f 1) ha
      simp only [mul_apply, Nat.divisorsAntidiagonal_one, Finset.sum_singleton, one_one] at h
      have hn1 : ‖a 1‖ * ‖a' 1‖ = 1 := by rw [← norm_mul, h, norm_one]
      have : m * ‖a' 1‖ ≤ 1 := by
        rw [← hn1]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      simp only [Nat.cast_one, Real.one_rpow, mul_one]
      rw [le_div_iff₀ hm]; linarith
  · have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    have h := congrArg (fun f : ArithmeticFunction ℂ => f n) ha
    simp only [mul_apply, one_apply_ne hn1] at h
    rw [Nat.sum_divisorsAntidiagonal (fun i j => a i * a' j)] at h
    have h' : a 1 * a' n = - ∑ i ∈ n.divisors.erase 1, a i * a' (n / i) := by
      rw [← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.mpr hn0)] at h
      simp only [Nat.div_one] at h
      linear_combination h
    have hnorm : ‖a 1‖ * ‖a' n‖ ≤ (n : ℝ) ^ K := by
      rw [← norm_mul, h', norm_neg]
      calc ‖∑ i ∈ n.divisors.erase 1, a i * a' (n / i)‖
          ≤ ∑ i ∈ n.divisors.erase 1, ‖a i * a' (n / i)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ n.divisors.erase 1,
              (C / m) * ((n : ℝ) ^ K / (2 ^ (K - k - 2))) * (((i : ℕ) : ℝ) ^ 2)⁻¹ := by
            apply Finset.sum_le_sum
            intro i hi
            simp only [Finset.mem_erase, Nat.mem_divisors] at hi
            obtain ⟨hi1, hidvd, -⟩ := hi
            have hi0 : i ≠ 0 := by rintro rfl; simp at hidvd; omega
            have hi2 : 2 ≤ i := by omega
            have hlt : n / i < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by omega)
            have ih' := ih (n / i) hlt
            have hcast : (((n / i : ℕ)) : ℝ) = (n : ℝ) / (i : ℝ) := Nat.cast_div hidvd (by exact_mod_cast hi0)
            rw [hcast] at ih'
            have hi2r : (2:ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
            have hpt := pt hK hi2r (Nat.cast_nonneg n)
            have hipos : (0:ℝ) < (i:ℝ) := by linarith
            rw [norm_mul]
            calc ‖a i‖ * ‖a' (n / i)‖
                ≤ (C * (i:ℝ) ^ k) * ((1 / m) * ((n:ℝ) / i) ^ K) :=
                  mul_le_mul (hbound i) ih' (norm_nonneg _) (by positivity)
              _ = (C / m) * ((i:ℝ) ^ k * ((n:ℝ) / i) ^ K) := by ring
              _ ≤ (C / m) * ((n : ℝ) ^ K / ((2:ℝ) ^ (K - k - 2) * (i:ℝ) ^ 2)) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  rw [le_div_iff₀ (by positivity)]; exact hpt
              _ = (C / m) * ((n : ℝ) ^ K / (2 ^ (K - k - 2))) * (((i : ℕ) : ℝ) ^ 2)⁻¹ := by
                  field_simp
        _ = (C / m) * ((n : ℝ) ^ K / (2 ^ (K - k - 2))) *
              ∑ i ∈ n.divisors.erase 1, (((i : ℕ) : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
        _ ≤ (C / m) * ((n : ℝ) ^ K / (2 ^ (K - k - 2))) * 1 := by
            apply mul_le_mul_of_nonneg_left (sumsq n)
            have : (0:ℝ) ≤ (n:ℝ) ^ K := Real.rpow_nonneg (Nat.cast_nonneg n) K
            positivity
        _ ≤ (n : ℝ) ^ K := by
            have hnK : (0:ℝ) ≤ (n:ℝ) ^ K := Real.rpow_nonneg (Nat.cast_nonneg n) K
            rw [mul_one, mul_div_assoc', div_le_iff₀ hs2]
            calc C / m * (n:ℝ) ^ K ≤ 2 ^ (K - k - 2) * (n:ℝ) ^ K :=
                  mul_le_mul_of_nonneg_right hCm hnK
              _ = _ := by ring
    have : m * ‖a' n‖ ≤ (n:ℝ) ^ K :=
      le_trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hnorm
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hm]
    linarith

/-- **O3.2 with the stated exponent, when `C ≤ m`.** -/
private theorem inverse_window_bound_of_le {a a' : ArithmeticFunction ℂ} (ha : a * a' = 1) {C k : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ n, ‖a n‖ ≤ C * (n : ℝ) ^ k) {m : ℝ} (hm : 0 < m) (h1 : m ≤ ‖a 1‖)
    (hCm : C ≤ m) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n, ‖a' n‖ ≤ C' * (n : ℝ) ^ (k + 2) := by
  refine ⟨1 / m, by positivity, inverse_window_bound_exp ha hC hbound hm h1 le_rfl ?_⟩
  have : k + 2 - k - 2 = (0:ℝ) := by ring
  rw [this, Real.rpow_zero, div_le_one hm]; exact hCm

end RH.BrandtProbe.Window


-- ---- from LevelLogDeriv.lean
namespace RH

noncomputable section
open Filter Topology Complex

namespace CMStrip
open WeilWindow CMWindow Theta

variable {T : StripTarget}

/-- **The Dirichlet inverse of the level has a polynomial bound** (`C ≤ m`: `6 ≤ 6`), hence converges absolutely on
`Re s > 9/2`. Any `a'` with `a * a' = 1` qualifies. -/
theorem _root_.P2MW.S_RH_CMStrip_LSeriesSummable_levelInverse.solution (L : StripLevel T) {a' : ArithmeticFunction ℂ}
    (ha : L.levelArith * a' = 1) {s : ℂ} (hs : 9 / 2 < s.re) : LSeriesSummable ⇑a' s := by
  obtain ⟨C', hC', hb⟩ := RH.BrandtProbe.Window.inverse_window_bound_of_le (a := L.levelArith)
    ha (C := 6) (k := 3 / 2) (by norm_num) (fun n => L.norm_coeff_le n) (m := 6) (by norm_num)
    (by rw [StripLevel.levelArith_one]; norm_num) le_rfl
  refine LSeriesSummable_of_le_const_mul_rpow (x := 9 / 2) hs ⟨C', fun n _ => ?_⟩
  have : (9 / 2 : ℝ) - 1 = 3 / 2 + 2 := by norm_num
  rw [this]; exact hb n

/-! ### The dual side

The dual coefficients `D` vanish below the window, but they are **not** supported on multiples of `N₀` (the first
nonzero index), so `D̃(m) := D(N₀ m)/D(N₀)` does not recover `LSeries D`: `LSeries D w = D N₀ · N₀^{−w} · (1 + R w)`
with `R w = Σ_{n>N₀} (D n/D N₀) (n/N₀)^{−w}` (`LSeries_dual_factor`) is a series in the *frequencies* `log (n/N₀)`,
`n/N₀ ∈ ℚ`, not a Dirichlet series in an integer variable. The Dirichlet inverse (`Λ = (a·log) ⋆ a'`) therefore has no
meaning for `1 + R`: the quotient `(n/N₀)` lives in a multiplicative semigroup of positive rationals, and the prime
comb of the dual side would need a Dirichlet convolution on that semigroup, which `ArithmeticFunction ℂ` does not
model. So no `vonMangoldtOf D D'` identity is stated. What is true and proved below is the structural part: the
logarithmic derivative of the dual series is `−log N₀ + (1+R)'/(1+R)`, with `1 + R` differentiable. -/

end CMStrip
end
end RH
