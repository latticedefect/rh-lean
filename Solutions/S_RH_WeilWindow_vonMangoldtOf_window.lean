-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilWindow.lean @ 406163015 :: BrandtBridge.Bridge.WeilWindow.vonMangoldtOf_window
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['inverse_window'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_WeilWindow_vonMangoldtOf_window.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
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
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Filter.Basic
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

/-- **O3.1** Dirichlet inverses agree below the window, up to the scalar. -/
private theorem inverse_window {a b a' b' : ArithmeticFunction ℂ} {c : ℂ} (hc : c ≠ 0)
    (ha : a * a' = 1) (hb : b * b' = 1) {N : ℕ} (hw : ∀ n, n < N → a n = c * b n) :
    ∀ n, n < N → a' n = c⁻¹ * b' n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · have h1 : (a * a') n = ∑ x ∈ n.divisorsAntidiagonal, a x.1 * a' x.2 := mul_apply
    have h2 : (b * b') n = ∑ x ∈ n.divisorsAntidiagonal, b x.1 * b' x.2 := mul_apply
    have h3 : ∑ x ∈ n.divisorsAntidiagonal, (c * b x.1) * (c⁻¹ * b' x.2)
        = ∑ x ∈ n.divisorsAntidiagonal, b x.1 * b' x.2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      field_simp
    have key : ∑ x ∈ n.divisorsAntidiagonal,
        (a x.1 * a' x.2 - (c * b x.1) * (c⁻¹ * b' x.2)) = 0 := by
      rw [Finset.sum_sub_distrib, h3, ← h1, ← h2, ha, hb, sub_self]
    have hmem : ((1, n) : ℕ × ℕ) ∈ n.divisorsAntidiagonal := by
      simp [Nat.mem_divisorsAntidiagonal, hpos.ne']
    rw [Finset.sum_eq_single ((1, n) : ℕ × ℕ)] at key
    · have ha1 : a 1 = c * b 1 := hw 1 (by omega)
      have ha1' : a 1 ≠ 0 := by
        intro h0
        have := congrArg (fun f : ArithmeticFunction ℂ => f 1) ha
        simp [mul_apply, h0] at this
      have : a 1 * (a' n - c⁻¹ * b' n) = 0 := by
        simp only at key
        rw [ha1] at key ⊢
        linear_combination key
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h ha1'
      · exact sub_eq_zero.mp h
    · intro x hx hne
      rw [Nat.mem_divisorsAntidiagonal] at hx
      obtain ⟨hx1, -⟩ := hx
      have hx1pos : 0 < x.1 := Nat.pos_of_ne_zero fun h => by simp [h] at hx1; omega
      have hx2pos : 0 < x.2 := Nat.pos_of_ne_zero fun h => by simp [h] at hx1; omega
      have hx1ne : x.1 ≠ 1 := by
        intro h
        apply hne
        ext
        · simpa using h
        · simp only; rw [h] at hx1; simpa using hx1
      have h2le : 2 ≤ x.1 := by omega
      have hlt : x.2 < n := by nlinarith
      have hle : x.1 ≤ n := by nlinarith
      rw [hw x.1 (by omega), ih x.2 hlt (by omega), sub_self]
    · intro h; exact absurd hmem h

end RH.BrandtProbe.Window


-- ---- from WeilWindow.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Filter Topology ArithmeticFunction

namespace WeilWindow
open BrandtProbe BrandtTower CMStrip

/-- **Locality of the von Mangoldt coefficients.** If `a = c · b` below `N` (with `a ⋆ a' = 1`, `b ⋆ b' = 1`, `c ≠ 0`),
then `Λ_a = Λ_b` below `N`: the scalar cancels between `a · log` and `a'`. -/
theorem _root_.P2MW.S_RH_WeilWindow_vonMangoldtOf_window.solution {a b a' b' : ArithmeticFunction ℂ} {c : ℂ} (hc : c ≠ 0)
    (ha : a * a' = 1) (hb : b * b' = 1) {N : ℕ} (hw : ∀ n, n < N → a n = c * b n) :
    ∀ n, n < N → vonMangoldtOf a a' n = vonMangoldtOf b b' n := by
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · unfold vonMangoldtOf
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨hx1, -⟩ := hx
    have hx1pos : 0 < x.1 := Nat.pos_of_ne_zero fun h => by simp [h] at hx1; omega
    have hx2pos : 0 < x.2 := Nat.pos_of_ne_zero fun h => by simp [h] at hx1; omega
    have hle1 : x.1 ≤ n := by nlinarith
    have hle2 : x.2 ≤ n := by nlinarith
    rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.pmul_apply,
      hw x.1 (by omega), BrandtProbe.Window.inverse_window hc ha hb hw x.2 (by omega)]
    field_simp

variable {p : ℕ} {B : BrandtTower p} {T : StripTarget}

end WeilWindow

end

end RH
