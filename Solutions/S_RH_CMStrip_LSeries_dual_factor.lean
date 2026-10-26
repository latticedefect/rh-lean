-- GENERATED from new-physics/brandt_bridge/BrandtBridge/DualConductor.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.LSeries_dual_factor
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['summable_dual_LSeries'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_LSeries_dual_factor.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_D_zero'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_DualR
import Theorems.Thm_RH_CMStrip_D_zero
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from DualConductor.lean
namespace RH

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace CMStrip
open CMWindow Theta

variable {T : StripTarget}

private lemma summable_dual_LSeries (L : StripLevel T) {w : ℂ} (hw : 5 / 2 < w.re) :
    LSeriesSummable L.D w := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 5 / 2) hw ⟨6, fun n hn => ?_⟩
  have h := L.dual_bound n
  have : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
  rw [this]; exact h

/-- **Item 5.** The dual's Dirichlet series factors through its first nonzero term. -/
theorem _root_.P2MW.S_RH_CMStrip_LSeries_dual_factor.solution (L : StripLevel T) (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0)
    (hbelow : ∀ n < N₀, L.D n = 0) {w : ℂ} (hw : 5 / 2 < w.re) :
    LSeries L.D w = L.D N₀ * (N₀ : ℂ) ^ (-w) * (1 + R L N₀ w) := by
  have hN0 : N₀ ≠ 0 := fun h => hN₀ (h ▸ D_zero L)
  have hNpos : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hNc : (N₀ : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw; linarith
  have hKne : L.D N₀ * (N₀ : ℂ) ^ (-w) ≠ 0 :=
    mul_ne_zero hN₀ ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (neg_ne_zero.mpr hw0)).mpr hNc)
  set K := L.D N₀ * (N₀ : ℂ) ^ (-w) with hK
  -- the terms
  have hterm : ∀ n : ℕ, LSeries.term L.D w n =
      K * ((if n = N₀ then (1 : ℂ) else 0) +
        (if N₀ < n then (L.D n / L.D N₀) * ((n : ℂ) / N₀) ^ (-w) else 0)) := by
    intro n
    rcases lt_trichotomy n N₀ with h | h | h
    · have : n ≠ N₀ := h.ne
      have h2 : ¬ N₀ < n := not_lt.mpr h.le
      simp [LSeries.term, this, h2, hbelow n h]
    · subst h
      simp [LSeries.term_of_ne_zero hN0, Complex.cpow_neg, hK]
      field_simp
    · have hn0 : n ≠ 0 := by omega
      have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have h1 : n ≠ N₀ := h.ne'
      rw [LSeries.term_of_ne_zero hn0]
      simp only [h1, ite_false, zero_add, h, ite_true]
      have hdiv : ((n : ℂ) / N₀) ^ (-w) = (n : ℂ) ^ (-w) / (N₀ : ℂ) ^ (-w) := by
        have := Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg N₀) (-w)
        simpa using this
      rw [hdiv, hK]
      have hq : (N₀ : ℂ) ^ (-w) ≠ 0 :=
        (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (neg_ne_zero.mpr hw0)).mpr hNc
      field_simp
      simp [Complex.cpow_neg, div_eq_mul_inv]
  have hsumT : Summable (LSeries.term L.D w) := summable_dual_LSeries L hw
  have hδ : Summable (fun n : ℕ => if n = N₀ then (1 : ℂ) else 0) :=
    (hasSum_ite_eq N₀ (1 : ℂ)).summable
  have hsum2 : Summable (fun n : ℕ => (if n = N₀ then (1 : ℂ) else 0) +
        (if N₀ < n then (L.D n / L.D N₀) * ((n : ℂ) / N₀) ^ (-w) else 0)) := by
    have := hsumT.mul_left K⁻¹
    refine this.congr (fun n => ?_)
    rw [hterm n]; field_simp
  have hr : Summable (fun n : ℕ =>
        (if N₀ < n then (L.D n / L.D N₀) * ((n : ℂ) / N₀) ^ (-w) else 0)) := by
    have := hsum2.sub hδ
    refine this.congr (fun n => ?_)
    simp
  unfold LSeries R
  simp_rw [hterm]
  rw [tsum_mul_left, hδ.tsum_add hr, tsum_ite_eq]

end CMStrip

end

end RH
