-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Theta.lean @ 406163015 :: BrandtBridge.Theta.ThetaAux.mellin_theta_split
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['integrableOn_tail'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_Theta_ThetaAux_mellin_theta_split.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_Theta_ThetaAux_mellin_indicator_Ioi_one', 'RH_Theta_ThetaAux_rate_pos', 'RH_Theta_ThetaAux_tail_mellin', 'RH_Theta_ThetaAux_theta_bound', 'RH_Theta_ThetaAux_theta_continuousOn'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Theta
import Theorems.Thm_RH_Theta_ThetaAux_mellin_indicator_Ioi_one
import Theorems.Thm_RH_Theta_ThetaAux_rate_pos
import Theorems.Thm_RH_Theta_ThetaAux_tail_mellin
import Theorems.Thm_RH_Theta_ThetaAux_theta_bound
import Theorems.Thm_RH_Theta_ThetaAux_theta_continuousOn
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Bases
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.CompletelyRegular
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

private lemma integrableOn_tail {f : ℝ → ℂ} {C ρ : ℝ} (hρ : 0 < ρ) (hc : ContinuousOn f (Ici 1))
    (hf : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * Real.exp (-ρ * t)) (s : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * f t) (Ioi 1) := by
  have h := (tail_mellin hρ hc hf).1 s
  unfold MellinConvergent at h
  have h2 := h.mono_set (Ioi_subset_Ioi (zero_le_one' ℝ))
  refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp [indicator, ht]

lemma _root_.P2MW.S_RH_Theta_ThetaAux_mellin_theta_split.solution {S D : ℕ → ℂ} {q : ℝ} (hq : 0 < q)
    (hS : ∀ n : ℕ, ‖S n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2))
    (hD : ∀ n : ℕ, ‖D n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2))
    (hfr : ∀ y : ℝ, 0 < y → theta S q (1 / y) = -((y : ℂ) ^ 2) * theta D q y) (s : ℂ) :
    MellinConvergent (theta S q) s ∧ mellin (theta S q) s = completed S D q s := by
  have hρ := rate_pos hq
  have hcS := theta_continuousOn hS hq
  have hcD := theta_continuousOn hD hq
  have hID : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (1 - s) * theta D q t) (Ioi 1) := by
    have := integrableOn_tail hρ hcD (fun t ht => theta_bound hD hq ht) (2 - s)
    have h : (2 : ℂ) - s - 1 = 1 - s := by ring
    simpa [h] using this
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℂ, K = indicator (Ioc 0 1) (theta S q) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ℂ, L = indicator (Ioi 1) (theta S q) := ⟨_, rfl⟩
  obtain ⟨hh, hhh⟩ : ∃ hh : ℝ → ℂ, hh = fun t : ℝ => -((t : ℂ) ^ (1 - s) * theta D q t) := ⟨_, rfl⟩
  have heq : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ (-s - 1) • K t⁻¹ = indicator (Ici 1) hh t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    by_cases h1 : 1 ≤ t
    · have hmem : t⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr ht0, inv_le_one_of_one_le₀ h1⟩
      rw [hK, indicator_of_mem hmem, indicator_of_mem (mem_Ici.mpr h1), hhh]
      have := hfr t ht0
      rw [one_div] at this
      rw [this, smul_eq_mul]
      have hc : (t : ℂ) ^ (1 - s) = (t : ℂ) ^ (-s - 1) * (t : ℂ) ^ 2 := by
        have : (1 : ℂ) - s = (-s - 1) + ((2 : ℕ) : ℂ) := by push_cast; ring
        rw [this, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne'), Complex.cpow_natCast]
      show _ = -((t : ℂ) ^ (1 - s) * theta D q t)
      rw [hc]; ring
    · have hmem : t⁻¹ ∉ Ioc (0 : ℝ) 1 := by
        intro h
        rcases inv_le_one_iff₀.mp h.2 with h2 | h2
        · linarith
        · exact h1 h2
      rw [hK, indicator_of_notMem hmem, indicator_of_notMem (by simpa using h1)]
      simp
  have hKconv : MellinConvergent K s := by
    have key : MellinConvergent (fun t => K (t ^ (-1 : ℝ))) (-s) := by
      unfold MellinConvergent
      have hind : IntegrableOn (indicator (Ici 1) hh) (Ioi 0) := by
        have h1 : IntegrableOn hh (Ici 1) := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi, hhh]; exact hID.neg
        exact ((integrable_indicator_iff measurableSet_Ici).mpr h1).integrableOn
      refine (integrableOn_congr_fun (fun t ht => ?_) measurableSet_Ioi).mpr hind
      simp only [Real.rpow_neg_one]
      exact heq t ht
    have := (MellinConvergent.comp_rpow (f := K) (s := -s) (a := -1) (by norm_num)).mp key
    simpa using this
  have hKval : mellin K s = - ∫ t : ℝ in Ioi (1 : ℝ), (t : ℂ) ^ (1 - s) * theta D q t := by
    have h1 := mellin_comp_inv K (-s)
    rw [neg_neg] at h1
    rw [← h1]
    unfold mellin
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => heq t ht),
      setIntegral_indicator measurableSet_Ici]
    have hset : Ioi (0 : ℝ) ∩ Ici 1 = Ici 1 := by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_Ici]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by linarith, h⟩
    rw [hset, integral_Ici_eq_integral_Ioi, hhh]
    exact integral_neg _
  have hLconv : MellinConvergent L s := by
    rw [hL]; exact (tail_mellin hρ hcS (fun t ht => theta_bound hS hq ht)).1 s
  have hLval : mellin L s = ∫ t : ℝ in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * theta S q t := by
    rw [hL]; exact mellin_indicator_Ioi_one _ s
  have hFKL : ∀ t ∈ Ioi (0 : ℝ), theta S q t = K t + L t := by
    intro t ht
    by_cases h1 : t ≤ 1
    · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h1⟩
      rw [hK, hL, indicator_of_mem hm, indicator_of_notMem (by simpa using h1), add_zero]
    · have h1 : 1 < t := not_le.mp h1
      have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => by linarith [h.2]
      rw [hK, hL, indicator_of_notMem hm, indicator_of_mem (mem_Ioi.mpr h1), zero_add]
  have hadd := hasMellin_add hKconv hLconv
  have hconv : MellinConvergent (theta S q) s := by
    refine (integrableOn_congr_fun (fun t ht => ?_) measurableSet_Ioi).mpr hadd.1
    simp only [hFKL t ht]
  refine ⟨hconv, ?_⟩
  have hm : mellin (theta S q) s = mellin (fun t => K t + L t) s := by
    unfold mellin
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by simp only [hFKL t ht])
  rw [hm, hadd.2, hKval, hLval]
  unfold completed
  simp_rw [mul_comm (theta _ _ _)]
  ring

end ThetaAux

end Theta

end

end RH
