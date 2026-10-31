-- GENERATED from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.cumulative_bathtub
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Band = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_CC_cumulative_bathtub.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit16.json (gen.py --units unit16).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Order.Lattice
import Mathlib.Order.RelClasses
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

section

/-!

Consolidated scratch file (series for `archKernel`, step-function bathtub, the `Q = -d^2/dw^2 + 1/4` reduction, and a Plancherel excerpt
from `base/BaseCase.lean`).  Not built; not in the repository's lake roots; checked with the lean-lsp tools only.

Main results (standard kernel foundations only: propext, Classical.choice, Quot.sound):
* `exists_Qpre`          photon-free window `g` = `h/4 - h''` for a window `h` of the same level (CC section 3, Lemma 3, in our coordinates)
* `poleMoment_Q`         conversely `Q h` is photon-free
* `cosTransform_Q`       `ĝ = (τ² + 1/4) ĥ`
* `archKernel_zero_gt`, `archKernel_ge_partial`   certified lower bounds for `k`
* `step_bathtub`         the abstract bathtub inequality
* `photonFree_le_seven_fifths`   photon-free positivity at every level `1 < x ≤ 7/5` (no `ĝ(0) = 0` needed)
-/

namespace RH.Thesis.CC

section qred
open RH.Thesis MeasureTheory Real

variable {g : ℝ → ℝ} {a : ℝ}

section cumulative
open MeasureTheory Set

/-- **Cumulative (band-limited) bathtub inequality.**  `e ≥ 0`, `∫₀^∞ e = T`; `W ≥ φ j` on the cell
`(jδ, (j+1)δ]` for `j < J`, `W ≥ φ J` beyond `Jδ`; and the cumulative band bounds
`∫_{(0, jδ]} e ≤ θ j · T` (`1 ≤ j ≤ J`).  Then
`∫ W e ≥ φ J · T + Σ_{i<J} min(0, φ i − φ (i+1)) · θ (i+1) · T`. -/
theorem _root_.P2MW.S_RH_Thesis_CC_cumulative_bathtub.solution {W e : ℝ → ℝ} {δ T : ℝ} (hδ : 0 < δ) (J : ℕ) (φ θ : ℕ → ℝ)
    (he0 : ∀ τ, 0 ≤ e τ) (hint : IntegrableOn e (Ioi 0)) (hWe : IntegrableOn (fun τ => W τ * e τ) (Ioi 0))
    (hT : ∫ τ in Ioi 0, e τ = T)
    (hφ : ∀ j < J, ∀ τ ∈ Ioc ((j : ℝ) * δ) (((j : ℝ) + 1) * δ), φ j ≤ W τ)
    (hφJ : ∀ τ, (J : ℝ) * δ < τ → φ J ≤ W τ)
    (hband : ∀ j, 1 ≤ j → j ≤ J → ∫ τ in Ioc 0 ((j : ℝ) * δ), e τ ≤ θ j * T) :
    φ J * T + (∑ i ∈ Finset.range J, min 0 (φ i - φ (i + 1)) * θ (i + 1)) * T
      ≤ ∫ τ in Ioi 0, W τ * e τ := by
  set F : ℕ → ℝ := fun m => ∫ τ in Ioc 0 ((m : ℝ) * δ), e τ with hF
  have hsub : ∀ m : ℕ, Ioc (0 : ℝ) ((m : ℝ) * δ) ⊆ Ioi 0 := fun m τ hτ => hτ.1
  have hcellsub : ∀ m : ℕ, Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ) ⊆ Ioi 0 := fun m τ hτ =>
    lt_of_le_of_lt (by positivity) hτ.1
  have hunion : ∀ m : ℕ, Ioc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * δ)
      = Ioc 0 ((m : ℝ) * δ) ∪ Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ) := by
    intro m
    have h1 : (0 : ℝ) ≤ (m : ℝ) * δ := by positivity
    have h2 : (m : ℝ) * δ ≤ ((m : ℝ) + 1) * δ := by nlinarith
    rw [Set.Ioc_union_Ioc_eq_Ioc h1 h2]
    push_cast; rfl
  have hdisj : ∀ m : ℕ, Disjoint (Ioc (0 : ℝ) ((m : ℝ) * δ)) (Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ)) :=
    fun m => Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hF0 : F 0 = 0 := by simp [hF]
  have hFnn : ∀ m, 0 ≤ F m := fun m => setIntegral_nonneg measurableSet_Ioc (fun τ _ => he0 τ)
  have hFsucc : ∀ m : ℕ, F (m + 1) = F m + ∫ τ in Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ), e τ := by
    intro m
    simp only [hF]
    rw [hunion m, setIntegral_union (hdisj m) measurableSet_Ioc (hint.mono_set (hsub m))
      (hint.mono_set (hcellsub m))]
  -- Abel induction
  have hind : ∀ m ≤ J, ∑ i ∈ Finset.range m, (φ i - φ (i + 1)) * F (i + 1)
      ≤ (∫ τ in Ioc 0 ((m : ℝ) * δ), W τ * e τ) - φ m * F m := by
    intro m
    induction m with
    | zero => intro _; simp [hF0]
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have hmJ : m < J := by omega
      have hcell : φ m * (∫ τ in Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ), e τ)
          ≤ ∫ τ in Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ), W τ * e τ := by
        rw [← integral_const_mul]
        apply setIntegral_mono_on ((hint.mono_set (hcellsub m)).const_mul _) (hWe.mono_set (hcellsub m))
          measurableSet_Ioc
        intro τ hτ
        exact mul_le_mul_of_nonneg_right (hφ m hmJ τ hτ) (he0 τ) |>.trans_eq' (by ring)
      have hsplit : (∫ τ in Ioc 0 (((m + 1 : ℕ) : ℝ) * δ), W τ * e τ)
          = (∫ τ in Ioc 0 ((m : ℝ) * δ), W τ * e τ)
            + ∫ τ in Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ), W τ * e τ := by
        rw [hunion m, setIntegral_union (hdisj m) measurableSet_Ioc (hWe.mono_set (hsub m))
          (hWe.mono_set (hcellsub m))]
      rw [hsplit, Finset.sum_range_succ]
      have hFs := hFsucc m
      have e : φ m * F (m + 1) = φ m * F m + φ m * (∫ τ in Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ), e τ) := by
        rw [hFs]; ring
      have e' : (φ m - φ (m + 1)) * F (m + 1) = φ m * F (m + 1) - φ (m + 1) * F (m + 1) := by ring
      linarith [ih', hcell, e, e']
  have hJ := hind J le_rfl
  have hu : Ioi (0 : ℝ) = Ioc 0 ((J : ℝ) * δ) ∪ Ioi ((J : ℝ) * δ) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ (J : ℝ) * δ)).symm
  have hd : Disjoint (Ioc (0 : ℝ) ((J : ℝ) * δ)) (Ioi ((J : ℝ) * δ)) := Set.Ioc_disjoint_Ioi le_rfl
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) * δ := by positivity
  have hs2 : Ioi ((J : ℝ) * δ) ⊆ Ioi 0 := fun τ hτ => lt_of_le_of_lt hJ0 hτ
  have htotW : (∫ τ in Ioi 0, W τ * e τ)
      = (∫ τ in Ioc 0 ((J : ℝ) * δ), W τ * e τ) + ∫ τ in Ioi ((J : ℝ) * δ), W τ * e τ := by
    conv_lhs => rw [hu]
    exact setIntegral_union hd measurableSet_Ioi (hWe.mono_set (hsub J)) (hWe.mono_set hs2)
  have htote : T = F J + ∫ τ in Ioi ((J : ℝ) * δ), e τ := by
    rw [← hT]
    conv_lhs => rw [hu]
    exact setIntegral_union hd measurableSet_Ioi (hint.mono_set (hsub J)) (hint.mono_set hs2)
  have htail : φ J * (∫ τ in Ioi ((J : ℝ) * δ), e τ) ≤ ∫ τ in Ioi ((J : ℝ) * δ), W τ * e τ := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((hint.mono_set hs2).const_mul _) (hWe.mono_set hs2) measurableSet_Ioi
    intro τ hτ
    exact (mul_le_mul_of_nonneg_right (hφJ τ hτ) (he0 τ)).trans_eq' (by ring)
  -- bound the Abel sum from below
  have hsum : (∑ i ∈ Finset.range J, min 0 (φ i - φ (i + 1)) * θ (i + 1)) * T
      ≤ ∑ i ∈ Finset.range J, (φ i - φ (i + 1)) * F (i + 1) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hiJ : i + 1 ≤ J := Finset.mem_range.mp hi
    have hb : F (i + 1) ≤ θ (i + 1) * T := hband (i + 1) (by omega) hiJ
    have hnn := hFnn (i + 1)
    rcases le_total 0 (φ i - φ (i + 1)) with hd0 | hd0
    · rw [min_eq_left hd0]
      nlinarith [mul_nonneg hd0 hnn, mul_nonneg hd0 (sub_nonneg.mpr hb)]
    · rw [min_eq_right hd0]
      nlinarith [mul_nonneg (neg_nonneg.mpr hd0) (sub_nonneg.mpr hb)]
  have e2 : φ J * T = φ J * F J + φ J * (∫ τ in Ioi ((J : ℝ) * δ), e τ) := by
    rw [← mul_add, ← htote]
  rw [htotW]
  linarith [hJ, htail, e2, hsum]

end cumulative

end qred

end RH.Thesis.CC

/-! # Hilbert–Schmidt band bounds (new) -/

namespace RH.Thesis.CC.Band
open MeasureTheory Set Real

/-! ## Level `17/10`: nodes at `j/2`, `j ≤ 24` -/

section level17
open RH.Thesis

/-! ### Lower bounds for `k(j/2)`, `j ≤ 24`, by kernel computation over `ℚ` -/

end level17

end RH.Thesis.CC.Band

end
