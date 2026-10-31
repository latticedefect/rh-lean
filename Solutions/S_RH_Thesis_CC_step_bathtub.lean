-- GENERATED from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.step_bathtub
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Band = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_CC_step_bathtub.solution`;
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
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Range
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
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
import Mathlib.Topology.UniformSpace.Real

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

section bath
open MeasureTheory Set

/-- **Step-function bathtub inequality.** `0 ≤ e ≤ E`; `W ≥ φ j` on the `j`-th cell `((jδ), ((j+1)δ)]`
(`j < J`), `W ≥ φ J` beyond `Jδ`, and `φ j ≤ φ J`.  Then
`∫ W e ≥ φ J ∫ e − E δ Σ_{j<J} (φ J − φ j)`. -/
theorem _root_.P2MW.S_RH_Thesis_CC_step_bathtub.solution {W e : ℝ → ℝ} {E δ : ℝ} (hδ : 0 < δ) (J : ℕ) (φ : ℕ → ℝ)
    (he0 : ∀ τ, 0 ≤ e τ) (heE : ∀ τ, e τ ≤ E)
    (hint : IntegrableOn e (Ioi 0)) (hWe : IntegrableOn (fun τ => W τ * e τ) (Ioi 0))
    (hφ : ∀ j < J, ∀ τ ∈ Ioc ((j : ℝ) * δ) (((j : ℝ) + 1) * δ), φ j ≤ W τ)
    (hφJ : ∀ τ, (J : ℝ) * δ < τ → φ J ≤ W τ)
    (hmono : ∀ j < J, φ j ≤ φ J) :
    φ J * (∫ τ in Ioi 0, e τ) - E * δ * ∑ j ∈ Finset.range J, (φ J - φ j)
      ≤ ∫ τ in Ioi 0, W τ * e τ := by
  set c := φ J with hc
  set F : ℝ → ℝ := fun τ => (W τ - c) * e τ with hF
  have hFi : IntegrableOn F (Ioi 0) := by
    have : F = fun τ => W τ * e τ - c * e τ := by funext τ; simp only [hF]; ring
    rw [this]; exact hWe.sub (hint.const_mul c)
  have hsplit : ∫ τ in Ioi 0, W τ * e τ = (∫ τ in Ioi 0, F τ) + c * ∫ τ in Ioi 0, e τ := by
    have : (fun τ => W τ * e τ) = fun τ => F τ + c * e τ := by funext τ; simp only [hF]; ring
    rw [this, integral_add hFi (hint.const_mul c), integral_const_mul]
  -- cells
  have hcell : ∀ j < J, (φ j - c) * E * δ ≤ ∫ τ in Ioc ((j : ℝ) * δ) (((j : ℝ) + 1) * δ), F τ := by
    intro j hj
    have hsub : Ioc ((j : ℝ) * δ) (((j : ℝ) + 1) * δ) ⊆ Ioi 0 := by
      intro τ hτ
      have : (0 : ℝ) ≤ (j : ℝ) * δ := by positivity
      exact lt_of_le_of_lt this hτ.1
    have hFj : IntegrableOn F (Ioc ((j : ℝ) * δ) (((j : ℝ) + 1) * δ)) := hFi.mono_set hsub
    have hlen : volume.real (Ioc ((j : ℝ) * δ) (((j : ℝ) + 1) * δ)) = δ := by
      rw [Measure.real, Real.volume_Ioc]
      rw [ENNReal.toReal_ofReal (by nlinarith)]
      ring
    have := setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc])) hFj measurableSet_Ioc
      (f := fun _ => (φ j - c) * E) (g := F) (fun τ hτ => by
        have h1 := hφ j hj τ hτ
        have h2 := he0 τ
        have h3 := heE τ
        have h4 : φ j - c ≤ 0 := by linarith [hmono j hj]
        simp only [hF]
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) h2, mul_nonneg (neg_nonneg.mpr h4) (sub_nonneg.mpr h3)])
    rw [setIntegral_const, hlen, smul_eq_mul] at this
    linarith
  -- induction over cells
  have hind : ∀ m ≤ J, -(E * δ * ∑ j ∈ Finset.range m, (c - φ j)) ≤ ∫ τ in Ioc 0 ((m : ℝ) * δ), F τ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have hmJ : m < J := by omega
      have hu : Ioc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * δ) = Ioc 0 ((m : ℝ) * δ) ∪ Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ) := by
        have h1 : (0 : ℝ) ≤ (m : ℝ) * δ := by positivity
        have h2 : (m : ℝ) * δ ≤ ((m : ℝ) + 1) * δ := by nlinarith
        rw [Set.Ioc_union_Ioc_eq_Ioc h1 h2]
        push_cast; rfl
      have hd : Disjoint (Ioc (0 : ℝ) ((m : ℝ) * δ)) (Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ)) :=
        Set.Ioc_disjoint_Ioc_of_le le_rfl
      have hs1 : Ioc (0 : ℝ) ((m : ℝ) * δ) ⊆ Ioi 0 := fun τ hτ => hτ.1
      have hs2 : Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ) ⊆ Ioi 0 := fun τ hτ =>
        lt_of_le_of_lt (by positivity) hτ.1
      rw [hu, setIntegral_union hd measurableSet_Ioc (hFi.mono_set hs1) (hFi.mono_set hs2), Finset.sum_range_succ]
      have := hcell m hmJ
      nlinarith [ih', this]
  have hJ := hind J le_rfl
  have hu : Ioi (0 : ℝ) = Ioc 0 ((J : ℝ) * δ) ∪ Ioi ((J : ℝ) * δ) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ (J : ℝ) * δ)).symm
  have hd : Disjoint (Ioc (0 : ℝ) ((J : ℝ) * δ)) (Ioi ((J : ℝ) * δ)) := Set.Ioc_disjoint_Ioi le_rfl
  have hs1 : Ioc (0 : ℝ) ((J : ℝ) * δ) ⊆ Ioi 0 := fun τ hτ => hτ.1
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) * δ := by positivity
  have hs2 : Ioi ((J : ℝ) * δ) ⊆ Ioi 0 := fun τ hτ => lt_of_le_of_lt hJ0 hτ
  have htail : 0 ≤ ∫ τ in Ioi ((J : ℝ) * δ), F τ := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro τ hτ
    simp only [hF]
    exact mul_nonneg (sub_nonneg.mpr (hφJ τ hτ)) (he0 τ)
  have htot : ∫ τ in Ioi 0, F τ = (∫ τ in Ioc 0 ((J : ℝ) * δ), F τ) + ∫ τ in Ioi ((J : ℝ) * δ), F τ := by
    conv_lhs => rw [hu]
    exact setIntegral_union hd measurableSet_Ioi (hFi.mono_set hs1) (hFi.mono_set hs2)
  have hfin : c * (∫ τ in Ioi 0, e τ) - E * δ * ∑ j ∈ Finset.range J, (c - φ j)
      ≤ (∫ τ in Ioi 0, F τ) + c * ∫ τ in Ioi 0, e τ := by
    rw [htot]
    linarith [hJ, htail]
  rw [hsplit]
  exact hfin

end bath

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
