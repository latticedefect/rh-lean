-- GENERATED from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.Band.photonFree_le_seventeen_tenths
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Band = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_CC_Band_photonFree_le_seventeen_tenths.solution`;
-- 31 inline helper(s) kept `private` in their source namespaces: ['log_seventeen_tenths_le', 'band_one', 'band_node', 'band17_1', 'band17_2', 'band17_3', 'band17_4', 'band17_5', 'band17_6', 'band17_7', 'band17_8', 'band17_9', 'band17_10', 'band17_11', 'band17_12', 'band17_13', 'band17_14', 'band17_15', 'band17_16', 'band17_17', 'band17_18', 'band17_19', 'band17_20', 'band17_21', 'band17_22', 'band17', 'cell_gen', 'cell17', 'tail17', 'numeric_cert17', 'arch_nonneg_Q_17'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_CC_Band_band_core', 'RH_Thesis_CC_Band_cast_LamQ', 'RH_Thesis_CC_Band_kappaq_le', 'RH_Thesis_CC_cosTransform_Q', 'RH_Thesis_CC_cumulative_bathtub', 'RH_Thesis_CC_exists_Qpre', 'RH_Thesis_CC_integrable_cosTransform_sq', 'RH_Thesis_CC_plancherel_window', 'RH_Thesis_CC_primeComb_eq_zero_of_lt_two', 'RH_Thesis_CC_window_hasCompactSupport']; bundles: ['Def_RH_Thesis_CC_Band'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit16.json (gen.py --units unit16).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_CC_Band
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_CC_Band_band_core
import Theorems.Thm_RH_Thesis_CC_Band_cast_LamQ
import Theorems.Thm_RH_Thesis_CC_Band_kappaq_le
import Theorems.Thm_RH_Thesis_CC_cosTransform_Q
import Theorems.Thm_RH_Thesis_CC_cumulative_bathtub
import Theorems.Thm_RH_Thesis_CC_exists_Qpre
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_Thesis_CC_plancherel_window
import Theorems.Thm_RH_Thesis_CC_primeComb_eq_zero_of_lt_two
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
import Theorems.Thm_RH_Thesis_Golden_archKernel_mono
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Exponential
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
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.TypeTags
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
import Mathlib.Topology.Algebra.Support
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

/-! # Hilbert–Schmidt band bounds (new) -/

namespace RH.Thesis.CC.Band
open MeasureTheory Set Real

/-! ## Level `17/10`: nodes at `j/2`, `j ≤ 24` -/

section level17
open RH.Thesis

private lemma log_seventeen_tenths_le : Real.log (17 / 10 : ℝ) ≤ 0.5308 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (x := (0.5308 : ℝ)) (by norm_num) 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h ⊢
  linarith

/-- Trivial band bound `θ = 1` (Plancherel). -/
private theorem band_one {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) {T : ℝ} (hT : 0 ≤ T) :
    ∫ τ in Ioc 0 T, cosTransform h τ ^ 2 ≤ 1 * (π * ∫ w, h w ^ 2) := by
  rw [← RH.Thesis.CC.plancherel_window hh, one_mul]
  exact setIntegral_mono_set (RH.Thesis.CC.integrable_cosTransform_sq hh).integrableOn
    (Filter.Eventually.of_forall (fun τ => sq_nonneg _))
    (Filter.Eventually.of_forall (fun τ (hτ : τ ∈ Ioc 0 T) => hτ.1))

/-- One band constant at a node `T = j/2` for level `17/10`. -/
private theorem band_node {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h)
    (j : ℕ) (s θ : ℚ) (hs0 : 0 ≤ s) (hT7 : (2654 / 10000 : ℝ) * ((j : ℝ) * (1 / 2)) ≤ 7)
    (hrr : 2 * (((2654 / 10000 : ℝ) * ((j : ℝ) * (1 / 2))) ^ 14 / ((14).factorial : ℝ)) ≤ 1)
    (hL : LamQ (2654 / 10000) 7 ((j : ℚ) / 2) ≤ s ^ 2)
    (hθ : (s : ℝ) + 6 * (2654 / 10000) * ((j : ℝ) * (1 / 2)) *
        (2 * (((2654 / 10000 : ℝ) * ((j : ℝ) * (1 / 2))) ^ 14 / ((14).factorial : ℝ))) ≤ θ * 3.1415) :
    ∫ τ in Ioc 0 ((j : ℝ) * (1 / 2)), cosTransform h τ ^ 2 ≤ (θ : ℝ) * (π * ∫ w, h w ^ 2) := by
  have hsupp : ∀ w, (2654 / 10000 : ℝ) < |w| → h w = 0 := fun w hw =>
    hh.support w (by linarith)
  have hLr : Lam (2654 / 10000) 7 (cT ((j : ℝ) * (1 / 2))) ≤ (s : ℝ) ^ 2 := by
    have := RH.Thesis.CC.Band.cast_LamQ (2654 / 10000) ((j : ℚ) / 2) 7
    push_cast at this
    have e : (j : ℝ) / 2 = (j : ℝ) * (1 / 2) := by ring
    rw [e] at this
    rw [← this]
    exact_mod_cast hL
  have hT0 : (0 : ℝ) ≤ (j : ℝ) * (1 / 2) := by positivity
  have hcore := RH.Thesis.CC.Band.band_core (M := 7) (a := 2654 / 10000) (T := (j : ℝ) * (1 / 2)) (by norm_num) hT0
    hh.smooth.continuous hsupp hT7 hrr
    (RH.Thesis.CC.integrable_cosTransform_sq hh).integrableOn (s := (s : ℝ)) (by exact_mod_cast hs0) hLr
  refine hcore.trans ?_
  have hν : 0 ≤ ∫ w, h w ^ 2 := integral_nonneg (fun w => sq_nonneg _)
  have hπ : (3.1415 : ℝ) ≤ π := Real.pi_gt_d4.le
  have hθ0 : (0 : ℝ) ≤ θ := by
    have : (0 : ℝ) ≤ (s : ℝ) + 6 * (2654 / 10000) * ((j : ℝ) * (1 / 2)) *
        (2 * (((2654 / 10000 : ℝ) * ((j : ℝ) * (1 / 2))) ^ 14 / ((14).factorial : ℝ))) := by
      have : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs0
      positivity
    nlinarith
  calc (∫ w, h w ^ 2) * ((s : ℝ) + 6 * (2654 / 10000) * ((j : ℝ) * (1 / 2)) *
        (2 * (((2654 / 10000 : ℝ) * ((j : ℝ) * (1 / 2))) ^ 14 / ((14).factorial : ℝ))))
      ≤ (∫ w, h w ^ 2) * ((θ : ℝ) * 3.1415) := mul_le_mul_of_nonneg_left hθ hν
    _ ≤ (∫ w, h w ^ 2) * ((θ : ℝ) * π) := by
        apply mul_le_mul_of_nonneg_left _ hν
        exact mul_le_mul_of_nonneg_left hπ hθ0
    _ = (θ : ℝ) * (π * ∫ w, h w ^ 2) := by ring

private theorem band17_1 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((1 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 1 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 1 (265 / 1000) (thetaq17 1) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_2 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((2 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 2 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 2 (527 / 1000) (thetaq17 2) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_3 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((3 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 3 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 3 (783 / 1000) (thetaq17 3) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_4 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((4 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 4 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 4 (1030 / 1000) (thetaq17 4) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_5 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((5 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 5 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 5 (1265 / 1000) (thetaq17 5) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_6 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((6 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 6 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 6 (1488 / 1000) (thetaq17 6) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_7 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((7 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 7 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 7 (1695 / 1000) (thetaq17 7) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_8 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((8 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 8 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 8 (1886 / 1000) (thetaq17 8) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_9 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((9 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 9 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 9 (2060 / 1000) (thetaq17 9) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_10 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((10 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 10 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 10 (2217 / 1000) (thetaq17 10) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_11 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((11 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 11 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 11 (2357 / 1000) (thetaq17 11) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_12 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((12 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 12 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 12 (2481 / 1000) (thetaq17 12) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_13 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((13 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 13 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 13 (2589 / 1000) (thetaq17 13) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_14 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((14 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 14 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 14 (2683 / 1000) (thetaq17 14) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_15 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((15 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 15 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 15 (2764 / 1000) (thetaq17 15) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_16 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((16 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 16 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 16 (2833 / 1000) (thetaq17 16) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_17 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((17 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 17 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 17 (2893 / 1000) (thetaq17 17) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_18 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((18 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 18 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 18 (2945 / 1000) (thetaq17 18) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_19 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((19 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 19 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 19 (2991 / 1000) (thetaq17 19) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_20 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((20 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 20 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 20 (3032 / 1000) (thetaq17 20) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_21 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((21 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 21 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 21 (3071 / 1000) (thetaq17 21) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17_22 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((22 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 22 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 22 (3110 / 1000) (thetaq17 22) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

private theorem band17 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) (j : ℕ)
    (h1 : 1 ≤ j) (h2 : j ≤ 24) :
    ∫ τ in Ioc 0 ((j : ℝ) * (1 / 2)), cosTransform h τ ^ 2 ≤ theta17 j * (π * ∫ w, h w ^ 2) := by
  interval_cases j
  · exact band17_1 hlog hh
  · exact band17_2 hlog hh
  · exact band17_3 hlog hh
  · exact band17_4 hlog hh
  · exact band17_5 hlog hh
  · exact band17_6 hlog hh
  · exact band17_7 hlog hh
  · exact band17_8 hlog hh
  · exact band17_9 hlog hh
  · exact band17_10 hlog hh
  · exact band17_11 hlog hh
  · exact band17_12 hlog hh
  · exact band17_13 hlog hh
  · exact band17_14 hlog hh
  · exact band17_15 hlog hh
  · exact band17_16 hlog hh
  · exact band17_17 hlog hh
  · exact band17_18 hlog hh
  · exact band17_19 hlog hh
  · exact band17_20 hlog hh
  · exact band17_21 hlog hh
  · exact band17_22 hlog hh
  · have := band_one hh (T := (23 : ℝ) * (1 / 2)) (by norm_num)
    simpa [theta17, thetaq17] using this
  · have := band_one hh (T := (24 : ℝ) * (1 / 2)) (by norm_num)
    simpa [theta17, thetaq17] using this

/-! ### Lower bounds for `k(j/2)`, `j ≤ 24`, by kernel computation over `ℚ` -/

private lemma cell_gen {κ t u τ : ℝ} (ht : 0 ≤ t) (hk : κ ≤ archKernel t) (h1 : t ≤ τ) (h2 : τ ≤ u) :
    (if κ < 0 then (u ^ 2 + 1 / 4) ^ 2 * κ else (t ^ 2 + 1 / 4) ^ 2 * κ)
      ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := by
  have hk' : κ ≤ archKernel τ := hk.trans (RH.Thesis.Golden.archKernel_mono ht h1)
  have hτ0 : 0 ≤ τ := le_trans ht h1
  split_ifs with hneg
  · have hP : (τ ^ 2 + 1 / 4) ^ 2 ≤ (u ^ 2 + 1 / 4) ^ 2 := by
      have : τ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hτ0 h2 2
      have h3 : τ ^ 2 + 1 / 4 ≤ u ^ 2 + 1 / 4 := by linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    calc (u ^ 2 + 1 / 4) ^ 2 * κ ≤ (τ ^ 2 + 1 / 4) ^ 2 * κ := by nlinarith
      _ ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := mul_le_mul_of_nonneg_left hk' (by positivity)
  · have hP : (t ^ 2 + 1 / 4) ^ 2 ≤ (τ ^ 2 + 1 / 4) ^ 2 := by
      have : t ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ ht h1 2
      have h3 : t ^ 2 + 1 / 4 ≤ τ ^ 2 + 1 / 4 := by linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    exact mul_le_mul hP hk' (not_lt.mp hneg) (by positivity)

private theorem cell17 {j : ℕ} (hj : j ≤ 24) {τ : ℝ} (h1 : (j : ℝ) / 2 ≤ τ) (h2 : τ ≤ ((j : ℝ) + 1) / 2) :
    phi17 j ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ :=
  cell_gen (by positivity) (RH.Thesis.CC.Band.kappaq_le j hj) h1 h2

private theorem tail17 {τ : ℝ} (h : (12 : ℝ) < τ) : phi17 24 ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := by
  have hneg : ¬ ((kappaq 24 : ℚ) : ℝ) < 0 := by norm_num [kappaq]
  have := cell_gen (κ := (kappaq 24 : ℝ)) (t := ((24 : ℕ) : ℝ) / 2) (u := τ) (τ := τ) (by positivity)
    (RH.Thesis.CC.Band.kappaq_le 24 le_rfl) (by norm_num; linarith) le_rfl
  rw [if_neg hneg] at this
  unfold phi17
  rw [if_neg hneg]
  exact this

private theorem numeric_cert17 :
    0 ≤ phi17 24 + ∑ i ∈ Finset.range 24, min 0 (phi17 i - phi17 (i + 1)) * theta17 (i + 1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, phi17, kappaq, theta17, thetaq17]
  norm_num [min_def]

/-- Archimedean positivity at levels `log x ≤ 0.5308` (`x ≤ 17/10`) from the proved band bounds. -/
private theorem arch_nonneg_Q_17 {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) (hlog : Real.log x ≤ 0.5308) :
    0 ≤ ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
  by_cases hI : IntegrableOn (fun τ => ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ) (Ioi 0)
  swap
  · rw [integral_undef hI]
  have hsq := RH.Thesis.CC.integrable_cosTransform_sq hh
  have hcb := RH.Thesis.CC.cumulative_bathtub (W := fun τ => (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ)
    (e := fun τ => cosTransform h τ ^ 2) (δ := 1 / 2) (T := π * ∫ w, h w ^ 2) (by norm_num) 24 phi17 theta17
    (fun τ => sq_nonneg _) hsq.integrableOn
    (by
      refine hI.congr_fun (fun τ _ => ?_) measurableSet_Ioi
      simp only; ring)
    (RH.Thesis.CC.plancherel_window hh)
    (by
      intro j hj τ hτ
      apply cell17 (by omega)
      · have := hτ.1; linarith
      · have := hτ.2; linarith)
    (by
      intro τ hτ
      apply tail17
      push_cast at hτ; linarith)
    (by
      intro j h1 h2
      exact band17 hlog hh j h1 h2)
  have hM0 : 0 ≤ ∫ w, h w ^ 2 := integral_nonneg (fun w => sq_nonneg _)
  have hT0 : 0 ≤ π * ∫ w, h w ^ 2 := mul_nonneg Real.pi_pos.le hM0
  have hcert := numeric_cert17
  have e1 : ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ * cosTransform h τ ^ 2 := by
    congr 1; funext τ; ring
  rw [e1]
  refine le_trans ?_ hcb
  have : phi17 24 * (π * ∫ w, h w ^ 2)
      + (∑ i ∈ Finset.range 24, min 0 (phi17 i - phi17 (i + 1)) * theta17 (i + 1)) * (π * ∫ w, h w ^ 2)
      = (phi17 24 + ∑ i ∈ Finset.range 24, min 0 (phi17 i - phi17 (i + 1)) * theta17 (i + 1)) * (π * ∫ w, h w ^ 2) := by
    ring
  rw [this]
  exact mul_nonneg hcert hT0

/-- **Photon-free positivity at every level `1 < x ≤ 17/10`.** -/
theorem _root_.P2MW.S_RH_Thesis_CC_Band_photonFree_le_seventeen_tenths.solution : ∀ x : ℝ, 1 < x → x ≤ 17 / 10 →
    ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g := by
  intro x hx hx' g hg hM
  have hlog : Real.log x ≤ 0.5308 :=
    (Real.log_le_log (by linarith) hx').trans log_seventeen_tenths_le
  obtain ⟨h, hh, hgh⟩ := RH.Thesis.CC.exists_Qpre hx hg hM
  have hgeq : g = fun w => h w / 4 - deriv (deriv h) w := funext hgh
  have hcs : HasCompactSupport h := RH.Thesis.CC.window_hasCompactSupport hh
  have hfour : ∀ τ, cosTransform g τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := by
    intro τ; rw [hgeq]; exact RH.Thesis.CC.cosTransform_Q hh.smooth hcs τ
  have harch := arch_nonneg_Q_17 hh hlog
  have e : ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
    congr 1; funext τ; rw [hfour]
  have hlt : x < 2 := by linarith
  unfold weilForm
  rw [hM, RH.Thesis.CC.primeComb_eq_zero_of_lt_two hx hlt, e]
  have : 0 ≤ (1 / π) * ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ :=
    mul_nonneg (by positivity) harch
  linarith

end level17

end RH.Thesis.CC.Band

end
