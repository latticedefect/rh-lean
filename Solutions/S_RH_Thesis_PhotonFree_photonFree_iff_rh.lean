-- GENERATED from intake/raw/plans_2026-10-30/window_doors/PhotonFreeCriterion.lean@cc91f7e (namespace RiemannHypothesis.PhotonFree, lines 129-218) :: RiemannHypothesis.PhotonFree.photonFree_iff_rh
-- (intake copy intake/raw/plans_2026-10-30/window_doors/PhotonFreeCriterion.lean: the plan's code block verbatim; compiled at the pin as module RHWindow.PhotonFree = the
-- config preamble + lines 129-218 of the copy) with helpers from RiemannHypothesis/Xi.lean, RiemannHypothesis/RealZeros.lean.
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_PhotonFree_photonFree_iff_rh.solution`;
-- 20 inline helper(s) kept `private` in their source namespaces: ['xi_zero', 'xi_one', 'xi_eq_completed', 'xi_zero_iff', 'pairedEta', 'paired_term_norm_le', 'summable_paired_majorant', 'paired_term_cast', 'real_paired_pos', 'real_paired_le_majorant', 'real_paired_summable', 'real_paired_tsum_pos', 'pairedEta_ofReal', 'pairedEta_differentiableAt', 'summable_shifted_zeta', 'zeta_eq_tsum_shifted', 'pairedEta_eq_of_one_lt_re', 'pairedEta_eq_mul_zeta_of_mem_Ioo', 'riemannZeta_ne_zero_of_mem_Ioo', 'xiZero_im_ne_zero'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_PhotonFree_exists_photonFree_window_neg', 'RH_Thesis_TheSwing_stability_of_rh']; bundles: ['Def_RH_Thesis_PhotonFree', 'Def_RH_Thesis_WeilForm', 'Def_RH_Thesis_Xi', 'Def_RH_Thesis_Zeros'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit11.json (gen.py --units unit11).
-- Renaming: namespace `RiemannHypothesis` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_PhotonFree
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Xi
import Definitions.Def_RH_Thesis_Zeros
import Theorems.Thm_RH_Thesis_PhotonFree_exists_photonFree_window_neg
import Theorems.Thm_RH_Thesis_TheSwing_stability_of_rh
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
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
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergence

section

namespace RH.Thesis.Xi

open Complex

@[simp] private theorem xi_zero : xi 0 = 1 / 2 := by simp [xi]

@[simp] private theorem xi_one : xi 1 = 1 / 2 := by simp [xi]

/-- Away from the poles of Λ, ξ is `s(s−1)/2·Λ(s)`. -/
private theorem xi_eq_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (s - 1) / 2 * completedRiemannZeta s := by
  rw [completedRiemannZeta_eq, xi]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

/-- **The zeros of ξ are exactly the nontrivial zeros of ζ** (Γℝ never
vanishes; ζ's trivial zeros are cancelled; the pole factors are cleared
by `s(s−1)/2`). -/
private theorem xi_zero_iff (ρ : ℂ) : xi ρ = 0 ↔ IsNontrivialZero ρ := by
  unfold IsNontrivialZero
  rcases eq_or_ne ρ 0 with rfl | hρ0
  · constructor
    · intro h
      rw [xi_zero] at h
      norm_num at h
    · rintro ⟨-, h, -⟩
      simp at h
  rcases eq_or_ne ρ 1 with rfl | hρ1
  · constructor
    · intro h
      rw [xi_one] at h
      norm_num at h
    · rintro ⟨-, -, h⟩
      simp at h
  · rw [xi_eq_completed hρ0 hρ1]
    have hne : (ρ * (ρ - 1) / 2 : ℂ) ≠ 0 :=
      div_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1)) two_ne_zero
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h1 | hcz
      · exact absurd h1 hne
      · have hζ : riemannZeta ρ = 0 := by
          rw [riemannZeta_def_of_ne_zero hρ0, hcz, zero_div]
        refine ⟨hζ, ?_, ?_⟩
        · by_contra hle
          push_neg at hle
          have hcz' : completedRiemannZeta (1 - ρ) = 0 :=
            (completedRiemannZeta_one_sub ρ).trans hcz
          have h1ρ_ne : (1 : ℂ) - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
          have hζ' : riemannZeta (1 - ρ) = 0 := by
            rw [riemannZeta_def_of_ne_zero h1ρ_ne, hcz', zero_div]
          have hre : (1 : ℝ) ≤ (1 - ρ).re := by
            rw [Complex.sub_re, Complex.one_re]
            linarith
          exact riemannZeta_ne_zero_of_one_le_re hre hζ'
        · by_contra hge
          push_neg at hge
          exact riemannZeta_ne_zero_of_one_le_re hge hζ
    · rintro ⟨hζ, hre0, hre1⟩
      have hGne : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre0
      have hdef := riemannZeta_def_of_ne_zero hρ0
      rw [hζ] at hdef
      have hcz : completedRiemannZeta ρ = 0 :=
        (div_eq_zero_iff.mp hdef.symm).resolve_right hGne
      rw [mul_eq_zero]
      right
      exact hcz

end RH.Thesis.Xi

end

section

namespace RH.Thesis

open Filter Topology Finset

/-- **The paired eta series**: `Σ_k ((2k+1)^{-s} − (2k+2)^{-s})`. Absolutely convergent on
`{Re s > 0}`, equal to `(1 − 2^{1−s})·ζ(s)` there (proved on `Re s > 1` directly, extended by
the identity theorem). -/
private noncomputable def pairedEta (s : ℂ) : ℂ :=
  ∑' k : ℕ, ((2 * (k : ℂ) + 1) ^ (-s) - (2 * (k : ℂ) + 2) ^ (-s))

/-- **The bracket bound** (the single estimate both summability results stand on): for
`Re s ≥ 0`, `‖(2k+1)^{-s} − (2k+2)^{-s}‖ ≤ ‖s‖·(k+1)^{-Re s − 1}`. Proof: the mean value
inequality (`norm_image_sub_le_of_norm_deriv_le_segment'`) for `t ↦ exp(−s·t)` on the segment
`[log(2k+1), log(2k+2)]`, whose derivative has norm `‖s‖·e^{−Re s·t} ≤ ‖s‖·(2k+1)^{−Re s}`,
and the segment has length `log((2k+2)/(2k+1)) ≤ 1/(2k+1)` (`Real.log_le_sub_one_of_pos`). -/
private lemma paired_term_norm_le (k : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(2 * (k : ℂ) + 1) ^ (-s) - (2 * (k : ℂ) + 2) ^ (-s)‖
      ≤ ‖s‖ * ((k : ℝ) + 1) ^ (-s.re - 1) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have ha0 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hb0 : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
  have hab : (2 * (k : ℝ) + 1 : ℝ) ≤ 2 * (k : ℝ) + 2 := by linarith
  have hLab : Real.log (2 * (k : ℝ) + 1) ≤ Real.log (2 * (k : ℝ) + 2) :=
    Real.log_le_log ha0 hab
  -- the two cpow's as values of `t ↦ exp (−s·t)` at the logs of the bases
  have hcast_a : (2 * (k : ℂ) + 1) = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have hcast_b : (2 * (k : ℂ) + 2) = ((2 * (k : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
  have hexp_a : (2 * (k : ℂ) + 1) ^ (-s)
      = Complex.exp (-s * (Real.log (2 * (k : ℝ) + 1) : ℂ)) := by
    rw [hcast_a, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha0.ne') (-s),
      ← Complex.ofReal_log ha0.le, mul_comm]
  have hexp_b : (2 * (k : ℂ) + 2) ^ (-s)
      = Complex.exp (-s * (Real.log (2 * (k : ℝ) + 2) : ℂ)) := by
    rw [hcast_b, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb0.ne') (-s),
      ← Complex.ofReal_log hb0.le, mul_comm]
  -- derivative of the interpolating path (restriction of an entire function to ℝ)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (-s * u))
      (Complex.exp (-s * t) * (-s)) t := by
    intro t
    have hC : HasDerivAt (fun w : ℂ => Complex.exp (-s * w))
        (Complex.exp (-s * (t : ℂ)) * (-s)) (t : ℂ) := by
      simpa using ((hasDerivAt_id ((t : ℝ) : ℂ)).const_mul (-s)).cexp
    exact hC.comp_ofReal
  -- derivative bound on the segment
  have hbound : ∀ t ∈ Set.Ico (Real.log (2 * (k : ℝ) + 1)) (Real.log (2 * (k : ℝ) + 2)),
      ‖Complex.exp (-s * t) * (-s)‖ ≤ (2 * (k : ℝ) + 1) ^ (-s.re) * ‖s‖ := by
    intro t ht
    rw [norm_mul, norm_neg, Complex.norm_exp]
    have hre : (-s * (t : ℂ)).re = -(s.re * t) := by
      simp [Complex.mul_re]
    rw [hre]
    have hexp_le : Real.exp (-(s.re * t)) ≤ (2 * (k : ℝ) + 1) ^ (-s.re) := by
      rw [Real.rpow_def_of_pos ha0]
      apply Real.exp_le_exp.mpr
      nlinarith [ht.1, hs]
    exact mul_le_mul_of_nonneg_right hexp_le (norm_nonneg s)
  -- mean value inequality on the segment
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u : ℝ => Complex.exp (-s * u))
    (f' := fun u : ℝ => Complex.exp (-s * u) * (-s))
    (a := Real.log (2 * (k : ℝ) + 1)) (b := Real.log (2 * (k : ℝ) + 2))
    (C := (2 * (k : ℝ) + 1) ^ (-s.re) * ‖s‖)
    (fun t _ => (hderiv t).hasDerivWithinAt) hbound
    (Real.log (2 * (k : ℝ) + 2)) (Set.right_mem_Icc.mpr hLab)
  -- the segment is short: `log(b/a) ≤ b/a − 1 = 1/a`
  have hlog : Real.log (2 * (k : ℝ) + 2) - Real.log (2 * (k : ℝ) + 1)
      ≤ 1 / (2 * (k : ℝ) + 1) := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    have h2 : (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1) - 1 = 1 / (2 * (k : ℝ) + 1) := by
      field_simp
      ring
    calc Real.log ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1))
        ≤ (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
      _ = 1 / (2 * (k : ℝ) + 1) := h2
  have hchain : ‖(2 * (k : ℂ) + 1) ^ (-s) - (2 * (k : ℂ) + 2) ^ (-s)‖
      ≤ ((2 * (k : ℝ) + 1) ^ (-s.re) * ‖s‖) * (1 / (2 * (k : ℝ) + 1)) := by
    rw [hexp_a, hexp_b, norm_sub_rev]
    exact le_trans hmvt (mul_le_mul_of_nonneg_left hlog (by positivity))
  -- pass to the `(k+1)`-majorant: base-antitone rpow + antitone reciprocal
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hka : (k : ℝ) + 1 ≤ 2 * (k : ℝ) + 1 := by linarith
  have hf1 : (2 * (k : ℝ) + 1) ^ (-s.re) ≤ ((k : ℝ) + 1) ^ (-s.re) :=
    Real.rpow_le_rpow_of_nonpos hk1 hka (neg_nonpos.mpr hs)
  have hf2 : 1 / (2 * (k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
    one_div_le_one_div_of_le hk1 hka
  calc ‖(2 * (k : ℂ) + 1) ^ (-s) - (2 * (k : ℂ) + 2) ^ (-s)‖
      ≤ ((2 * (k : ℝ) + 1) ^ (-s.re) * ‖s‖) * (1 / (2 * (k : ℝ) + 1)) := hchain
    _ ≤ (((k : ℝ) + 1) ^ (-s.re) * ‖s‖) * (1 / ((k : ℝ) + 1)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hf1 (norm_nonneg s)) hf2
          (by positivity) (by positivity)
    _ = ‖s‖ * (((k : ℝ) + 1) ^ (-s.re) * ((k : ℝ) + 1) ^ (-1 : ℝ)) := by
        rw [Real.rpow_neg_one, one_div]; ring
    _ = ‖s‖ * ((k : ℝ) + 1) ^ (-s.re - 1) := by
        rw [← Real.rpow_add hk1]
        congr 1

/-- The summable majorant `k ↦ (k+1)^{−c−1}` for `c > 0` (shifted `p`-series, `p = c+1 > 1`). -/
private lemma summable_paired_majorant {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-c - 1)) := by
  have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (c + 1)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  have h2 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ (c + 1)) :=
    (summable_nat_add_iff 1).mpr h1
  refine h2.congr fun k => ?_
  push_cast
  rw [show (-c - 1 : ℝ) = -(c + 1) by ring,
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1), one_div]

/-- Cast bridge: the real bracket coincides with the complex bracket at real `σ`. -/
private lemma paired_term_cast (σ : ℝ) (k : ℕ) :
    (((2 * (k : ℝ) + 1) ^ (-σ) - (2 * (k : ℝ) + 2) ^ (-σ) : ℝ) : ℂ)
      = (2 * (k : ℂ) + 1) ^ (-(σ : ℂ)) - (2 * (k : ℂ) + 2) ^ (-(σ : ℂ)) := by
  have h1 : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) ≤ 2 * (k : ℝ) + 2 := by positivity
  rw [Complex.ofReal_sub, Complex.ofReal_cpow h1, Complex.ofReal_cpow h2]
  push_cast
  ring_nf

/-- **Stage 1a — strict bracket positivity** at real `σ > 0`: `t ↦ t^{−σ}` is strictly
decreasing on `(0,∞)`, so each paired difference is strictly positive. -/
private lemma real_paired_pos {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    0 < (2 * (k : ℝ) + 1) ^ (-σ) - (2 * (k : ℝ) + 2) ^ (-σ) := by
  have h1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
  have h3 : (2 * (k : ℝ) + 2) ^ (-σ) < (2 * (k : ℝ) + 1) ^ (-σ) := by
    rw [Real.rpow_neg h1.le, Real.rpow_neg h2.le]
    exact (inv_lt_inv₀ (Real.rpow_pos_of_pos h2 σ) (Real.rpow_pos_of_pos h1 σ)).mpr
      (Real.rpow_lt_rpow h1.le (by linarith) hσ)
  linarith

/-- The real bracket obeys the same majorant (via the cast bridge and the norm bound). -/
private lemma real_paired_le_majorant {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    (2 * (k : ℝ) + 1) ^ (-σ) - (2 * (k : ℝ) + 2) ^ (-σ)
      ≤ σ * ((k : ℝ) + 1) ^ (-σ - 1) := by
  have h := paired_term_norm_le (s := (σ : ℂ)) k (by simpa using hσ.le)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ] at h
  simp only [Complex.ofReal_re] at h
  calc (2 * (k : ℝ) + 1) ^ (-σ) - (2 * (k : ℝ) + 2) ^ (-σ)
      ≤ |(2 * (k : ℝ) + 1) ^ (-σ) - (2 * (k : ℝ) + 2) ^ (-σ)| := le_abs_self _
    _ = ‖(((2 * (k : ℝ) + 1) ^ (-σ) - (2 * (k : ℝ) + 2) ^ (-σ) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖(2 * (k : ℂ) + 1) ^ (-(σ : ℂ)) - (2 * (k : ℂ) + 2) ^ (-(σ : ℂ))‖ := by
        rw [paired_term_cast]
    _ ≤ σ * ((k : ℝ) + 1) ^ (-σ - 1) := h

/-- The real paired series is summable for `σ > 0`. -/
private lemma real_paired_summable {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun k : ℕ => (2 * (k : ℝ) + 1) ^ (-σ) - (2 * (k : ℝ) + 2) ^ (-σ)) :=
  Summable.of_nonneg_of_le (fun k => (real_paired_pos hσ k).le)
    (fun k => real_paired_le_majorant hσ k) ((summable_paired_majorant hσ).mul_left σ)

/-- **Stage 1 — positivity of the real paired sum** for `σ > 0`. -/
private lemma real_paired_tsum_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < ∑' k : ℕ, ((2 * (k : ℝ) + 1) ^ (-σ) - (2 * (k : ℝ) + 2) ^ (-σ)) :=
  (real_paired_summable hσ).tsum_pos (fun k => (real_paired_pos hσ k).le) 0
    (real_paired_pos hσ 0)

/-- At real `σ`, `pairedEta σ` is the cast of the real paired sum. -/
private lemma pairedEta_ofReal (σ : ℝ) :
    pairedEta (σ : ℂ)
      = ((∑' k : ℕ, ((2 * (k : ℝ) + 1) ^ (-σ) - (2 * (k : ℝ) + 2) ^ (-σ)) : ℝ) : ℂ) := by
  unfold pairedEta
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun k => (paired_term_cast σ k).symm

/-- **Stage 2 — holomorphy** of `pairedEta` on `{Re s > 0}`: Weierstrass M-test on the open
slab `{Re s > Re s₀/2} ∩ ball 0 (‖s₀‖+1)` with majorant `(‖s₀‖+1)·(k+1)^{−Re s₀/2 − 1}`, then
the locally-uniform-limit theorem (`TendstoLocallyUniformlyOn.differentiableOn`) — the
`Hadamard.xiProduct_differentiable` pattern with sums in place of products. -/
private lemma pairedEta_differentiableAt {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    DifferentiableAt ℂ pairedEta s₀ := by
  have hε : 0 < s₀.re / 2 := half_pos hs₀
  have hVopen : IsOpen ({s : ℂ | s₀.re / 2 < s.re} ∩ Metric.ball 0 (‖s₀‖ + 1)) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hs₀V : s₀ ∈ {s : ℂ | s₀.re / 2 < s.re} ∩ Metric.ball 0 (‖s₀‖ + 1) :=
    ⟨half_lt_self hs₀, by simp [Metric.mem_ball, dist_zero_right]⟩
  have hu : Summable (fun k : ℕ => (‖s₀‖ + 1) * ((k : ℝ) + 1) ^ (-(s₀.re / 2) - 1)) :=
    (summable_paired_majorant hε).mul_left _
  have hfu : ∀ (k : ℕ), ∀ s ∈ {s : ℂ | s₀.re / 2 < s.re} ∩ Metric.ball 0 (‖s₀‖ + 1),
      ‖(2 * (k : ℂ) + 1) ^ (-s) - (2 * (k : ℂ) + 2) ^ (-s)‖
        ≤ (‖s₀‖ + 1) * ((k : ℝ) + 1) ^ (-(s₀.re / 2) - 1) := by
    intro k s hs
    have h1 : s₀.re / 2 < s.re := hs.1
    have h2 : ‖s‖ < ‖s₀‖ + 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hs.2
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    calc ‖(2 * (k : ℂ) + 1) ^ (-s) - (2 * (k : ℂ) + 2) ^ (-s)‖
        ≤ ‖s‖ * ((k : ℝ) + 1) ^ (-s.re - 1) := paired_term_norm_le k (by linarith)
      _ ≤ (‖s₀‖ + 1) * ((k : ℝ) + 1) ^ (-(s₀.re / 2) - 1) := by
          apply mul_le_mul h2.le
            (Real.rpow_le_rpow_of_exponent_le hk1 (by linarith))
            (by positivity) (by positivity)
  have htu := tendstoUniformlyOn_tsum_nat hu hfu
  have hdiff : DifferentiableOn ℂ
      (fun s : ℂ => ∑' k : ℕ, ((2 * (k : ℂ) + 1) ^ (-s) - (2 * (k : ℂ) + 2) ^ (-s)))
      ({s : ℂ | s₀.re / 2 < s.re} ∩ Metric.ball 0 (‖s₀‖ + 1)) := by
    refine htu.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun N => ?_) hVopen
    refine (Differentiable.fun_sum fun k _ => ?_).differentiableOn
    have hb1 : (2 * (k : ℂ) + 1) ≠ 0 := by
      have h0 : (2 * k + 1 : ℕ) ≠ 0 := by omega
      have h := Nat.cast_ne_zero (R := ℂ) |>.mpr h0
      push_cast at h
      exact h
    have hb2 : (2 * (k : ℂ) + 2) ≠ 0 := by
      have h0 : (2 * k + 2 : ℕ) ≠ 0 := by omega
      have h := Nat.cast_ne_zero (R := ℂ) |>.mpr h0
      push_cast at h
      exact h
    exact (differentiable_id.neg.const_cpow (Or.inl hb1)).sub
      (differentiable_id.neg.const_cpow (Or.inl hb2))
  exact hdiff.differentiableAt (hVopen.mem_nhds hs₀V)

/-- The shifted zeta series `Σ (n+1)^{-s}` is summable for `Re s > 1`. -/
private lemma summable_shifted_zeta {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ((n : ℂ) + 1) ^ (-s)) := by
  have h0 : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) := Complex.summable_one_div_nat_cpow.mpr hs
  have h1 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ s) :=
    (summable_nat_add_iff 1).mpr h0
  refine h1.congr fun n => ?_
  push_cast
  rw [Complex.cpow_neg, one_div]

/-- `ζ(s)` as the shifted series in `cpow_neg` form, `Re s > 1`. -/
private lemma zeta_eq_tsum_shifted {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ, ((n : ℂ) + 1) ^ (-s) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  exact tsum_congr fun n => by rw [Complex.cpow_neg, one_div]

/-- **Stage 3 — the identity on `{Re s > 1}`**: `pairedEta s = (1 − 2^{1−s})·ζ(s)`, by the
even/odd split of the absolutely convergent zeta series (`tsum_even_add_odd`) and the factor
`(2m)^{-s} = 2^{-s}·m^{-s}` (`Complex.mul_cpow_ofReal_nonneg`). -/
private lemma pairedEta_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    pairedEta s = (1 - 2 ^ ((1 : ℂ) - s)) * riemannZeta s := by
  have hsum := summable_shifted_zeta hs
  have hinj2 : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by
    have h' : 2 * a = 2 * b := h
    omega
  have hinj2' : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by
    have h' : 2 * a + 1 = 2 * b + 1 := h
    omega
  have he : Summable (fun k : ℕ => (((2 * k : ℕ) : ℂ) + 1) ^ (-s)) :=
    hsum.comp_injective hinj2
  have ho : Summable (fun k : ℕ => (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s)) :=
    hsum.comp_injective hinj2'
  have e1 : ∀ k : ℕ, (((2 * k : ℕ) : ℂ) + 1) = 2 * (k : ℂ) + 1 := fun k => by push_cast; ring
  have e2 : ∀ k : ℕ, (((2 * k + 1 : ℕ) : ℂ) + 1) = 2 * (k : ℂ) + 2 := fun k => by
    push_cast; ring
  have hsplit : (∑' k : ℕ, (((2 * k : ℕ) : ℂ) + 1) ^ (-s))
      + (∑' k : ℕ, (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s))
      = ∑' n : ℕ, ((n : ℂ) + 1) ^ (-s) :=
    tsum_even_add_odd (f := fun n : ℕ => ((n : ℂ) + 1) ^ (-s)) he ho
  -- the odd half is `2^{-s}·ζ(s)`
  have hodd_val : (∑' k : ℕ, (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s))
      = 2 ^ (-s) * riemannZeta s := by
    have e3 : ∀ k : ℕ, (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s)
        = 2 ^ (-s) * ((k : ℂ) + 1) ^ (-s) := by
      intro k
      have hmul : (((2 * k + 1 : ℕ) : ℂ) + 1) = ((2 : ℝ) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hmul, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
      norm_cast
    calc (∑' k : ℕ, (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s))
        = ∑' k : ℕ, 2 ^ (-s) * ((k : ℂ) + 1) ^ (-s) := tsum_congr e3
      _ = 2 ^ (-s) * ∑' k : ℕ, ((k : ℂ) + 1) ^ (-s) := tsum_mul_left
      _ = 2 ^ (-s) * riemannZeta s := by rw [← zeta_eq_tsum_shifted hs]
  -- hence the even half is `ζ(s) − 2^{-s}·ζ(s)`
  have heven_val : (∑' k : ℕ, (((2 * k : ℕ) : ℂ) + 1) ^ (-s))
      = riemannZeta s - 2 ^ (-s) * riemannZeta s := by
    have h := hsplit
    rw [hodd_val, ← zeta_eq_tsum_shifted hs] at h
    exact eq_sub_of_add_eq h
  unfold pairedEta
  calc (∑' k : ℕ, ((2 * (k : ℂ) + 1) ^ (-s) - (2 * (k : ℂ) + 2) ^ (-s)))
      = ∑' k : ℕ, ((((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s)) :=
        tsum_congr fun k => by rw [e1 k, e2 k]
    _ = (∑' k : ℕ, (((2 * k : ℕ) : ℂ) + 1) ^ (-s))
        - (∑' k : ℕ, (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s)) := Summable.tsum_sub he ho
    _ = (riemannZeta s - 2 ^ (-s) * riemannZeta s) - 2 ^ (-s) * riemannZeta s := by
        rw [heven_val, hodd_val]
    _ = (1 - 2 ^ ((1 : ℂ) - s)) * riemannZeta s := by
        have h2 : (2 : ℂ) ^ ((1 : ℂ) - s) = 2 * 2 ^ (-s) := by
          rw [show (1 : ℂ) - s = 1 + (-s) by ring,
            Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
        rw [h2]; ring

/-- **Stage 4 — the identity extended across `s = 1` to the real segment**: both sides are
analytic on the union of three overlapping convex open slabs
`{0 < Re < 1} ∪ {Re > 0, Im > 0} ∪ {Re > 1}` (which avoids `1` and is preconnected as a
chained union of convex sets), they agree near `2` by Stage 3, so the identity theorem
(`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`) propagates the identity to `σ ∈ (0,1)`. -/
private lemma pairedEta_eq_mul_zeta_of_mem_Ioo {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    pairedEta (σ : ℂ) = (1 - 2 ^ ((1 : ℂ) - (σ : ℂ))) * riemannZeta (σ : ℂ) := by
  -- the three slabs
  have hAopen : IsOpen ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hBopen : IsOpen ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hCopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hWopen : IsOpen (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) ∪ {s : ℂ | 1 < s.re}) :=
    (hAopen.union hBopen).union hCopen
  -- membership facts
  have hWre : ∀ s ∈ (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) ∪ {s : ℂ | 1 < s.re}), 0 < s.re := by
    rintro s ((⟨h, -⟩ | ⟨h, -⟩) | h)
    · exact h
    · exact h
    · have h1s : (1 : ℝ) < s.re := h
      linarith
  have hWne1 : ∀ s ∈ (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) ∪ {s : ℂ | 1 < s.re}), s ≠ 1 := by
    rintro s ((⟨-, h⟩ | ⟨-, h⟩) | h) rfl <;> simp at h
  -- preconnected: chained union of convex slabs through `1/2 + I` and `2 + I`
  have hApc : IsPreconnected ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hBpc : IsPreconnected ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hCpc : IsPreconnected {s : ℂ | 1 < s.re} :=
    (convex_halfSpace_re_gt 1).isPreconnected
  have hx1A : ((1 / 2 : ℝ) : ℂ) + Complex.I ∈ {s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1} := by
    constructor <;> norm_num [Complex.add_re, Complex.ofReal_re, Complex.I_re]
  have hx1B : ((1 / 2 : ℝ) : ℂ) + Complex.I ∈ {s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im} := by
    constructor
    · norm_num [Complex.add_re, Complex.ofReal_re, Complex.I_re]
    · norm_num [Complex.add_im, Complex.ofReal_im, Complex.I_im]
  have hx2B : (2 : ℂ) + Complex.I ∈ {s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im} := by
    constructor
    · norm_num [Complex.add_re, Complex.I_re]
    · norm_num [Complex.add_im, Complex.I_im]
  have hx2C : (2 : ℂ) + Complex.I ∈ {s : ℂ | 1 < s.re} := by
    norm_num [Complex.add_re, Complex.I_re]
  have hABpc : IsPreconnected (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im})) :=
    IsPreconnected.union _ hx1A hx1B hApc hBpc
  have hWpc : IsPreconnected (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) ∪ {s : ℂ | 1 < s.re}) :=
    IsPreconnected.union _ (Or.inr hx2B) hx2C hABpc hCpc
  -- both sides analytic on the union
  have hfdiff : DifferentiableOn ℂ pairedEta (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) ∪ {s : ℂ | 1 < s.re}) :=
    fun s hs => (pairedEta_differentiableAt (hWre s hs)).differentiableWithinAt
  have hfan : AnalyticOnNhd ℂ pairedEta (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) ∪ {s : ℂ | 1 < s.re}) :=
    hfdiff.analyticOnNhd hWopen
  have hgan : AnalyticOnNhd ℂ (fun z : ℂ => (1 - 2 ^ ((1 : ℂ) - z)) * riemannZeta z)
      (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) ∪ {s : ℂ | 1 < s.re}) := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => DifferentiableAt.differentiableWithinAt ?_)
      hWopen
    exact ((differentiableAt_const (1 : ℂ)).sub
      (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow
        (Or.inl two_ne_zero))).mul (differentiableAt_riemannZeta (hWne1 s hs))
  -- agreement near `2 ∈ {Re > 1}` from Stage 3
  have h2C : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
  have hev : pairedEta =ᶠ[nhds (2 : ℂ)] fun z : ℂ => (1 - 2 ^ ((1 : ℂ) - z)) * riemannZeta z :=
    Filter.eventuallyEq_of_mem (hCopen.mem_nhds h2C) fun z hz =>
      pairedEta_eq_of_one_lt_re hz
  -- identity theorem, evaluated at σ
  have hEq := hfan.eqOn_of_preconnected_of_eventuallyEq hgan hWpc (Or.inr h2C) hev
  exact hEq (Or.inl (Or.inl ⟨by simpa using h0, by simpa using h1⟩))

/-- **The former missing bridge — CLOSED (2026-07-06, paired-series route)**: `ζ` has no zeros
on the real segment `(0,1)`. At `σ ∈ (0,1)`: `pairedEta σ = (1 − 2^{1−σ})·ζ(σ)`
(`pairedEta_eq_mul_zeta_of_mem_Ioo`, Stages 2–4) while `pairedEta σ` is the cast of a strictly
positive real sum (`pairedEta_ofReal` + `real_paired_tsum_pos`, Stage 1), so `ζ(σ) = 0` would
force `pairedEta σ = 0` — contradiction. (Historical note: the first pass staked this with the
eta route blocked on Mathlib's missing eta continuation — see the corpus-search section in the
module docstring; the paired series sidesteps that gap by absolute convergence.) -/
private theorem riemannZeta_ne_zero_of_mem_Ioo {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  intro hζ
  have hid := pairedEta_eq_mul_zeta_of_mem_Ioo h0 h1
  rw [hζ, mul_zero, pairedEta_ofReal] at hid
  exact Complex.ofReal_ne_zero.mpr (real_paired_tsum_pos h0).ne' hid

/-- **The `hγ`-killer.** A zero of `ξ` never sits on the real axis: if `ξ(ρ) = 0` then `ρ` is a
nontrivial zero of `ζ` (`Xi.xi_zero_iff`), i.e. `0 < ρ.re < 1` and `ζ(ρ) = 0`; if in addition
`ρ.im = 0` then `ρ = (ρ.re : ℂ)` is real with `ρ.re ∈ (0,1)`, contradicting
`riemannZeta_ne_zero_of_mem_Ioo`. Consumed by `Retirement.lean`'s domination socket. -/
private theorem xiZero_im_ne_zero {ρ : ℂ} (hξ : Xi.xi ρ = 0) : ρ.im ≠ 0 := by
  rw [Xi.xi_zero_iff] at hξ
  obtain ⟨hζ, hre0, hre1⟩ := hξ
  intro him
  have hρeq : ρ = (ρ.re : ℂ) := by
    have h := Complex.re_add_im ρ
    rw [him, Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h.symm
  rw [hρeq] at hζ
  exact riemannZeta_ne_zero_of_mem_Ioo hre0 hre1 hζ

end RH.Thesis

end

section

namespace RH.Thesis.PhotonFree

open MeasureTheory
open RH.Thesis.Xi

/-- **Photon-free positivity is exactly RH** — no payment hypothesis. Forward: the photon-free knife. Backward:
RH ⟹ Stability (the proved explicit formula), restricted to `poleMoment = 0`. -/
theorem _root_.P2MW.S_RH_Thesis_PhotonFree_photonFree_iff_rh.solution : PhotonFreePositivity ↔ RiemannHypothesis := by
  constructor
  · intro hfree s hs
    by_contra hne
    have hxi : xi s = 0 := (xi_zero_iff s).mpr hs
    obtain ⟨x, hx, G, hG, hG0, hneg⟩ :=
      RH.Thesis.PhotonFree.exists_photonFree_window_neg s hxi hne (xiZero_im_ne_zero hxi)
    have := hfree x hx G hG hG0
    linarith
  · intro h x hx g hg _
    exact RH.Thesis.TheSwing.stability_of_rh h x hx g hg

end RH.Thesis.PhotonFree

end
