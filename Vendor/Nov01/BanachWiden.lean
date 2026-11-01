-- VENDORED from intake/raw/plans_2026-11-01/banach/BanachWiden.lean@161d30e (whole file; namespace RH.Thesis.BanachWiden; imports the vendored unit-22 module Vendor.Nov01.WidenCore): the module laid out at Gate A as Plans.Nov01.BanachWiden, minus the
-- declarations frozen in [], namespaces {'ClassicalRH': 'RH.Thesis'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit23. Do not edit; regenerate.
import Vendor.Nov01.WidenCore
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The Banach route into the stitched RH hole (2026-11-01)
Tom: "anything related to the banach or biniachi", "yea but in lean".

The thesis's `RHClose/BanachResidualClosure.lean` (2026-09-13) closed RH from a contracting golden-prime discrepancy, but
through the whole `RHClose` tower. Here the same three Banach interfaces (uniform contraction, a literal Banach map
with `T 0 = 0`, complex-time Ricci scaling `d_{k+1} = e^{-Δ_k} d_k`) are aimed at the one hole on main, unit 22's
`widen_core`, through the sealed `RH.Stitch.riemannHypothesis_of_widen_core`.

The shape is a positivity limit: a family of approximating forms `Q n k` (for instance finite matrices, one per prime
level, such as Brandt or Hecke forms) that are nonnegative on photon-free level-`(n+1)` windows, given photon-free
positivity at level `n`, and whose discrepancy from `weilForm n` contracts in `k`. Then the limit `weilForm n g` is
nonnegative, which is `widen_core`, so RH follows. The approximants may use the induction hypothesis `PFLevel n`.

Nothing here asserts the contraction or the positivity of the approximants: those are the hypotheses, and together
they are RH-strength. This proves that they are exactly enough. The `widen_budget` receipt (2026-11-01, NEG) rules out
the naive reading in `n` (the new prime's cost against the level gap is `κ₂ = 0.27`, `κ₃ = 15.9`): the contraction has to
be in the approximation index `k`, not across levels.

`inert167_*`: 167 is inert in `ℤ[i]`, `ℤ[ω]` and `ℤ[(1+√-7)/2]` (the defining polynomials have no root mod 167), so
by Deuring the CM curves `j = 1728, 0, -3375` are supersingular mod 167: the flip-fixed vertices of the 167 graph, as
the thesis's `BianchiDimensionalLadder.lean` (proved there by `sage`, not kernel) noted for the Bianchi rings.
-/

namespace RH.Thesis.BanachWiden

open RH.Thesis

/-- A real sequence whose absolute value contracts uniformly by `κ < 1` tends to `0` (from the thesis's
`BanachResidualClosure.tendsto_zero_of_uniform_contraction_vendored`, verbatim). -/
theorem tendsto_zero_of_uniform_contraction_vendored
    (d : ℕ → ℝ) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hstep : ∀ k, |d (k + 1)| ≤ κ * |d k|) :
    Filter.Tendsto d Filter.atTop (nhds 0) := by
  have hbound : ∀ k : ℕ, |d k| ≤ κ ^ k * |d 0| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          |d (k + 1)| ≤ κ * |d k| := hstep k
          _ ≤ κ * (κ ^ k * |d 0|) := mul_le_mul_of_nonneg_left ih hκ0
          _ = κ ^ (k + 1) * |d 0| := by rw [pow_succ]; ring
  have hgeom : Filter.Tendsto (fun k : ℕ => κ ^ k * |d 0|) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const |d 0|
  have habs : Filter.Tendsto (fun k : ℕ => |d k|) Filter.atTop (nhds 0) :=
    squeeze_zero (fun k => abs_nonneg (d k)) hbound hgeom
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs] using habs

/-- Nonnegative approximants whose discrepancy from `W` contracts give `0 ≤ W`. -/
theorem nonneg_of_banach_approx_vendored (W : ℝ) (q : ℕ → ℝ) (hq : ∀ k, 0 ≤ q k) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ1 : κ < 1) (hstep : ∀ k, |q (k + 1) - W| ≤ κ * |q k - W|) : 0 ≤ W := by
  have hd := tendsto_zero_of_uniform_contraction_vendored (fun k => q k - W) hκ0 hκ1 hstep
  have hq' : Filter.Tendsto q Filter.atTop (nhds W) := by
    simpa using hd.add_const W
  exact ge_of_tendsto' hq' hq

/-- Complex-time Ricci scaling `d_{k+1} = e^{-Δ_k} d_k` with `Δ_k ≥ δ` contracts by `e^{-δ}`. -/
theorem contraction_of_ricciScaling_vendored (d : ℕ → ℝ) (Δ : ℕ → ℝ) {δ : ℝ}
    (hΔ : ∀ k, δ ≤ Δ k) (hscale : ∀ k, d (k + 1) = Real.exp (-Δ k) * d k) :
    ∀ k, |d (k + 1)| ≤ Real.exp (-δ) * |d k| := by
  intro k
  rw [hscale k, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hΔ k])) (abs_nonneg _)

/-- Iterates of a Banach contraction `T` with `T 0 = 0` contract by its constant. -/
theorem contraction_of_fixedPoint_vendored (d : ℕ → ℝ) {K : NNReal} {T : ℝ → ℝ} (hT : ContractingWith K T)
    (hT0 : T 0 = 0) (hiter : ∀ k, d (k + 1) = T (d k)) : ∀ k, |d (k + 1)| ≤ (K : ℝ) * |d k| := by
  intro k
  have := hT.2.dist_le_mul (d k) 0
  rw [hT0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, ← hiter k] at this
  exact this

/-- **`widen_core` from a Banach approximation.** -/
theorem widen_core_of_banach_approx_vendored
    (Q : ℕ → ℕ → (ℝ → ℝ) → ℝ)
    (hpos : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → ∀ k, 0 ≤ Q n k g)
    (hbanach : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧
        ∀ k, |Q n (k + 1) g - weilForm (n : ℝ) g| ≤ κ * |Q n k g - weilForm (n : ℝ) g|) :
    ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g := by
  intro n hn hPF g hg hM
  obtain ⟨κ, hκ0, hκ1, hstep⟩ := hbanach n hn g hg hM
  exact nonneg_of_banach_approx_vendored _ (fun k => Q n k g) (hpos n hn hPF g hg hM) hκ0 hκ1 hstep

/-- **Banach route to RH** (uniform contraction of the discrepancy). -/
theorem riemannHypothesis_of_banach_approx_vendored
    (Q : ℕ → ℕ → (ℝ → ℝ) → ℝ)
    (hpos : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → ∀ k, 0 ≤ Q n k g)
    (hbanach : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧
        ∀ k, |Q n (k + 1) g - weilForm (n : ℝ) g| ≤ κ * |Q n k g - weilForm (n : ℝ) g|) :
    _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core_vendored (widen_core_of_banach_approx_vendored Q hpos hbanach)

/-- **Ricci-scaling route to RH**: the discrepancy is covariant under a complex-time advance `Δ_k ≥ δ > 0`. -/
theorem riemannHypothesis_of_ricciScaling_approx_vendored
    (Q : ℕ → ℕ → (ℝ → ℝ) → ℝ)
    (hpos : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → ∀ k, 0 ≤ Q n k g)
    (hscale : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ δ : ℝ, 0 < δ ∧ ∃ Δ : ℕ → ℝ, (∀ k, δ ≤ Δ k) ∧
        ∀ k, Q n (k + 1) g - weilForm (n : ℝ) g = Real.exp (-Δ k) * (Q n k g - weilForm (n : ℝ) g)) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_banach_approx_vendored Q hpos ?_
  intro n hn g hg hM
  obtain ⟨δ, hδ, Δ, hΔ, hs⟩ := hscale n hn g hg hM
  exact ⟨Real.exp (-δ), (Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by linarith),
    contraction_of_ricciScaling_vendored (fun k => Q n k g - weilForm (n : ℝ) g) Δ hΔ hs⟩

/-- **Literal Banach-map route to RH**: the discrepancies are iterates of one contraction fixing `0`. -/
theorem riemannHypothesis_of_fixedPoint_approx_vendored
    (Q : ℕ → ℕ → (ℝ → ℝ) → ℝ)
    (hpos : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → ∀ k, 0 ≤ Q n k g)
    (hfix : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ K : NNReal, ∃ T : ℝ → ℝ, ContractingWith K T ∧ T 0 = 0 ∧
        ∀ k, Q n (k + 1) g - weilForm (n : ℝ) g = T (Q n k g - weilForm (n : ℝ) g)) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_banach_approx_vendored Q hpos ?_
  intro n hn g hg hM
  obtain ⟨K, T, hT, hT0, hit⟩ := hfix n hn g hg hM
  exact ⟨K, K.2, hT.1, contraction_of_fixedPoint_vendored (fun k => Q n k g - weilForm (n : ℝ) g) hT hT0 hit⟩

/-- 167 is inert in `ℤ[i]`: `x² + 1` has no root mod 167, so `j = 1728` is supersingular mod 167 (Deuring). -/
theorem inert167_gauss_vendored : ∀ x : ZMod 167, x ^ 2 + 1 ≠ 0 := by decide +kernel

/-- 167 is inert in `ℤ[ω]`: `x² + x + 1` has no root mod 167, so `j = 0` is supersingular mod 167 (Deuring). -/
theorem inert167_eisenstein_vendored : ∀ x : ZMod 167, x ^ 2 + x + 1 ≠ 0 := by decide +kernel

/-- 167 is inert in `ℤ[(1+√-7)/2]`: `x² + x + 2` has no root mod 167, so `j = -3375` is supersingular mod 167. -/
theorem inert167_seven_vendored : ∀ x : ZMod 167, x ^ 2 + x + 2 ≠ 0 := by decide +kernel

end RH.Thesis.BanachWiden
