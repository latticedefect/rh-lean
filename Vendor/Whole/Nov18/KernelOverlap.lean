-- VENDORED from intake/raw/plans_2026-11-18/overlap_gap/KernelOverlap.lean@8e09fae48 (whole file, sealed as it is; source sha256 eb687e110a99249ab4cc825bc244cc967eb00423eefc10e2914470664d51b82d): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
The ground-state overlap door with the kernel of `ξ` itself, uncut.

A ground state vanishes outside its window, so its overlap with the kernel cut sharply at the window's edge is its
overlap `∫ θ Φ` with the kernel itself. Its overlap with the smooth cut `Φ_X`, `X = (log x)/2 − 1`, differs from that
by at most `(a + ½) C₀ e^{−3X}` (`abs_overlap_kernel_sub_cut_le`), which tends to 0 as the level grows. So an
overlap of at least `δ` with the kernel gives an overlap of at least `δ/2` with the smooth cut from some level on, and
the cut door `riemannHypothesis_of_cut_overlap` applies (`riemannHypothesis_of_xiKernel_overlap`).
-/
import Vendor.Whole.Nov18.GroundStateExists
import Vendor.Whole.Nov17.KernelCut

open MeasureTheory Set Filter Topology RH.Thesis RH.Connections.NullWindow

namespace RH.OverlapGap

/-- Let `θ` be an `L²` function with `∫ θ² = 1` that vanishes outside `[−a, a]`, `a ≥ 0`, and let `C₀ ≥ 0` bound the
kernel of `ξ` as `|Φ(u)| ≤ C₀ e^{−3|u|}`. Then for every cut `X ≥ 0`, `|∫ θ Φ − ∫ θ Φ_X| ≤ (a + ½) C₀ e^{−3X}`, where
`Φ_X = xiCut X`: the two overlaps differ by at most the kernel's tail beyond the cut. On the ground-state overlap
route (the uncut-kernel door `riemannHypothesis_of_xiKernel_overlap`). -/
theorem abs_overlap_kernel_sub_cut_le {θ : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hL : MemLp θ 2 volume)
    (hsupp : ∀ w, a < |w| → θ w = 0) (hunit : ∫ w, θ w ^ 2 = 1) {C₀ : ℝ} (hC0 : 0 ≤ C₀)
    (hC : ∀ u, |xiKernel u| ≤ C₀ * Real.exp (-(3 * |u|))) {X : ℝ} (hX : 0 ≤ X) :
    |(∫ w, θ w * xiKernel w) - ∫ w, θ w * xiCut X w| ≤ (a + 1 / 2) * (C₀ * Real.exp (-(3 * X))) := by
  have hθ : Integrable θ := integrable_of_memLp_support hL hsupp
  have hN := integral_abs_le_of_unit ha hL hsupp hunit
  have hbd : ∀ {g : ℝ → ℝ}, AEStronglyMeasurable g volume → ∀ B : ℝ, (∀ w, |g w| ≤ B) →
      Integrable fun w => θ w * g w := by
    intro g hg B hB
    refine Integrable.mono' (hθ.norm.const_mul B) (hθ.aestronglyMeasurable.mul hg)
      (Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB w) (abs_nonneg _)
  have hK : ∀ w, |xiKernel w| ≤ C₀ := fun w =>
    (hC w).trans (mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.mpr (by
      have := abs_nonneg w
      linarith)))
  have hI1 : Integrable fun w => θ w * xiKernel w :=
    hbd xiKernel_measurable.aestronglyMeasurable C₀ hK
  have hI2 : Integrable fun w => θ w * xiCut X w :=
    hbd (xiCut_measurable X).aestronglyMeasurable C₀ fun w => (abs_xiCut_le X w).trans (hK w)
  rw [← integral_sub hI1 hI2]
  set K : ℝ := C₀ * Real.exp (-(3 * X)) with hKdef
  have hpt : ∀ w, ‖θ w * xiKernel w - θ w * xiCut X w‖ ≤ |θ w| * K := by
    intro w
    have e : θ w * xiKernel w - θ w * xiCut X w = θ w * xiTail X w := by
      show θ w * xiKernel w - θ w * xiCut X w = θ w * (xiKernel w - xiCut X w)
      ring
    rw [e, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_xiTail_le_exp hC0 hC hX w) (abs_nonneg _)
  have key := norm_integral_le_of_norm_le (hθ.abs.mul_const K) (Eventually.of_forall hpt)
  rw [integral_mul_const, Real.norm_eq_abs] at key
  have hK0 : 0 ≤ K := by positivity
  calc |∫ w, (θ w * xiKernel w - θ w * xiCut X w)| ≤ (∫ w, |θ w|) * K := key
    _ ≤ (a + 1 / 2) * K := mul_le_mul_of_nonneg_right hN hK0

/-- The uncut-kernel door. Ground states `θ k` at levels `x k` tending to infinity, with eigenvalues `m k`, whose
overlap `|∫ θ_k Φ|` with the kernel of `ξ` itself stays at least one `δ > 0`, give Mathlib's `RiemannHypothesis`: from
some level on the overlap with the cut `xiCut ((log x k)/2 − 1)` is at least `δ/2`, and
`riemannHypothesis_of_cut_overlap` applies. On the ground-state overlap route: the cut door with no cut in its input.
-/
theorem riemannHypothesis_of_xiKernel_overlap (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (m : ℕ → ℝ)
    (θ : ℕ → ℝ → ℝ) (hgs : ∀ k, IsGroundState (x k) (m k) (θ k)) (δ : ℝ) (hδ : 0 < δ)
    (hov : ∀ k, δ ≤ |∫ w, θ k w * xiKernel w|) : _root_.RiemannHypothesis := by
  obtain ⟨C₀, hC0, hC⟩ := xiKernel_abs_le_exp3
  set K : ℝ := C₀ * Real.exp 3 with hKdef
  have hK0 : 0 ≤ K := by positivity
  have ha : Tendsto (fun k => Real.log (x k) / 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp hx).atTop_div_const (by norm_num)
  have hF : Tendsto (fun a : ℝ => (a + 1 / 2) * (K * Real.exp (-a))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero
    have h3 := ((h1.add (h2.const_mul (1 / 2))).const_mul K)
    rw [mul_zero, add_zero, mul_zero] at h3
    refine h3.congr fun a => ?_
    ring
  have hsmall : ∀ᶠ k in atTop, (Real.log (x k) / 2 + 1 / 2) * (K * Real.exp (-(Real.log (x k) / 2))) ≤ δ / 2 :=
    (hF.comp ha).eventually (Iic_mem_nhds (by positivity))
  have hbig : ∀ᶠ k in atTop, Real.exp 2 ≤ x k := hx.eventually_ge_atTop _
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hsmall.and hbig)
  have hov' : ∀ k, δ / 2 ≤ |∫ w, θ (k + k₀) w * xiCut (Real.log (x (k + k₀)) / 2 - 1) w| := by
    intro k
    obtain ⟨hs, hb⟩ := hk₀ (k + k₀) (Nat.le_add_left k₀ k)
    obtain ⟨_, hL, _, hsupp, hunit, _⟩ := hgs (k + k₀)
    set a : ℝ := Real.log (x (k + k₀)) / 2 with hadef
    have ha1 : 1 ≤ a := by
      have h1 : Real.log (Real.exp 2) ≤ Real.log (x (k + k₀)) :=
        Real.log_le_log (Real.exp_pos 2) hb
      rw [Real.log_exp] at h1
      rw [hadef]
      linarith
    have hcmp := abs_overlap_kernel_sub_cut_le (by linarith) hL hsupp hunit hC0 hC (X := a - 1) (by linarith)
    have e3 : C₀ * Real.exp (-(3 * (a - 1))) ≤ K * Real.exp (-a) := by
      rw [hKdef, mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC0
    have hd : |(∫ w, θ (k + k₀) w * xiKernel w) - ∫ w, θ (k + k₀) w * xiCut (a - 1) w| ≤ δ / 2 :=
      hcmp.trans ((mul_le_mul_of_nonneg_left e3 (by linarith)).trans hs)
    have hplain := hov (k + k₀)
    have habs := abs_sub_abs_le_abs_sub (∫ w, θ (k + k₀) w * xiKernel w)
      (∫ w, θ (k + k₀) w * xiCut (a - 1) w)
    linarith
  exact riemannHypothesis_of_cut_overlap (fun k => x (k + k₀)) (hx.comp (tendsto_add_atTop_nat k₀))
    (fun k => m (k + k₀)) (fun k => θ (k + k₀)) (fun k => hgs (k + k₀)) (δ / 2) (by positivity) hov'

/-- The uncut-kernel door at the bottom. Levels `x k > 1` tending to infinity and a `δ > 0` such that every ground
state at the bottom of the form at each level (`RH.GroundExists.bottom`) has `|∫ θ Φ| ≥ δ` give Mathlib's
`RiemannHypothesis`; the ground states come from `RH.GroundExists.groundState_exists_of_one_lt`. On the ground-state
overlap route: the input of `RH.GroundExists.riemannHypothesis_of_ground_overlap` with the kernel uncut. -/
theorem riemannHypothesis_of_ground_xiKernel_overlap (x : ℕ → ℝ) (hx : Tendsto x atTop atTop)
    (hx1 : ∀ k, 1 < x k) (δ : ℝ) (hδ : 0 < δ)
    (hov : ∀ k θ, IsGroundState (x k) (RH.GroundExists.bottom (x k)) θ → δ ≤ |∫ w, θ w * xiKernel w|) :
    _root_.RiemannHypothesis := by
  choose θ hθ using fun k => RH.GroundExists.groundState_exists_of_one_lt (hx1 k)
  exact riemannHypothesis_of_xiKernel_overlap x hx _ θ hθ δ hδ fun k => hov k (θ k) (hθ k)

/-- Under the hypotheses of `riemannHypothesis_of_ground_xiKernel_overlap`, for every `n ≥ 3` with photon-free
positivity at level `n` (`PFLevel n`), the Weil form at level `n` is nonnegative on every window of level `n + 1` with
zero pole moment. This is the statement of `RH.Stitch.TransferStep.widen_core_ge_three`, obtained through
`widen_core_iff_riemannHypothesis`. On the ground-state overlap route: it gives the root's widening step from the
overlap with the uncut kernel. -/
theorem widen_core_ge_three_of_ground_xiKernel_overlap (x : ℕ → ℝ) (hx : Tendsto x atTop atTop)
    (hx1 : ∀ k, 1 < x k) (δ : ℝ) (hδ : 0 < δ)
    (hov : ∀ k θ, IsGroundState (x k) (RH.GroundExists.bottom (x k)) θ → δ ≤ |∫ w, θ w * xiKernel w|)
    (n : ℕ) (hn : 3 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g :=
  (RH.ConnectLeeYang.widen_core_iff_riemannHypothesis.mpr
    (riemannHypothesis_of_ground_xiKernel_overlap x hx hx1 δ hδ hov)) n (by omega) h

end RH.OverlapGap

#print axioms RH.OverlapGap.abs_overlap_kernel_sub_cut_le
#print axioms RH.OverlapGap.riemannHypothesis_of_xiKernel_overlap
#print axioms RH.OverlapGap.riemannHypothesis_of_ground_xiKernel_overlap
#print axioms RH.OverlapGap.widen_core_ge_three_of_ground_xiKernel_overlap
