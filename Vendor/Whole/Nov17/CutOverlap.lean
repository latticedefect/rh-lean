-- VENDORED from intake/raw/plans_2026-11-17/real_axis_door/CutOverlap.lean@78f64cc30 (whole file, sealed as it is; source sha256 0a4176c768a50427c391c1f08fbc7ba323560ee53e74522d88d662c6cee0101a): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
The door for the straight cuts of the kernel of `ξ`, as a corollary of the door for the mollified cuts
(`NOTES.md` §8).

If the ground states keep an overlap `δ` with the cut kernel `Φ_X` itself, they keep an overlap `δ/2` with `ρ ⋆ Φ_X'`
for one narrow normalised bump `ρ`, from some level on: `ρ ⋆ Φ` is close to `Φ` in `L²` (the kernel is continuous
and decays, so dominated convergence applies along bumps of radius tending to 0), and the two tails are small against
a unit `L²` function of the level. The door `riemannHypothesis_of_kernel_overlap` then applies to the levels from
there on. No derivative of the kernel is used.

Compiled as a module with the folder's `test.sh` (it imports `MollifiedCut` by stem).
-/
import Vendor.Whole.Nov17.MollifiedCut

namespace RH.Connections.NullWindow

open MeasureTheory Set Filter Topology RH.Thesis RH.Thesis.Xi RH.ConnectWeil RH.EFBridge
open scoped ArithmeticFunction Convolution

/-! ### The decay of the kernel -/

/-- The kernel decays at least like `e^{−3|u|}`. -/
theorem xiKernel_abs_le_exp3 :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ u : ℝ, |xiKernel u| ≤ C₀ * Real.exp (-(3 * |u|)) := by
  obtain ⟨C, hC0, hC⟩ := xiKernel_abs_le_dexp
  refine ⟨C, hC0, fun u => (hC u).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0)⟩
  have hv : 0 ≤ |u| := abs_nonneg u
  have hq := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * |u|)
  have hpos : 0 < Real.exp (2 * |u|) := Real.exp_pos _
  have h1 : 3 * Real.exp (2 * |u|) ≤ Real.pi * Real.exp (2 * |u|) :=
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le hpos.le
  have h2 : 0 ≤ 6 * |u| ^ 2 - 3 / 2 * |u| + 3 := by nlinarith [sq_nonneg (|u| - 1 / 8)]
  nlinarith [h1, hq, h2]

theorem integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable fun u : ℝ => Real.exp (-(c * |u|)) := by
  have h0 : IntegrableOn (fun u : ℝ => Real.exp (-(c * |u|))) (Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 hc).congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu' : |u| = u := abs_of_pos hu
    show Real.exp (-c * u) = Real.exp (-(c * |u|))
    rw [hu', neg_mul]
  have h1 : IntegrableOn (fun u : ℝ => Real.exp (-(c * |u|))) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h0
  have h := h1.union h0
  rwa [Iic_union_Ioi, integrableOn_univ] at h

/-- The tail beyond the cut at `X` is at most `C₀ e^{−3X}` everywhere. -/
theorem abs_xiTail_le_exp {C₀ : ℝ} (hC0 : 0 ≤ C₀) (hC : ∀ u, |xiKernel u| ≤ C₀ * Real.exp (-(3 * |u|)))
    {X : ℝ} (hX : 0 ≤ X) (u : ℝ) : |xiTail X u| ≤ C₀ * Real.exp (-(3 * X)) := by
  by_cases hu : |u| ≤ X
  · have h0 : xiTail X u = 0 := sub_xiCut_eq_zero hX hu
    rw [h0, abs_zero]
    positivity
  · have hu' : X < |u| := not_le.mp hu
    calc |xiTail X u| ≤ |xiKernel u| := abs_xiTail_le X u
      _ ≤ C₀ * Real.exp (-(3 * |u|)) := hC u
      _ ≤ C₀ * Real.exp (-(3 * X)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC0

theorem xiTail_integrable (X : ℝ) : Integrable (xiTail X) :=
  Integrable.mono' xiKernel_integrable.norm (xiTail_measurable X).aestronglyMeasurable
    (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact abs_xiTail_le X u)

theorem xiCut_integrable (X : ℝ) : Integrable (xiCut X) :=
  Integrable.mono' xiKernel_integrable.norm (xiCut_measurable X).aestronglyMeasurable
    (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact abs_xiCut_le X u)

/-! ### Normalised bumps as windows -/

/-- A normalised bump centred at 0 is an even window, of level `e^{2 rOut}`. -/
theorem isWindow_normed (φ : ContDiffBump (0 : ℝ)) :
    IsWindow (Real.exp (2 * φ.rOut)) (φ.normed volume) where
  smooth := φ.contDiff_normed
  even := φ.normed_neg
  support := fun w hw => by
    rw [Real.log_exp] at hw
    have hmem : w ∉ Function.support (φ.normed volume) := by
      rw [φ.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
      linarith
    simpa [Function.mem_support] using hmem

theorem mol_integrand_integrable {ρ g : ℝ → ℝ} (hρc : Continuous ρ) {R : ℝ} (hR : ∀ v, |ρ v| ≤ R)
    (hg : Integrable g) (w : ℝ) : Integrable fun v => ρ v * g (w - v) := by
  have hg' : Integrable fun v => g (w - v) := hg.comp_sub_left w
  refine Integrable.mono' (hg'.norm.const_mul R) (hρc.aestronglyMeasurable.mul hg'.aestronglyMeasurable)
    (Eventually.of_forall fun v => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hR v) (norm_nonneg _)

/-- The convolution of a normalised bump of radius at most 1 with the kernel decays like the kernel. -/
theorem abs_mol_normed_le (φ : ContDiffBump (0 : ℝ)) (hφ1 : φ.rOut ≤ 1) {C₀ : ℝ} (hC0 : 0 ≤ C₀)
    (hC : ∀ u, |xiKernel u| ≤ C₀ * Real.exp (-(3 * |u|))) (w : ℝ) :
    |mol (φ.normed volume) xiKernel w| ≤ C₀ * Real.exp 3 * Real.exp (-(3 * |w|)) := by
  rw [mol_apply]
  set K : ℝ := C₀ * Real.exp 3 * Real.exp (-(3 * |w|)) with hK
  have hpt : ∀ v, ‖φ.normed volume v * xiKernel (w - v)‖ ≤ φ.normed volume v * K := by
    intro v
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed v)]
    by_cases hv : φ.normed volume v = 0
    · rw [hv, zero_mul, zero_mul]
    · have hmem : v ∈ Function.support (φ.normed volume) := hv
      rw [φ.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
      have h1 : |w| - 1 ≤ |w - v| := by
        have := abs_sub_abs_le_abs_sub w v
        linarith
      refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed v)
      calc |xiKernel (w - v)| ≤ C₀ * Real.exp (-(3 * |w - v|)) := hC _
        _ ≤ C₀ * (Real.exp 3 * Real.exp (-(3 * |w|))) := by
            refine mul_le_mul_of_nonneg_left ?_ hC0
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith)
        _ = K := by rw [hK]; ring
  have key := norm_integral_le_of_norm_le (f := fun v => φ.normed volume v * xiKernel (w - v))
    (φ.integrable_normed.mul_const K) (Eventually.of_forall hpt)
  rw [integral_mul_const, φ.integral_normed, one_mul] at key
  exact key

/-- `ρ ⋆ Φ − Φ` decays like the kernel, for a normalised bump `ρ` of radius at most 1. -/
theorem abs_mol_sub_le (φ : ContDiffBump (0 : ℝ)) (hφ1 : φ.rOut ≤ 1) {C₀ : ℝ} (hC0 : 0 ≤ C₀)
    (hC : ∀ u, |xiKernel u| ≤ C₀ * Real.exp (-(3 * |u|))) (w : ℝ) :
    |mol (φ.normed volume) xiKernel w - xiKernel w| ≤ (C₀ * Real.exp 3 + C₀) * Real.exp (-(3 * |w|)) := by
  have h1 := abs_mol_normed_le φ hφ1 hC0 hC w
  have h2 := hC w
  have h3 := abs_sub (mol (φ.normed volume) xiKernel w) (xiKernel w)
  have e : (C₀ * Real.exp 3 + C₀) * Real.exp (-(3 * |w|))
      = C₀ * Real.exp 3 * Real.exp (-(3 * |w|)) + C₀ * Real.exp (-(3 * |w|)) := by ring
  rw [e]
  linarith

theorem mol_normed_continuous (φ : ContDiffBump (0 : ℝ)) {g : ℝ → ℝ} (hg : Integrable g) :
    Continuous (mol (φ.normed volume) g) :=
  (mol_contDiff φ.contDiff_normed φ.hasCompactSupport_normed hg.locallyIntegrable).continuous

theorem sq_mol_sub_integrable (φ : ContDiffBump (0 : ℝ)) (hφ1 : φ.rOut ≤ 1) :
    Integrable fun w => (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2 := by
  obtain ⟨C₀, hC0, hC⟩ := xiKernel_abs_le_exp3
  have hcont : Continuous fun w => (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2 :=
    ((mol_normed_continuous φ xiKernel_integrable).sub xiKernel_contDiff.continuous).pow 2
  refine Integrable.mono' ((integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 6)).const_mul
    ((C₀ * Real.exp 3 + C₀) ^ 2)) hcont.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := abs_mol_sub_le φ hφ1 hC0 hC w
  have hB : 0 ≤ (C₀ * Real.exp 3 + C₀) * Real.exp (-(3 * |w|)) := by positivity
  have e : (C₀ * Real.exp 3 + C₀) ^ 2 * Real.exp (-(6 * |w|))
      = ((C₀ * Real.exp 3 + C₀) * Real.exp (-(3 * |w|))) ^ 2 := by
    rw [mul_pow, sq (Real.exp (-(3 * |w|))), ← Real.exp_add]
    congr 2
    ring
  rw [e, ← sq_abs (mol (φ.normed volume) xiKernel w - xiKernel w)]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- **A narrow enough normalised bump moves the kernel as little as wanted in `L²`**:
`∫ (ρ ⋆ Φ − Φ)² ≤ η`. On the route: the mollified cut is close to the straight one. -/
theorem exists_bump_close {η : ℝ} (hη : 0 < η) :
    ∃ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ 1 ∧
      ∫ w, (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2 ≤ η := by
  obtain ⟨C₀, hC0, hC⟩ := xiKernel_abs_le_exp3
  let φ : ℕ → ContDiffBump (0 : ℝ) := fun n =>
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
      apply one_div_lt_one_div_of_lt (by positivity)
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  have hφ1 : ∀ n, (φ n).rOut ≤ 1 := fun n => by
    show 1 / ((n : ℝ) + 1) ≤ 1
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hφ0 : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : ∀ w, Tendsto (fun n => (mol ((φ n).normed volume) xiKernel w - xiKernel w) ^ 2) atTop
      (𝓝 0) := by
    intro w
    have h := ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure ℝ)) hφ0
      xiKernel_contDiff.continuous w
    have h' : Tendsto (fun n => mol ((φ n).normed volume) xiKernel w) atTop (𝓝 (xiKernel w)) := by
      refine h.congr fun n => ?_
      rw [mol_apply, MeasureTheory.convolution_def]
      simp [ContinuousLinearMap.lsmul_apply]
    have h2 := (h'.sub_const (xiKernel w)).pow 2
    simpa using h2
  have hT : Tendsto (fun n => ∫ w, (mol ((φ n).normed volume) xiKernel w - xiKernel w) ^ 2) atTop
      (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun w => (C₀ * Real.exp 3 + C₀) ^ 2 * Real.exp (-(6 * |w|))) (fun n => ?_)
      ((integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 6)).const_mul _)
      (fun n => Eventually.of_forall fun w => ?_) (Eventually.of_forall hlim)
    · exact (((mol_normed_continuous (φ n) xiKernel_integrable).sub
        xiKernel_contDiff.continuous).pow 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := abs_mol_sub_le (φ n) (hφ1 n) hC0 hC w
      have e : (C₀ * Real.exp 3 + C₀) ^ 2 * Real.exp (-(6 * |w|))
          = ((C₀ * Real.exp 3 + C₀) * Real.exp (-(3 * |w|))) ^ 2 := by
        rw [mul_pow, sq (Real.exp (-(3 * |w|))), ← Real.exp_add]
        congr 2
        ring
      rw [e, ← sq_abs (mol ((φ n).normed volume) xiKernel w - xiKernel w)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [integral_zero] at hT
  obtain ⟨n, hn⟩ := (hT.eventually (Iic_mem_nhds hη)).exists
  exact ⟨φ n, hφ1 n, hn⟩

/-! ### The two overlaps -/

/-- **The overlap with the mollified cut is close to the overlap with the straight cut.** For a unit `L²` function
`θ` vanishing outside `[−a, a]`, a normalised bump `ρ` of radius at most 1 bounded by `R` with
`∫ (ρ ⋆ Φ − Φ)² ≤ η²`, and cuts at `X ≥ 0` and `X'`:
`|∫ θ (ρ ⋆ Φ_X') − ∫ θ Φ_X| ≤ η + (a + ½)(R ∫|Φ − Φ_X'| + C₀ e^{−3X})`. -/
theorem abs_overlap_sub_le (φ : ContDiffBump (0 : ℝ)) (hφ1 : φ.rOut ≤ 1) {R : ℝ}
    (hR : ∀ v, |φ.normed volume v| ≤ R) {η : ℝ} (hη : 0 < η)
    (hclose : ∫ w, (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2 ≤ η ^ 2)
    {C₀ : ℝ} (hC0 : 0 ≤ C₀) (hC : ∀ u, |xiKernel u| ≤ C₀ * Real.exp (-(3 * |u|)))
    {a : ℝ} (ha : 0 ≤ a) {θ : ℝ → ℝ} (hL : MemLp θ 2 volume) (hsupp : ∀ w, a < |w| → θ w = 0)
    (hunit : ∫ w, θ w ^ 2 = 1) {X : ℝ} (hX : 0 ≤ X) (X' : ℝ) :
    |(∫ w, θ w * mol (φ.normed volume) (xiCut X') w) - ∫ w, θ w * xiCut X w|
      ≤ η + (a + 1 / 2) * (R * (∫ u, |xiTail X' u|) + C₀ * Real.exp (-(3 * X))) := by
  have hρc : Continuous (φ.normed volume) := φ.continuous_normed
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have hθ : Integrable θ := integrable_of_memLp_support hL hsupp
  have hN := integral_abs_le_of_unit ha hL hsupp hunit
  have hsq : Integrable fun w => θ w ^ 2 := hL.integrable_sq
  have hGsq := sq_mol_sub_integrable φ hφ1
  have hτ0 : 0 ≤ ∫ u, |xiTail X' u| := integral_nonneg fun u => abs_nonneg _
  -- the difference of the two windows, pointwise
  have hsplit : ∀ w, mol (φ.normed volume) (xiCut X') w - xiCut X w
      = -mol (φ.normed volume) (xiTail X') w + (mol (φ.normed volume) xiKernel w - xiKernel w)
        + xiTail X w := by
    intro w
    have e : mol (φ.normed volume) xiKernel w - mol (φ.normed volume) (xiCut X') w
        = mol (φ.normed volume) (xiTail X') w := by
      rw [mol_apply, mol_apply, mol_apply,
        ← integral_sub (mol_integrand_integrable hρc hR xiKernel_integrable w)
          (mol_integrand_integrable hρc hR (xiCut_integrable X') w)]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      show φ.normed volume v * xiKernel (w - v) - φ.normed volume v * xiCut X' (w - v)
        = φ.normed volume v * xiTail X' (w - v)
      unfold xiTail
      ring
    have e2 : xiTail X w = xiKernel w - xiCut X w := rfl
    rw [e2, ← e]
    ring
  -- integrability of the two products
  have hbd : ∀ {g : ℝ → ℝ}, AEStronglyMeasurable g volume → ∀ B : ℝ, (∀ w, |g w| ≤ B) →
      Integrable fun w => θ w * g w := by
    intro g hg B hB
    refine Integrable.mono' (hθ.norm.const_mul B) (hθ.aestronglyMeasurable.mul hg)
      (Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB w) (abs_nonneg _)
  have hI1 : Integrable fun w => θ w * mol (φ.normed volume) (xiCut X') w :=
    hbd (mol_normed_continuous φ (xiCut_integrable X')).aestronglyMeasurable _
      (abs_mol_le hR (xiCut_integrable X'))
  have hI2 : Integrable fun w => θ w * xiCut X w :=
    hbd (xiCut_measurable X).aestronglyMeasurable C₀ (fun w =>
      (abs_xiCut_le X w).trans ((hC w).trans
        (mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.mpr (by
          have := abs_nonneg w
          linarith)))))
  rw [← integral_sub hI1 hI2]
  -- the bound
  set c : ℝ := R * (∫ u, |xiTail X' u|) + C₀ * Real.exp (-(3 * X)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hBdI : Integrable fun w => c * |θ w|
      + (η * θ w ^ 2 + (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2 / η) / 2 :=
    (hθ.abs.const_mul c).add (((hsq.const_mul η).add (hGsq.div_const η)).div_const 2)
  have hpt : ∀ w, ‖θ w * mol (φ.normed volume) (xiCut X') w - θ w * xiCut X w‖
      ≤ c * |θ w| + (η * θ w ^ 2 + (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2 / η) / 2 := by
    intro w
    have e : θ w * mol (φ.normed volume) (xiCut X') w - θ w * xiCut X w
        = θ w * (mol (φ.normed volume) (xiCut X') w - xiCut X w) := by ring
    rw [e, hsplit w, Real.norm_eq_abs, abs_mul]
    set G : ℝ := mol (φ.normed volume) xiKernel w - xiKernel w with hG
    have b1 : |mol (φ.normed volume) (xiTail X') w| ≤ R * ∫ u, |xiTail X' u| :=
      abs_mol_le hR (xiTail_integrable X') w
    have b3 : |xiTail X w| ≤ C₀ * Real.exp (-(3 * X)) := abs_xiTail_le_exp hC0 hC hX w
    have habs : |(-mol (φ.normed volume) (xiTail X') w + G + xiTail X w)|
        ≤ c + |G| := by
      have t1 := abs_add_le (-mol (φ.normed volume) (xiTail X') w + G) (xiTail X w)
      have t2 := abs_add_le (-mol (φ.normed volume) (xiTail X') w) G
      rw [abs_neg] at t2
      rw [hc]
      linarith
    have hθ0 : 0 ≤ |θ w| := abs_nonneg _
    have key : 2 * η * (|θ w| * |G|) ≤ η ^ 2 * θ w ^ 2 + G ^ 2 := by
      nlinarith [sq_nonneg (η * |θ w| - |G|), sq_abs (θ w), sq_abs G]
    have hamgm : |θ w| * |G| ≤ (η * θ w ^ 2 + G ^ 2 / η) / 2 := by
      have e3 : (η * θ w ^ 2 + G ^ 2 / η) / 2 = (η ^ 2 * θ w ^ 2 + G ^ 2) / (2 * η) := by
        field_simp
      rw [e3, le_div_iff₀ (by positivity)]
      linarith
    calc |θ w| * |(-mol (φ.normed volume) (xiTail X') w + G + xiTail X w)|
        ≤ |θ w| * (c + |G|) := mul_le_mul_of_nonneg_left habs hθ0
      _ = c * |θ w| + |θ w| * |G| := by ring
      _ ≤ c * |θ w| + (η * θ w ^ 2 + G ^ 2 / η) / 2 := by linarith
  have main := norm_integral_le_of_norm_le
    (f := fun w => θ w * mol (φ.normed volume) (xiCut X') w - θ w * xiCut X w) hBdI
    (Eventually.of_forall hpt)
  have hval : (∫ w, (c * |θ w|
      + (η * θ w ^ 2 + (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2 / η) / 2))
      = c * (∫ w, |θ w|) + (η * 1
        + (∫ w, (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2) / η) / 2 := by
    have i1 : Integrable fun w => c * |θ w| := hθ.abs.const_mul c
    have i2 : Integrable fun w => η * θ w ^ 2 := hsq.const_mul η
    have i3 : Integrable fun w => (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2 / η :=
      hGsq.div_const η
    have i4 : Integrable fun w =>
        (η * θ w ^ 2 + (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2 / η) / 2 :=
      (i2.add i3).div_const 2
    have s1 : (∫ w, (c * |θ w|
        + (η * θ w ^ 2 + (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2 / η) / 2))
        = (∫ w, c * |θ w|)
          + ∫ w, (η * θ w ^ 2 + (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2 / η) / 2 :=
      integral_add i1 i4
    have s2 : (∫ w, (η * θ w ^ 2 + (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2 / η) / 2)
        = (∫ w, (η * θ w ^ 2 + (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2 / η)) / 2 :=
      integral_div 2 _
    have s3 : (∫ w, (η * θ w ^ 2 + (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2 / η))
        = (∫ w, η * θ w ^ 2) + ∫ w, (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2 / η :=
      integral_add i2 i3
    have s4 : (∫ w, η * θ w ^ 2) = η * ∫ w, θ w ^ 2 := integral_const_mul η _
    have s5 : (∫ w, (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2 / η)
        = (∫ w, (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2) / η := integral_div η _
    have s6 : (∫ w, c * |θ w|) = c * ∫ w, |θ w| := integral_const_mul c _
    rw [s1, s2, s3, s4, s5, s6, hunit]
  rw [hval] at main
  have hfrac : (∫ w, (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2) / η ≤ η := by
    rw [div_le_iff₀ hη]
    calc (∫ w, (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2) ≤ η ^ 2 := hclose
      _ = η * η := sq η
  have hNc : c * (∫ w, |θ w|) ≤ (a + 1 / 2) * c := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hN hc0
  calc |∫ w, (θ w * mol (φ.normed volume) (xiCut X') w - θ w * xiCut X w)|
      ≤ c * (∫ w, |θ w|) + (η * 1
        + (∫ w, (mol (φ.normed volume) xiKernel w - xiKernel w) ^ 2) / η) / 2 := main
    _ ≤ (a + 1 / 2) * c + (η * 1 + η) / 2 := by linarith
    _ = η + (a + 1 / 2) * c := by ring

/-! ### The door for the straight cuts -/

/-- **Door.** Ground states `θ k` at levels `x k → ∞` whose overlap with the kernel of `ξ` cut to the level's
window, `Φ_X` with `X = (log x k)/2 − 1`, stays above one `δ > 0`, give Mathlib's `RiemannHypothesis`. On the
route: the door `riemannHypothesis_of_kernel_overlap` with the cut kernel itself in place of its mollification. -/
theorem riemannHypothesis_of_cut_overlap (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (m : ℕ → ℝ)
    (θ : ℕ → ℝ → ℝ) (hgs : ∀ k, IsGroundState (x k) (m k) (θ k)) (δ : ℝ) (hδ : 0 < δ)
    (hov : ∀ k, δ ≤ |∫ w, θ k w * xiCut (Real.log (x k) / 2 - 1) w|) :
    _root_.RiemannHypothesis := by
  obtain ⟨C₀, hC0, hC⟩ := xiKernel_abs_le_exp3
  obtain ⟨φ, hφ1, hclose⟩ := exists_bump_close (η := (δ / 4) ^ 2) (by positivity)
  have hρ : IsWindow (Real.exp (2 * φ.rOut)) (φ.normed volume) := isWindow_normed φ
  obtain ⟨R, hR⟩ := window_bounded hρ
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have hyρ : (1 : ℝ) ≤ Real.exp (2 * φ.rOut) := Real.one_le_exp (by linarith [φ.rOut_pos])
  have hlogy : Real.log (Real.exp (2 * φ.rOut)) / 2 = φ.rOut := by rw [Real.log_exp]; ring
  -- the levels, as half-logarithms
  have ha : Tendsto (fun k => Real.log (x k) / 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp hx).atTop_div_const (by norm_num)
  set M1 : ℝ := ∫ u, |xiKernel u| * Real.exp ((0 + 1) * |u|) with hM1
  have hM10 : 0 ≤ M1 := integral_nonneg fun u => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  set K : ℝ := R * (Real.exp (1 + φ.rOut) * M1) + C₀ * Real.exp 3 with hK
  have hK0 : 0 ≤ K := by positivity
  -- (a + ½) K e^{−a} → 0
  have hF : Tendsto (fun a : ℝ => (a + 1 / 2) * (K * Real.exp (-a))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero
    have h3 := ((h1.add (h2.const_mul (1 / 2))).const_mul K)
    rw [mul_zero, add_zero, mul_zero] at h3
    refine h3.congr fun a => ?_
    ring
  have hsmall : ∀ᶠ k in atTop, (Real.log (x k) / 2 + 1 / 2) * (K * Real.exp (-(Real.log (x k) / 2))) ≤ δ / 4 :=
    (hF.comp ha).eventually (Iic_mem_nhds (by positivity))
  have hbig : ∀ᶠ k in atTop, Real.exp (2 * φ.rOut) * Real.exp 2 ≤ x k :=
    hx.eventually_ge_atTop _
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hsmall.and hbig)
  -- the mollified overlap from k₀ on
  have hov' : ∀ k, δ / 2 ≤ |∫ w, θ (k + k₀) w * mol (φ.normed volume)
      (xiCut (Real.log (x (k + k₀)) / 2 - 1 - Real.log (Real.exp (2 * φ.rOut)) / 2)) w| := by
    intro k
    obtain ⟨hs, hb⟩ := hk₀ (k + k₀) (Nat.le_add_left k₀ k)
    obtain ⟨_, hL, hev, hsupp, hunit, _⟩ := hgs (k + k₀)
    set a : ℝ := Real.log (x (k + k₀)) / 2 with hadef
    have hxpos : 0 < x (k + k₀) := lt_of_lt_of_le (by positivity) hb
    have ha2 : 1 + φ.rOut ≤ a := by
      have h1 : Real.log (Real.exp (2 * φ.rOut) * Real.exp 2) ≤ Real.log (x (k + k₀)) :=
        Real.log_le_log (by positivity) hb
      rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h1
      rw [hadef]
      linarith
    have hr0 : 0 < φ.rOut := φ.rOut_pos
    have ha0 : 0 ≤ a := by linarith
    have hX : 0 ≤ a - 1 := by linarith
    have hX' : 0 ≤ a - 1 - φ.rOut := by linarith
    rw [hlogy]
    have hcmp := abs_overlap_sub_le φ hφ1 hR (η := δ / 4) (by positivity)
      (by rw [show (δ / 4) ^ 2 = (δ / 4) ^ 2 from rfl]; exact hclose) hC0 hC ha0 hL hsupp hunit hX
      (a - 1 - φ.rOut)
    -- the tails
    have t1 : (∫ u, |xiTail (a - 1 - φ.rOut) u|) ≤ Real.exp (-(1 * (a - 1 - φ.rOut))) * M1 := by
      have h := xiKernel_tail_le 0 (b := 1) (by norm_num) hX'
      have e : (∫ u, |xiKernel u - xiCut (a - 1 - φ.rOut) u| * Real.exp (0 * |u|))
          = ∫ u, |xiTail (a - 1 - φ.rOut) u| := by
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        show |xiKernel u - xiCut (a - 1 - φ.rOut) u| * Real.exp (0 * |u|) = |xiTail (a - 1 - φ.rOut) u|
        rw [zero_mul, Real.exp_zero, mul_one]
        rfl
      rw [e] at h
      exact h
    have e1 : Real.exp (-(1 * (a - 1 - φ.rOut))) = Real.exp (1 + φ.rOut) * Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (-(3 * (a - 1))) ≤ Real.exp 3 * Real.exp (-a) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hcK : R * (∫ u, |xiTail (a - 1 - φ.rOut) u|) + C₀ * Real.exp (-(3 * (a - 1)))
        ≤ K * Real.exp (-a) := by
      have s1 : R * (∫ u, |xiTail (a - 1 - φ.rOut) u|)
          ≤ R * (Real.exp (1 + φ.rOut) * Real.exp (-a) * M1) := by
        rw [← e1]; exact mul_le_mul_of_nonneg_left t1 hR0
      have s2 : C₀ * Real.exp (-(3 * (a - 1))) ≤ C₀ * (Real.exp 3 * Real.exp (-a)) :=
        mul_le_mul_of_nonneg_left e3 hC0
      rw [hK]
      have e4 : (R * (Real.exp (1 + φ.rOut) * M1) + C₀ * Real.exp 3) * Real.exp (-a)
          = R * (Real.exp (1 + φ.rOut) * Real.exp (-a) * M1) + C₀ * (Real.exp 3 * Real.exp (-a)) := by
        ring
      rw [e4]
      linarith
    have hdiff : |(∫ w, θ (k + k₀) w * mol (φ.normed volume) (xiCut (a - 1 - φ.rOut)) w)
        - ∫ w, θ (k + k₀) w * xiCut (a - 1) w| ≤ δ / 4 + δ / 4 := by
      refine hcmp.trans (add_le_add le_rfl ?_)
      calc (a + 1 / 2) * (R * (∫ u, |xiTail (a - 1 - φ.rOut) u|) + C₀ * Real.exp (-(3 * (a - 1))))
          ≤ (a + 1 / 2) * (K * Real.exp (-a)) := mul_le_mul_of_nonneg_left hcK (by linarith)
        _ ≤ δ / 4 := hs
    have hplain := hov (k + k₀)
    have habs := abs_sub_abs_le_abs_sub (∫ w, θ (k + k₀) w * xiCut (a - 1) w)
      (∫ w, θ (k + k₀) w * mol (φ.normed volume) (xiCut (a - 1 - φ.rOut)) w)
    rw [abs_sub_comm] at habs
    linarith
  exact riemannHypothesis_of_kernel_overlap hyρ hρ (fun k => x (k + k₀))
    (hx.comp (tendsto_add_atTop_nat k₀)) (fun k => (hk₀ (k + k₀) (Nat.le_add_left k₀ k)).2)
    (fun k => m (k + k₀)) (fun k => θ (k + k₀)) (fun k => hgs (k + k₀)) (δ / 2) (by positivity) hov'

end RH.Connections.NullWindow

#print axioms RH.Connections.NullWindow.xiKernel_abs_le_exp3
#print axioms RH.Connections.NullWindow.integrable_exp_neg_mul_abs
#print axioms RH.Connections.NullWindow.abs_xiTail_le_exp
#print axioms RH.Connections.NullWindow.xiTail_integrable
#print axioms RH.Connections.NullWindow.xiCut_integrable
#print axioms RH.Connections.NullWindow.isWindow_normed
#print axioms RH.Connections.NullWindow.mol_integrand_integrable
#print axioms RH.Connections.NullWindow.abs_mol_normed_le
#print axioms RH.Connections.NullWindow.abs_mol_sub_le
#print axioms RH.Connections.NullWindow.mol_normed_continuous
#print axioms RH.Connections.NullWindow.sq_mol_sub_integrable
#print axioms RH.Connections.NullWindow.exists_bump_close
#print axioms RH.Connections.NullWindow.abs_overlap_sub_le
#print axioms RH.Connections.NullWindow.riemannHypothesis_of_cut_overlap
