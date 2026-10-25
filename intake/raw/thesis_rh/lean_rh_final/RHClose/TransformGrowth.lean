import RHClose.HadamardStripGeneral
import RHClose.DeBruijnStrip
import RHClose.DeBruijnGeneral
import RiemannHypothesis.PolyaKernelSchwartz

/-!
# RHClose.TransformGrowth — the heat-flowed Pólya transform is of order one; Laguerre–Pólya for `H t`

A cosine transform on the half-line of a kernel bounded by `C·exp(c u − a e^{2u})` grows at most like
`exp(C' |s| log |s|)` (`growth_of_doubleExp`, from the Fenchel inequality `L u − a e^{2u} ≤ (L/2)(log(L/2a) − 1)`).
The heat-flowed Pólya kernel `e^{t u²} Φ(u)` is such a kernel for every real `t`
(`PolyaKernelSchwartz.polya_decay_two_sided` plus `|t|u² ≤ (π/2)e^{2u} + 2t²/π`). So `H t` is a `GrowthEntire` function,
real on the real axis, and the Laguerre–Pólya bridge `HadamardStripGeneral.realRootedApprox_of_real_zeros` gives

* `realRootedApprox_of_mem_realRootedTimes` — every real-rooted time is in the approximation class;
* `newmanMonotone_holds` — `DeBruijnNewman.NewmanMonotone`, the classical monotonicity, with no hypothesis;
* `rh_of_Lambda_nonpos` — `Λ ≤ 0 → RH` for the classical de Bruijn–Newman constant, with no hypothesis.

Stands on `RHClose.HadamardStripGeneral`, `RHClose.HadamardGeneral`, `RiemannHypothesis/PolyaKernelSchwartz.lean`
(`polya_decay_two_sided`), `RHClose/DeBruijnGeneral.lean` (`transform`, `heat`, `phi_superGaussian`,
`transform_heat_differentiable`, `H_eq_transform_heat_Phi`), `RHClose/RealRootedClosed.lean` (`H_apply_zero_pos`),
`RHClose/NewmanMonotone.lean` (`newmanMonotone_of_approx_of_realRooted`), `RHClose/DeBruijnStrip.lean` (`rh_of_lambda_nonpos''`).
-/

namespace RHClose.TransformGrowth

open Complex MeasureTheory Set Filter
open RHClose.HadamardGeneral RHClose.HadamardStripGeneral RHClose.DeBruijnGeneral
open RHClose.DeBruijnNewman

noncomputable section

/-- **Fenchel's inequality for `a e^{2u}`.** -/
theorem fenchel_exp {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (u : ℝ) :
    L * u - a * Real.exp (2 * u) ≤ L / 2 * (Real.log (L / (2 * a)) - 1) := by
  have hx : 0 < 2 * a * Real.exp (2 * u) / L := by positivity
  have hlog := Real.log_le_sub_one_of_pos hx
  rw [Real.log_div (by positivity) hL.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp] at hlog
  rw [Real.log_div hL.ne' (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ L / 2)
  have hsimp : L / 2 * (2 * a * Real.exp (2 * u) / L - 1) = a * Real.exp (2 * u) - L / 2 := by
    field_simp
  rw [hsimp] at hmul
  nlinarith [hmul]

theorem norm_cos_le_exp (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp ‖w‖ := by
  have hc : Complex.cos w = (Complex.exp (w * I) + Complex.exp (-w * I)) / 2 := by
    rw [Complex.cos]
  rw [hc, norm_div, Complex.norm_two]
  have h1 : ‖Complex.exp (w * I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have : (w * I).re = -w.im := by simp
    rw [this]
    exact (neg_le_abs _).trans (Complex.abs_im_le_norm w)
  have h2 : ‖Complex.exp (-w * I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have : (-w * I).re = w.im := by simp
    rw [this]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm w)
  calc ‖Complex.exp (w * I) + Complex.exp (-w * I)‖ / 2
      ≤ (‖Complex.exp (w * I)‖ + ‖Complex.exp (-w * I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 := by gcongr
    _ = Real.exp ‖w‖ := by ring

/-- **Order-one growth of a half-line cosine transform with a double-exponential kernel.** -/
theorem growth_of_doubleExp {K : ℝ → ℝ} (hKc : Continuous K) {C a c : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hc : 0 ≤ c) (hb : ∀ u, 0 < u → |K u| ≤ C * Real.exp (c * u - a * Real.exp (2 * u))) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ s : ℂ, 2 ≤ ‖s‖ → ‖transform K s‖ ≤ Real.exp (C' * ‖s‖ * Real.log ‖s‖) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set K₁ : ℝ := Real.log (c + 2) + |Real.log (2 * a)| with hK₁
  have hK₁nn : 0 ≤ K₁ := add_nonneg (Real.log_nonneg (by linarith)) (abs_nonneg _)
  refine ⟨C / (2 * Real.log 2) + (c + 2) / 2 * (K₁ / Real.log 2 + 1) + 1, by positivity, fun s hs => ?_⟩
  set R : ℝ := ‖s‖ with hRdef
  set L : ℝ := c + R + 1 with hLdef
  have hL : 0 < L := by linarith
  set M : ℝ := L / 2 * (Real.log (L / (2 * a)) - 1) with hMdef
  -- pointwise domination on `Ioi 0`
  have hpt : ∀ u ∈ Ioi (0 : ℝ), ‖(K u : ℂ) * Complex.cos (s * u)‖ ≤ C * Real.exp M * Real.exp (-u) := by
    intro u hu
    have hu' : 0 < u := hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcos : ‖Complex.cos (s * u)‖ ≤ Real.exp (R * u) := by
      have := norm_cos_le_exp (s * u)
      rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu'] at this
    have hF := fenchel_exp ha hL u
    calc |K u| * ‖Complex.cos (s * u)‖
        ≤ C * Real.exp (c * u - a * Real.exp (2 * u)) * Real.exp (R * u) :=
          mul_le_mul (hb u hu') hcos (norm_nonneg _) (by positivity)
      _ = C * Real.exp (L * u - a * Real.exp (2 * u)) * Real.exp (-u) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2
          rw [hLdef]; ring
      _ ≤ C * Real.exp M * Real.exp (-u) := by gcongr
  have hint : IntegrableOn (fun u : ℝ => C * Real.exp M * Real.exp (-u)) (Ioi 0) :=
    Integrable.const_mul (integrableOn_exp_neg_Ioi 0) (C * Real.exp M)
  have hbound : ‖transform K s‖ ≤ C * Real.exp M := by
    unfold transform
    calc ‖∫ u in Ioi (0 : ℝ), ((K u : ℝ) : ℂ) * Complex.cos (s * u)‖
        ≤ ∫ u in Ioi (0 : ℝ), C * Real.exp M * Real.exp (-u) :=
          norm_integral_le_of_norm_le hint
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt))
      _ = C * Real.exp M := by
          rw [integral_const_mul]
          have : ∫ u in Ioi (0 : ℝ), Real.exp (-u) = 1 := by
            simpa using integral_exp_neg_Ioi_zero
          rw [this, mul_one]
  -- the arithmetic `C + M ≤ C' R log R`
  have hR2 : 2 ≤ R := hs
  have hlogR : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR2
  have hRlogR : 2 * Real.log 2 ≤ R * Real.log R := mul_le_mul hR2 hlogR hlog2.le (by linarith)
  have hLle : L ≤ (c + 2) * R := by rw [hLdef]; nlinarith
  have hLge : 1 ≤ L := by linarith
  have hlogL : Real.log L ≤ Real.log (c + 2) + Real.log R := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) hLle
  have hM : M ≤ (c + 2) / 2 * (R * K₁ + R * Real.log R) := by
    rw [hMdef, Real.log_div hL.ne' (by positivity)]
    have h1 : Real.log L - Real.log (2 * a) - 1 ≤ K₁ + Real.log R := by
      rw [hK₁]; linarith [neg_le_abs (Real.log (2 * a))]
    have h2 : 0 ≤ K₁ + Real.log R := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ R)]
    calc L / 2 * (Real.log L - Real.log (2 * a) - 1) ≤ L / 2 * (K₁ + Real.log R) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (c + 2) * R / 2 * (K₁ + Real.log R) := by gcongr
      _ = (c + 2) / 2 * (R * K₁ + R * Real.log R) := by ring
  have hRK : R * K₁ ≤ K₁ / Real.log 2 * (R * Real.log R) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    nlinarith [mul_le_mul_of_nonneg_left hlogR (by positivity : (0 : ℝ) ≤ R * K₁)]
  have hCle : C ≤ C / (2 * Real.log 2) * (R * Real.log R) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hRlogR hC]
  have hCexp : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  calc ‖transform K s‖ ≤ C * Real.exp M := hbound
    _ ≤ Real.exp C * Real.exp M := by gcongr
    _ = Real.exp (C + M) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((C / (2 * Real.log 2) + (c + 2) / 2 * (K₁ / Real.log 2 + 1) + 1) * R *
          Real.log R) := by
        apply Real.exp_le_exp.mpr
        have hRlogR0 : 0 ≤ R * Real.log R := by linarith
        nlinarith [hM, hRK, hCle, hRlogR0]

/-! ## `H t` as an order-one entire function -/

theorem heat_phi_bound (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, 0 < u →
      |heat t RiemannHypothesis.PolyaKernel.Phi u| ≤
        C * Real.exp (9 / 2 * u - Real.pi / 2 * Real.exp (2 * u)) := by
  obtain ⟨C₀, hC₀⟩ := RiemannHypothesis.PolyaKernel.polya_decay_two_sided
  have hC₀nn : 0 ≤ C₀ := by
    have h0 := hC₀ 0
    have hpos : (0 : ℝ) < Real.exp (9 * |(0 : ℝ)| / 2) * Real.exp (-Real.pi * Real.exp (2 * |(0 : ℝ)|)) := by
      positivity
    by_contra hneg
    push_neg at hneg
    nlinarith [abs_nonneg (RiemannHypothesis.PolyaKernel.Phi 0), mul_neg_of_neg_of_pos hneg hpos]
  refine ⟨C₀ * Real.exp (2 * t ^ 2 / Real.pi), by positivity, fun u hu => ?_⟩
  have hu0 : 0 ≤ u := hu.le
  unfold heat
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hΦ := hC₀ u
  rw [abs_of_nonneg hu0] at hΦ
  have hsq : u ^ 2 ≤ 2 * Real.exp u := by
    have h := Real.quadratic_le_exp_of_nonneg hu0
    nlinarith [h]
  have hamgm : 2 * |t| * Real.exp u ≤ Real.pi / 2 * Real.exp (2 * u) + 2 * t ^ 2 / Real.pi := by
    have hpi := Real.pi_pos
    have hexp2 : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    rw [hexp2]
    have key : 0 ≤ Real.pi / 2 * (Real.exp u - 2 * |t| / Real.pi) ^ 2 := by positivity
    have ht2 : |t| ^ 2 = t ^ 2 := sq_abs t
    field_simp
    nlinarith [sq_nonneg (Real.pi * Real.exp u - 2 * |t|), ht2]
  have htu : t * u ^ 2 ≤ Real.pi / 2 * Real.exp (2 * u) + 2 * t ^ 2 / Real.pi := by
    calc t * u ^ 2 ≤ |t| * u ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self t) (sq_nonneg u)
      _ ≤ |t| * (2 * Real.exp u) := mul_le_mul_of_nonneg_left hsq (abs_nonneg t)
      _ = 2 * |t| * Real.exp u := by ring
      _ ≤ _ := hamgm
  calc Real.exp (t * u ^ 2) * |RiemannHypothesis.PolyaKernel.Phi u|
      ≤ Real.exp (t * u ^ 2) * (C₀ * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u)))) :=
        mul_le_mul_of_nonneg_left hΦ (Real.exp_pos _).le
    _ = C₀ * Real.exp (t * u ^ 2 + 9 * u / 2 - Real.pi * Real.exp (2 * u)) := by
        rw [show t * u ^ 2 + 9 * u / 2 - Real.pi * Real.exp (2 * u) =
          t * u ^ 2 + (9 * u / 2 + -Real.pi * Real.exp (2 * u)) by ring, Real.exp_add, Real.exp_add]
        ring
    _ ≤ C₀ * Real.exp (2 * t ^ 2 / Real.pi + (9 / 2 * u - Real.pi / 2 * Real.exp (2 * u))) := by
        gcongr
        linarith [htu]
    _ = C₀ * Real.exp (2 * t ^ 2 / Real.pi) * Real.exp (9 / 2 * u - Real.pi / 2 * Real.exp (2 * u)) := by
        rw [Real.exp_add]; ring

theorem H_growth (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ → ‖H t s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖) := by
  obtain ⟨C, hC, hb⟩ := heat_phi_bound t
  have hKc : Continuous (heat t RiemannHypothesis.PolyaKernel.Phi) := by
    unfold heat
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
      phi_superGaussian.cont
  obtain ⟨C', hC', hg⟩ := growth_of_doubleExp hKc hC (by positivity : (0 : ℝ) < Real.pi / 2)
    (by norm_num : (0 : ℝ) ≤ 9 / 2) hb
  refine ⟨C', hC', fun s hs => ?_⟩
  rw [H_eq_transform_heat_Phi]
  exact hg s hs

/-- `H t` as a `GrowthEntire` function. -/
def growthH (t : ℝ) : GrowthEntire where
  F := H t
  differentiable := by
    rw [H_eq_transform_heat_Phi]
    exact transform_heat_differentiable phi_superGaussian t
  ne_zero := by
    intro h
    have := RHClose.RealRootedClosed.H_apply_zero_pos t
    rw [h] at this
    simp at this
  growth := H_growth t

theorem H_conj (t : ℝ) (s : ℂ) : H t ((starRingEnd ℂ) s) = (starRingEnd ℂ) (H t s) := by
  unfold H
  rw [← integral_conj]
  congr 1
  funext u
  rw [map_mul, Complex.conj_ofReal, ← Complex.cos_conj, map_mul, Complex.conj_ofReal]

/-- **Laguerre–Pólya for `H t`.** A real-rooted time is in the approximation class. -/
theorem realRootedApprox_of_mem_realRootedTimes {t : ℝ} (ht : t ∈ RealRootedTimes) :
    RHClose.LaguerrePolya.RealRootedApprox (H t) :=
  realRootedApprox_of_real_zeros (E := growthH t) (fun s => H_conj t s) (fun u hu => ht u hu)

/-- **Newman's monotonicity, classical form, proved.** -/
theorem newmanMonotone_holds : NewmanMonotone :=
  RHClose.NewmanMonotone.newmanMonotone_of_approx_of_realRooted
    (fun _ ht => realRootedApprox_of_mem_realRootedTimes ht)

/-- **The de Bruijn–Newman door with no hypothesis:** `Λ ≤ 0 → RH`. -/
theorem rh_of_Lambda_nonpos (h : Lambda ≤ 0) : RiemannHypothesis.RiemannHypothesis :=
  RHClose.DeBruijnStrip.rh_of_lambda_nonpos'' newmanMonotone_holds h

end

end RHClose.TransformGrowth

#print axioms RHClose.TransformGrowth.fenchel_exp
#print axioms RHClose.TransformGrowth.growth_of_doubleExp
#print axioms RHClose.TransformGrowth.heat_phi_bound
#print axioms RHClose.TransformGrowth.H_growth
#print axioms RHClose.TransformGrowth.H_conj
#print axioms RHClose.TransformGrowth.realRootedApprox_of_mem_realRootedTimes
#print axioms RHClose.TransformGrowth.newmanMonotone_holds
#print axioms RHClose.TransformGrowth.rh_of_Lambda_nonpos
