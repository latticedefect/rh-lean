import RHClose.PolyaPeterssonEdge
import RiemannHypothesis.PolyaKernelSchwartz

/-!
# PolyaWeightedJumpRapidTail — reuse Pólya's proved super-exponential decay

The weighted Brandt/Petersson error now reduces to a polynomially weighted
`L¹` tail of explicit Pólya edge vectors. The source decay theorem is
`PolyaKernelSchwartz.polya_decay_two_sided`; this file exposes the weaker
arbitrary-exponential envelope needed for translated compact windows. The
elementary `exp` comparison is adapted from the private `exp_dominates` proof
in that same source file. This file does not yet prove the full weighted
edge-vector series.
-/

namespace RHClose.PolyaWeightedJumpRapidTail

open MeasureTheory
open Filter
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.WeightedJumpIdentity
open scoped ArithmeticFunction
open scoped Topology

noncomputable section

private theorem exp_dominates (b w0 : ℝ)
    (hw0 : w0 = max 0 ((b + 1) / Real.pi + 1)) :
    ∀ w : ℝ, w0 ≤ w →
      Real.exp (b * w) * Real.exp (-Real.pi * Real.exp (2 * w)) ≤
        Real.exp (-w) := by
  intro w hw
  have hw0nn : (0 : ℝ) ≤ w0 := hw0 ▸ le_max_left _ _
  have hw0thresh : (b + 1) / Real.pi + 1 ≤ w0 := hw0 ▸ le_max_right _ _
  have hwnn : (0 : ℝ) ≤ w := le_trans hw0nn hw
  have hwthresh : (b + 1) / Real.pi ≤ w := by linarith [hw0thresh, hw]
  have h1 : w + 1 ≤ Real.exp w := Real.add_one_le_exp w
  have hsq : (w + 1) ^ 2 ≤ Real.exp (2 * w) := by
    have h2 : (0 : ℝ) ≤ w + 1 := by linarith
    have h3 : (w + 1) ^ 2 ≤ (Real.exp w) ^ 2 := by nlinarith [h1, h2]
    have h4 : (Real.exp w) ^ 2 = Real.exp (2 * w) := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith [h3, h4]
  have hsq2 : w ^ 2 ≤ Real.exp (2 * w) := by nlinarith [hsq, sq_nonneg w]
  have hb1 : (b + 1) ≤ Real.pi * w := by
    rw [div_le_iff₀ Real.pi_pos] at hwthresh
    linarith [hwthresh]
  have hlin : (b + 1) * w ≤ Real.pi * Real.exp (2 * w) := by
    have h5 : (b + 1) * w ≤ (Real.pi * w) * w := by nlinarith [hb1, hwnn]
    have h6 : (Real.pi * w) * w = Real.pi * w ^ 2 := by ring
    nlinarith [h5, h6, hsq2, Real.pi_pos]
  calc
    Real.exp (b * w) * Real.exp (-Real.pi * Real.exp (2 * w)) =
        Real.exp (b * w - Real.pi * Real.exp (2 * w)) := by
      rw [← Real.exp_add]
      ring_nf
    _ ≤ Real.exp (-w) := Real.exp_le_exp.mpr (by linarith [hlin])

/-- On the positive half-line, `Phi` beats every chosen exponential rate.
This is a consequence of the already-proved two-sided Pólya decay. -/
theorem phi_exp_tail (A : ℝ) :
    ∃ C U : ℝ, 0 ≤ C ∧ 0 ≤ U ∧
      ∀ u : ℝ, U ≤ u → |Phi u| ≤ C * Real.exp (-A * u) := by
  obtain ⟨C, hC⟩ := polya_decay_two_sided
  have hCnn : 0 ≤ C := by
    have h0 := hC 0
    have hpos : 0 < Real.exp (9 * |(0 : ℝ)| / 2) *
        Real.exp (-Real.pi * Real.exp (2 * |(0 : ℝ)|)) := by positivity
    nlinarith [h0, abs_nonneg (Phi 0)]
  let b : ℝ := A + 9 / 2
  let U : ℝ := max 0 ((b + 1) / Real.pi + 1)
  refine ⟨C, U, hCnn, le_max_left _ _, ?_⟩
  intro u hu
  have hu0 : 0 ≤ u := le_trans (le_max_left _ _) hu
  have hphi : |Phi u| ≤ C *
      (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))) := by
    simpa [abs_of_nonneg hu0] using hC u
  have hdom := exp_dominates b U rfl u hu
  have heq : Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u)) =
      Real.exp (-A * u) *
        (Real.exp (b * u) * Real.exp (-Real.pi * Real.exp (2 * u))) := by
    calc
      Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u)) =
          Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)) := by
        rw [← Real.exp_add]
        ring_nf
      _ = Real.exp (-A * u + b * u - Real.pi * Real.exp (2 * u)) := by
        congr 1
        dsimp [b]
        ring_nf
      _ = Real.exp (-A * u) *
            (Real.exp (b * u) * Real.exp (-Real.pi * Real.exp (2 * u))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring_nf
  have hdec : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc
    |Phi u| ≤ C * (Real.exp (9 * u / 2) *
        Real.exp (-Real.pi * Real.exp (2 * u))) := hphi
    _ = C * Real.exp (-A * u) *
        (Real.exp (b * u) * Real.exp (-Real.pi * Real.exp (2 * u))) := by
          rw [heq]
          ring_nf
    _ ≤ C * Real.exp (-A * u) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_left hdom (by positivity)
    _ ≤ C * Real.exp (-A * u) := by
      have hnonneg : 0 ≤ C * Real.exp (-A * u) := by positivity
      nlinarith

/-- The same envelope on both tails, using the proved evenness of `Phi`. -/
theorem phi_exp_abs_tail (A : ℝ) :
    ∃ C U : ℝ, 0 ≤ C ∧ 0 ≤ U ∧
      ∀ v : ℝ, U ≤ |v| → |Phi v| ≤ C * Real.exp (-A * |v|) := by
  obtain ⟨C, U, hC, hU, htail⟩ := phi_exp_tail A
  refine ⟨C, U, hC, hU, ?_⟩
  intro v hv
  by_cases hv0 : 0 ≤ v
  · simpa [abs_of_nonneg hv0] using htail v (by simpa [abs_of_nonneg hv0] using hv)
  · have hneg : v < 0 := lt_of_not_ge hv0
    have htail' := htail (-v) (by simpa [abs_of_neg hneg] using hv)
    rw [abs_of_neg hneg]
    rw [← polya_even v]
    exact htail'

/-- A global bound for `Phi`, assembled from the rapid tails and compact
continuity. -/
theorem phi_bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ v : ℝ, |Phi v| ≤ B := by
  obtain ⟨C, U, hC, hU, htail⟩ := phi_exp_abs_tail 1
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-U) U) polya_smooth.continuous.continuousOn
  have hD0 : 0 ≤ D := by
    have hzero : (0 : ℝ) ∈ Set.Icc (-U) U := by simp [hU]
    have hz := hD 0 hzero
    rw [Real.norm_eq_abs] at hz
    linarith [abs_nonneg (Phi 0)]
  refine ⟨max C D, le_max_of_le_left hC, ?_⟩
  intro v
  by_cases hv : |v| ≤ U
  · have hvI : v ∈ Set.Icc (-U) U := by
      constructor <;> linarith [neg_le_abs v, le_abs_self v]
    have hbound := hD v hvI
    rw [Real.norm_eq_abs] at hbound
    exact hbound.trans (le_max_right _ _)
  · have hlarge : U ≤ |v| := le_of_lt (lt_of_not_ge hv)
    have hbound := htail v hlarge
    have hexp : Real.exp (-(1 : ℝ) * |v|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg v])
    have hCmax : C * 1 ≤ max C D := by
      calc C * 1 = C := mul_one C
        _ ≤ max C D := le_max_left _ _
    exact hbound.trans ((mul_le_mul_of_nonneg_left hexp hC).trans hCmax)

/-- Reuse the literal window support to obtain one global amplitude bound. -/
theorem window_bounded {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ}
    (hf : IsWindow x f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℝ, |f w| ≤ M := by
  let R : ℝ := Real.log x / 2
  have hR : 0 ≤ R := by
    dsimp [R]
    exact (div_nonneg (Real.log_pos hx).le (by norm_num))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-R) R) hf.smooth.continuous.continuousOn
  have hM0 : 0 ≤ M := by
    have hzero : (0 : ℝ) ∈ Set.Icc (-R) R := by simp [hR]
    have hz := hM 0 hzero
    rw [Real.norm_eq_abs] at hz
    linarith [abs_nonneg (f 0)]
  refine ⟨M, hM0, ?_⟩
  intro w
  by_cases hw : |w| ≤ R
  · have hwI : w ∈ Set.Icc (-R) R := by
      constructor <;> linarith [neg_le_abs w, le_abs_self w]
    have hbound := hM w hwI
    rwa [Real.norm_eq_abs] at hbound
  · have hzero : f w = 0 := hf.support w (lt_of_not_ge hw)
    simp [hzero, hM0]

/-- A nonzero window value lies in the centered logarithmic support. -/
theorem abs_le_halfWidth_of_window_ne_zero {x : ℝ} {f : ℝ → ℝ}
    (hf : IsWindow x f) {w : ℝ} (hw : f w ≠ 0) :
    |w| ≤ Real.log x / 2 := by
  exact le_of_not_gt fun h => hw (hf.support w h)

/-- If a shifted window difference is nonzero, at least one Pólya factor is
far out in a tail once the shift exceeds the support width. -/
theorem window_shift_hits_phi_tail {x : ℝ} {f : ℝ → ℝ}
    (hf : IsWindow x f) {U u w : ℝ}
    (hu : U + Real.log x / 2 ≤ u)
    (hdiff : f w - f (w + u) ≠ 0) :
    U ≤ |w| ∨ U ≤ |w + u| := by
  by_cases hleft : f w = 0
  · have hright : f (w + u) ≠ 0 := by
      intro hzero
      exact hdiff (by rw [hleft, hzero]; ring)
    have habs := abs_le_halfWidth_of_window_ne_zero hf hright
    left
    have hw : w + u ≤ Real.log x / 2 := le_trans (le_abs_self _) habs
    have hneg : U ≤ -w := by linarith
    exact hneg.trans (neg_le_abs w)
  · have habs := abs_le_halfWidth_of_window_ne_zero hf hleft
    right
    have hw : -(Real.log x / 2) ≤ w := by
      linarith [neg_le_abs w]
    have hpos : U ≤ w + u := by linarith
    exact hpos.trans (le_abs_self _)

/-- On a nonzero translated window difference, the product of the two Pólya
factors inherits the rapid tail of whichever endpoint is far away. -/
theorem phi_pair_le_of_window_diff {x : ℝ} {f : ℝ → ℝ}
    (hf : IsWindow x f) {A B C U u w : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hglobal : ∀ v : ℝ, |Phi v| ≤ B)
    (htail : ∀ v : ℝ, U ≤ |v| → |Phi v| ≤ C * Real.exp (-A * |v|))
    (hu : U + Real.log x / 2 ≤ u)
    (hdiff : f w - f (w + u) ≠ 0) :
    Phi w * Phi (w + u) ≤
      B * C * Real.exp (-A * (u - Real.log x / 2)) := by
  have hU : U ≤ u - Real.log x / 2 := by linarith
  have hfar : u - Real.log x / 2 ≤ |w| ∨
      u - Real.log x / 2 ≤ |w + u| := by
    apply window_shift_hits_phi_tail hf (U := u - Real.log x / 2) ?_ hdiff
    linarith
  rcases hfar with hfar | hfar
  · have ht := htail w (hU.trans hfar)
    have hexp : Real.exp (-A * |w|) ≤
        Real.exp (-A * (u - Real.log x / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hsmall : Phi w ≤ C * Real.exp (-A * (u - Real.log x / 2)) :=
      (le_abs_self _).trans (ht.trans (mul_le_mul_of_nonneg_left hexp hC))
    calc
      Phi w * Phi (w + u) ≤
          (C * Real.exp (-A * (u - Real.log x / 2))) * Phi (w + u) :=
        mul_le_mul_of_nonneg_right hsmall
          (RHClose.PhiPositivity.phiNonneg_holds _)
      _ ≤ (C * Real.exp (-A * (u - Real.log x / 2))) * B :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hglobal _)) (by positivity)
      _ = B * C * Real.exp (-A * (u - Real.log x / 2)) := by ring
  · have ht := htail (w + u) (hU.trans hfar)
    have hexp : Real.exp (-A * |w + u|) ≤
        Real.exp (-A * (u - Real.log x / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hsmall : Phi (w + u) ≤ C * Real.exp (-A * (u - Real.log x / 2)) :=
      (le_abs_self _).trans (ht.trans (mul_le_mul_of_nonneg_left hexp hC))
    calc
      Phi w * Phi (w + u) ≤
          Phi w * (C * Real.exp (-A * (u - Real.log x / 2))) :=
        mul_le_mul_of_nonneg_left hsmall
          (RHClose.PhiPositivity.phiNonneg_holds _)
      _ ≤ B * (C * Real.exp (-A * (u - Real.log x / 2))) :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hglobal _)) (by positivity)
      _ = B * C * Real.exp (-A * (u - Real.log x / 2)) := by ring

/-- Pointwise rapid envelope for the shifted weighted-jump integrand. -/
theorem weightedJump_integrand_le {x : ℝ} {f : ℝ → ℝ}
    (hf : IsWindow x f) {A B C M U u w : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hfbound : ∀ v : ℝ, |f v| ≤ M)
    (hglobal : ∀ v : ℝ, |Phi v| ≤ B)
    (htail : ∀ v : ℝ, U ≤ |v| → |Phi v| ≤ C * Real.exp (-A * |v|))
    (hu : U + Real.log x / 2 ≤ u) :
    Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2 ≤
      (B * C * Real.exp (-A * (u - Real.log x / 2))) * (2 * M) ^ 2 := by
  have hconst : 0 ≤ B * C * Real.exp (-A * (u - Real.log x / 2)) := by positivity
  by_cases hdiff : f w - f (w + u) = 0
  · have hnonneg : 0 ≤
        (B * C * Real.exp (-A * (u - Real.log x / 2))) * (2 * M) ^ 2 :=
      mul_nonneg hconst (sq_nonneg _)
    simpa [hdiff] using hnonneg
  · have hpair := phi_pair_le_of_window_diff hf hA hC hglobal htail hu hdiff
    have hdiffAbs : |f w - f (w + u)| ≤ 2 * M := by
      calc
        |f w - f (w + u)| ≤ |f w| + |f (w + u)| := by
          simpa using abs_sub_le (f w) 0 (f (w + u))
        _ ≤ M + M := add_le_add (hfbound w) (hfbound (w + u))
        _ = 2 * M := by ring
    have hsq : (f w - f (w + u)) ^ 2 ≤ (2 * M) ^ 2 := by
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr hdiffAbs
    have hpair0 : 0 ≤ Phi w * Phi (w + u) :=
      mul_nonneg (RHClose.PhiPositivity.phiNonneg_holds _)
        (RHClose.PhiPositivity.phiNonneg_holds _)
    calc
      Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2 ≤
          (B * C * Real.exp (-A * (u - Real.log x / 2))) *
            (f w - f (w + u)) ^ 2 :=
        mul_le_mul_of_nonneg_right hpair (sq_nonneg _)
      _ ≤ (B * C * Real.exp (-A * (u - Real.log x / 2))) *
            (2 * M) ^ 2 := mul_le_mul_of_nonneg_left hsq hconst

/-- The shifted jump integrand is supported in an interval of length
`u + log x` when `u ≥ 0`. -/
theorem weightedJump_integrand_zero_outside {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) {u : ℝ} (hu : 0 ≤ u)
    {w : ℝ}
    (hw : w ∉ Set.Icc (-(u + Real.log x / 2)) (Real.log x / 2)) :
    Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2 = 0 := by
  have hR : 0 ≤ Real.log x / 2 := by
    exact div_nonneg (Real.log_pos hx).le (by norm_num)
  simp only [Set.mem_Icc, not_and_or, not_le] at hw
  rcases hw with hleft | hright
  · have hf1 : f w = 0 := hf.support w (by
      have hneg : Real.log x / 2 < -w := by linarith
      exact hneg.trans_le (neg_le_abs w))
    have hf2 : f (w + u) = 0 := hf.support (w + u) (by
      have hneg : Real.log x / 2 < -(w + u) := by linarith
      exact hneg.trans_le (neg_le_abs (w + u)))
    simp [hf1, hf2]
  · have hf1 : f w = 0 := hf.support w (hright.trans_le (le_abs_self w))
    have hf2 : f (w + u) = 0 := hf.support (w + u) (by
      have hpos : Real.log x / 2 < w + u := by linarith
      exact hpos.trans_le (le_abs_self (w + u)))
    simp [hf1, hf2]

/-- Integrating the pointwise support estimate gives exponential decay of
the weighted jump, up to the explicit support-length factor `u + log x`. -/
theorem weightedJump_le_exp_of_bounds {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) {A B C M U u : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hfbound : ∀ v : ℝ, |f v| ≤ M)
    (hglobal : ∀ v : ℝ, |Phi v| ≤ B)
    (htail : ∀ v : ℝ, U ≤ |v| → |Phi v| ≤ C * Real.exp (-A * |v|))
    (hu : U + Real.log x / 2 ≤ u) (hu0 : 0 ≤ u) :
    weightedJump Phi f u ≤
      (u + Real.log x) *
        ((B * C * Real.exp (-A * (u - Real.log x / 2))) * (2 * M) ^ 2) := by
  let s : Set ℝ := Set.Icc (-(u + Real.log x / 2)) (Real.log x / 2)
  let K : ℝ := (B * C * Real.exp (-A * (u - Real.log x / 2))) * (2 * M) ^ 2
  have hInt : Integrable
      (fun w : ℝ => Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2) :=
    RHClose.PolyaWeightedJumpLimit.weightedJump_integrable hf.smooth.continuous
      (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) u
  have hconstInt : IntegrableOn (fun _ : ℝ => K) s := by
    refine MeasureTheory.integrableOn_const ?_ (by finiteness)
    dsimp [s]
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hpoint : ∀ w ∈ s,
      Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2 ≤ K := by
    intro w _
    exact weightedJump_integrand_le hf hA hB hC hM hfbound hglobal htail hu
  have hmono := setIntegral_mono_on hInt.integrableOn hconstInt
    (by dsimp [s]; exact measurableSet_Icc) hpoint
  have hsupport :
      (∫ w in s, Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2) =
        ∫ w : ℝ, Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro w hw
    exact weightedJump_integrand_zero_outside hx hf hu0 hw
  unfold weightedJump
  rw [← hsupport]
  calc
    (∫ w in s, Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2) ≤
        ∫ _w in s, K := hmono
    _ = (u + Real.log x) * K := by
      dsimp [s]
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by
        have hR : 0 ≤ Real.log x / 2 :=
          div_nonneg (Real.log_pos hx).le (by norm_num)
        linarith), smul_eq_mul]
      ring

/-- For every chosen exponential rate, the shifted Pólya jump has that
rate up to one explicit linear support-length factor. -/
theorem weightedJump_rapid_tail {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) (A : ℝ) (hA : 0 ≤ A) :
    ∃ D V : ℝ, 0 ≤ D ∧ 0 ≤ V ∧
      ∀ u : ℝ, V ≤ u →
        weightedJump Phi f u ≤ D * (u + Real.log x) * Real.exp (-A * u) := by
  obtain ⟨C, U, hC, hU, htail⟩ := phi_exp_abs_tail A
  obtain ⟨B, hB, hglobal⟩ := phi_bounded
  obtain ⟨M, hM, hfbound⟩ := window_bounded hx hf
  let R : ℝ := Real.log x / 2
  let D : ℝ := B * C * Real.exp (A * R) * (2 * M) ^ 2
  let V : ℝ := max 0 (U + R)
  have hR : 0 ≤ R := by dsimp [R]; exact div_nonneg (Real.log_pos hx).le (by norm_num)
  refine ⟨D, V, by dsimp [D]; positivity, le_max_left _ _, ?_⟩
  intro u hu
  have hu0 : 0 ≤ u := le_trans (le_max_left _ _) hu
  have hu1 : U + Real.log x / 2 ≤ u := by
    have h := le_trans (le_max_right (0 : ℝ) (U + R)) hu
    simpa [R, V] using h
  have hJ := weightedJump_le_exp_of_bounds hx hf hA hB hC hM
    hfbound hglobal htail hu1 hu0
  calc
    weightedJump Phi f u ≤
        (u + Real.log x) *
          ((B * C * Real.exp (-A * (u - R))) * (2 * M) ^ 2) := by
      simpa [R] using hJ
    _ = D * (u + Real.log x) * Real.exp (-A * u) := by
      dsimp [D]
      rw [show -A * (u - R) = A * R + -A * u by ring, Real.exp_add]
      ring

private theorem exp_neg_twenty_log {n : ℕ} (hn : 0 < n) :
    Real.exp (-(20 : ℝ) * Real.log (n : ℝ)) =
      (((n : ℝ) ^ 20)⁻¹) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show -(20 : ℝ) * Real.log (n : ℝ) =
      -((20 : ℝ) * Real.log (n : ℝ)) by ring, Real.exp_neg]
  congr 1
  have hpow : Real.exp ((20 : ℝ) * Real.log (n : ℝ)) =
      (Real.exp (Real.log (n : ℝ))) ^ 20 := by
    simpa using (Real.exp_nat_mul (Real.log (n : ℝ)) 20)
  rw [hpow, Real.exp_log hnR]

/-- The explicit rapid-jump bound makes the twelfth-power weighted Pólya
prime tooth eventually comparable to the summable sixth-power series. -/
theorem weightedPrimeTerm_pow12_tail {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    ∃ K V : ℝ, 0 ≤ K ∧
      ∀ n : ℕ, 1 ≤ n → Real.exp V ≤ (n : ℝ) →
        (n : ℝ) ^ 12 * RHClose.PolyaPrimeEnergyLimit.fullWeightedPrimeTerm f n ≤
          K / (n : ℝ) ^ 6 := by
  obtain ⟨D, V, hD, _hV, htail⟩ := weightedJump_rapid_tail hx hf 20 (by norm_num)
  let K : ℝ := D * (1 + Real.log x)
  have hlogx : 0 ≤ Real.log x := (Real.log_pos hx).le
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, V, hK, ?_⟩
  intro n hn hVn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlogV : V ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos V) hVn
    simpa using h
  have hJ := htail (Real.log (n : ℝ)) hlogV
  have hJ0 : 0 ≤ weightedJump Phi f (Real.log (n : ℝ)) :=
    RHClose.WeightedWeilIdentity.weightedJump_nonneg Phi f
      RHClose.PhiPositivity.phiNonneg_holds _
  have hweight0 : 0 ≤ Λ n / Real.sqrt (n : ℝ) :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hweight : Λ n / Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have hsqrt : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr hnR
    have hlogn : Real.log (n : ℝ) ≤ n := by
      have := Real.log_le_sub_one_of_pos hnpos
      linarith
    calc
      Λ n / Real.sqrt (n : ℝ) ≤ Λ n := div_le_self ArithmeticFunction.vonMangoldt_nonneg hsqrt
      _ ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ n := hlogn
  have hlogsum : Real.log (n : ℝ) + Real.log x ≤
      (n : ℝ) * (1 + Real.log x) := by
    have hlogn : Real.log (n : ℝ) ≤ n := by
      have := Real.log_le_sub_one_of_pos hnpos
      linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hnR) hlogx]
  have hJbound : weightedJump Phi f (Real.log (n : ℝ)) ≤
      K * (n : ℝ) * Real.exp (-(20 : ℝ) * Real.log (n : ℝ)) := by
    calc
      weightedJump Phi f (Real.log (n : ℝ)) ≤
          D * (Real.log (n : ℝ) + Real.log x) *
            Real.exp (-(20 : ℝ) * Real.log (n : ℝ)) := hJ
      _ ≤ D * ((n : ℝ) * (1 + Real.log x)) *
            Real.exp (-(20 : ℝ) * Real.log (n : ℝ)) := by
        gcongr
      _ = K * (n : ℝ) * Real.exp (-(20 : ℝ) * Real.log (n : ℝ)) := by
        dsimp [K]
        ring
  have hterm : RHClose.PolyaPrimeEnergyLimit.fullWeightedPrimeTerm f n ≤
      (n : ℝ) * (K * (n : ℝ) * Real.exp (-(20 : ℝ) * Real.log (n : ℝ))) := by
    unfold RHClose.PolyaPrimeEnergyLimit.fullWeightedPrimeTerm
    calc
      (Λ n / Real.sqrt (n : ℝ)) * weightedJump Phi f (Real.log (n : ℝ)) ≤
          (n : ℝ) * weightedJump Phi f (Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hweight hJ0
      _ ≤ (n : ℝ) * (K * (n : ℝ) *
          Real.exp (-(20 : ℝ) * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hJbound hnpos.le
  calc
    (n : ℝ) ^ 12 * RHClose.PolyaPrimeEnergyLimit.fullWeightedPrimeTerm f n ≤
        (n : ℝ) ^ 12 * ((n : ℝ) * (K * (n : ℝ) *
          Real.exp (-(20 : ℝ) * Real.log (n : ℝ)))) :=
      mul_le_mul_of_nonneg_left hterm (by positivity)
    _ = K / (n : ℝ) ^ 6 := by
      rw [exp_neg_twenty_log hn0]
      field_simp

/-- The formerly missing polynomially weighted square-summability of the
literal Pólya prime-edge vectors. -/
theorem summable_pow12_primeEdge_normSq {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    Summable (fun n : ℕ => (n : ℝ) ^ 12 *
      ‖RHClose.PolyaPeterssonEdge.primeEdgeLp f hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) n‖ ^ 2) := by
  obtain ⟨K, V, hK, htail⟩ := weightedPrimeTerm_pow12_tail hx hf
  have hmajor : Summable (fun n : ℕ => K / (n : ℝ) ^ 6) := by
    have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 6) :=
      (Real.summable_one_div_nat_pow (p := 6)).mpr (by norm_num)
    simpa [div_eq_mul_inv, mul_comm] using hs.mul_left K
  apply hmajor.of_norm_bounded_eventually
  have hV : ∀ᶠ n : ℕ in atTop, Real.exp V < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (Real.exp V)
  have hcof : ∀ᶠ n : ℕ in Filter.cofinite,
      1 ≤ n ∧ Real.exp V < (n : ℝ) := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (1 : ℕ), hV] with n hn hnV
    exact ⟨hn, hnV⟩
  filter_upwards [hcof] with n ⟨hn, hnV⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [RHClose.PolyaPeterssonEdge.norm_sq_primeEdgeLp]
  exact htail n hn hnV.le

private theorem pow5_mul_le_sq_majorant {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (n : ℝ) ^ 5 * t ≤
      ((n : ℝ) ^ 12 * t ^ 2 + 1 / (n : ℝ) ^ 2) / 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := two_mul_le_add_sq ((n : ℝ) ^ 6 * t) (1 / (n : ℝ))
  have h1 : 2 * ((n : ℝ) ^ 6 * t) * (1 / (n : ℝ)) =
      2 * (n : ℝ) ^ 5 * t := by
    field_simp
  have h2 : ((n : ℝ) ^ 6 * t) ^ 2 = (n : ℝ) ^ 12 * t ^ 2 := by ring
  have h3 : (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) ^ 2 := by ring
  rw [h1, h2, h3] at h
  linarith

/-- The analytic input of `edgeError_tendsto_zero_of_weighted_summable`
is discharged for every genuine Pólya window, using the previous rapid jump
estimate and Cauchy--Schwarz in the elementary `2ab ≤ a²+b²` form. -/
theorem summable_pow5_primeEdge_norm {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    Summable (fun n : ℕ => (n : ℝ) ^ 5 *
      ‖RHClose.PolyaPeterssonEdge.primeEdgeLp f hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) n‖) := by
  let e : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun n =>
    RHClose.PolyaPeterssonEdge.primeEdgeLp f hf.smooth.continuous
      (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) n
  have hsq : Summable (fun n : ℕ => (n : ℝ) ^ 12 * ‖e n‖ ^ 2) :=
    summable_pow12_primeEdge_normSq hx hf
  have hpow : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  have hmajor : Summable (fun n : ℕ =>
      ((n : ℝ) ^ 12 * ‖e n‖ ^ 2 + 1 / (n : ℝ) ^ 2) / 2) := by
    simpa [div_eq_mul_inv, mul_comm] using (hsq.add hpow).mul_left (1 / 2 : ℝ)
  apply hmajor.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hn : n = 0
  · subst n
    simp [e]
  · exact pow5_mul_le_sq_majorant (Nat.pos_of_ne_zero hn) ‖e n‖

end

#print axioms RHClose.PolyaWeightedJumpRapidTail.phi_exp_tail
#print axioms RHClose.PolyaWeightedJumpRapidTail.phi_exp_abs_tail
#print axioms RHClose.PolyaWeightedJumpRapidTail.phi_bounded
#print axioms RHClose.PolyaWeightedJumpRapidTail.window_bounded
#print axioms RHClose.PolyaWeightedJumpRapidTail.window_shift_hits_phi_tail
#print axioms RHClose.PolyaWeightedJumpRapidTail.phi_pair_le_of_window_diff
#print axioms RHClose.PolyaWeightedJumpRapidTail.weightedJump_integrand_le
#print axioms RHClose.PolyaWeightedJumpRapidTail.weightedJump_integrand_zero_outside
#print axioms RHClose.PolyaWeightedJumpRapidTail.weightedJump_le_exp_of_bounds
#print axioms RHClose.PolyaWeightedJumpRapidTail.weightedJump_rapid_tail
#print axioms RHClose.PolyaWeightedJumpRapidTail.summable_pow12_primeEdge_normSq
#print axioms RHClose.PolyaWeightedJumpRapidTail.summable_pow5_primeEdge_norm
