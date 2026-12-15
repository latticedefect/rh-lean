-- MOVED from intake/raw/plans_2026-11-08/level_three/Arch.lean@b75b7a677 (whole file, raw).
import Mathlib
import Vendor.Whole.Nov08.Cutoff
import Vendor.Whole.Nov08.LevelThree.Complement
import Definitions.Def_RH_Thesis_CC
import Definitions.Def_RH_Thesis_LevyEnergy
import Theorems.Thm_RH_Thesis_CC_hasSum_termK
import Theorems.Thm_RH_Thesis_CC_termK_nonneg
import Theorems.Thm_RH_Thesis_LevyEnergy_termK_eq_integral
import Theorems.Thm_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real

/-!
# Arch: the level-3 form of a polynomial piece in window space

Tom: "Yes, matrix identities", "you can do it".

On a window the sealed `RH.Thesis.LevyEnergy.arch_eq_levy` writes the archimedean term as `k(0)‖g‖² + E(g)` (`E` the Lévy jump
energy) and `autocorr_eq_spectral_real` writes the prime term through the autocorrelation. Their proofs
(`intake/raw/plans_2026-11-02/digamma_fix/LevyEnergy.lean`, read end to end) use only five facts about `g` (`Spectral`): `ĝ`
continuous, `ĝ²` and `ĝ² k` integrable on `(0, ∞)`, Plancherel, and the autocorrelation identity. They are re-run here under
`Spectral` (`pairing_term_of_spectral`, `arch_eq_levy_of_spectral`), the proofs copied with only the source of those facts
changed. A polynomial piece `p 1_{(−r,r)}` has all five (`spectral_piece`): the autocorrelation identity by the cutoff limit
(`autocorr_piece`), the rest from `Cutoff.lean` and `Complement.lean`. Hence, for a piece `q`,
`(1/π) ∫₀^∞ q̂² K₂ = k(0) ∫ q² + E(q) − √2 log 2 · A_q(log 2)` (`form_piece`): the low block of the level-3 certificate in
window space, where its entries are integrals of polynomials against `e^{−(2n+½)u}`.

Intake (not built). Compile after the scratch modules of `Complement.lean` (its header), with
`lake env lean -R intake/raw/plans_2026-11-08 -o .lake/level3_scratch/level_three/Complement.olean intake/raw/plans_2026-11-08/level_three/Complement.lean`
run under the same `LEAN_PATH`: `lake env sh -c 'LEAN_PATH=$LEAN_PATH:.lake/level3_scratch lean intake/raw/plans_2026-11-08/level_three/Arch.lean'`.
-/

open MeasureTheory Filter Topology RH.Thesis RH.Thesis.CC

namespace RH.LevelThree

/-- The five spectral facts the window-space identities use. -/
structure Spectral (g : ℝ → ℝ) : Prop where
  cont : Continuous (cosTransform g)
  sq : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0)
  arch : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0)
  plan : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 = Real.pi * ∫ w, g w ^ 2
  auto : ∀ u, autocorr g u = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Real.cos (τ * u)

/-! ## The kernel series (as in `LevyEnergy.lean`, from the sealed `hasSum_termK`) -/

theorem summable_termK' (τ : ℝ) : Summable (fun n : ℕ => termK n τ) := (hasSum_termK τ).summable

theorem archKernel_series' (τ : ℝ) : archKernel τ = archKernel 0 + ∑' n : ℕ, termK n τ := by
  rw [(hasSum_termK τ).tsum_eq]; ring

theorem termK_continuous' (n : ℕ) : Continuous (termK n) := by
  unfold termK
  have hp : ∀ τ : ℝ, ((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2 ≠ 0 := fun τ => by positivity
  exact continuous_const.sub (continuous_const.div (by fun_prop) hp)

/-! ## The identities under `Spectral` (proofs of `LevyEnergy.lean`'s `pairing_term`, `arch_eq_levy`) -/

/-- **Pairing**, under `Spectral`: `(1/π)∫₀^∞ ĝ² termK n = ∫₀^∞ 2e^{−(2n+½)u}(‖g‖² − A_g(u)) du`. -/
theorem pairing_term_of_spectral {g : ℝ → ℝ} (hS : Spectral g) (n : ℕ) :
    (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ)
      = ∫ u in Set.Ioi (0 : ℝ),
          2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u) := by
  set b : ℝ := 2 * (n : ℝ) + 1 / 2 with hbdef
  have hb : 0 < b := by rw [hbdef]; positivity
  have hg2 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0) := hS.sq
  have hexp : IntegrableOn (fun u : ℝ => Real.exp (-b * u)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  set F : ℝ → ℝ → ℝ := fun τ u =>
    cosTransform g τ ^ 2 * (2 * Real.exp (-b * u) * (1 - Real.cos (τ * u))) with hFdef
  set μ : Measure ℝ := volume.restrict (Set.Ioi 0) with hμ
  have hprod : Integrable (fun z : ℝ × ℝ => (4 * cosTransform g z.1 ^ 2) * Real.exp (-b * z.2))
      (μ.prod μ) := (hg2.const_mul 4).mul_prod hexp
  have hFint : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine hprod.mono' ?_ ?_
    · have hc : Continuous (Function.uncurry F) := by
        have hc1 : Continuous (fun z : ℝ × ℝ => cosTransform g z.1) := hS.cont.comp continuous_fst
        have hc2 : Continuous (fun z : ℝ × ℝ => Real.exp (-b * z.2)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_snd)
        have hc3 : Continuous (fun z : ℝ × ℝ => Real.cos (z.1 * z.2)) :=
          Real.continuous_cos.comp (continuous_fst.mul continuous_snd)
        simp only [hFdef]
        exact (hc1.pow 2).mul ((continuous_const.mul hc2).mul (continuous_const.sub hc3))
      exact hc.aestronglyMeasurable
    · filter_upwards with z
      simp only [Function.uncurry, hFdef]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.exp (-b * z.2))]
      have h1 : |1 - Real.cos (z.1 * z.2)| ≤ 2 := by
        have := Real.abs_cos_le_one (z.1 * z.2)
        rw [abs_le] at this ⊢
        constructor <;> linarith
      have h2 : 0 ≤ cosTransform g z.1 ^ 2 * (2 * Real.exp (-b * z.2)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have hτ : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ)
      = ∫ τ, ∫ u, F τ u ∂μ ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [RH.Thesis.LevyEnergy.termK_eq_integral n τ, ← MeasureTheory.integral_const_mul]
  have hswap : (∫ τ, ∫ u, F τ u ∂μ ∂μ) = ∫ u, ∫ τ, F τ u ∂μ ∂μ :=
    MeasureTheory.integral_integral_swap hFint
  have hinner : ∀ u : ℝ, (∫ τ, F τ u ∂μ)
      = 2 * Real.exp (-b * u) * (Real.pi * ((∫ w, g w ^ 2) - autocorr g u)) := by
    intro u
    have hcos : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Real.cos (τ * u)) (Set.Ioi 0) := by
      have hmul : IntegrableOn (fun τ => Real.cos (τ * u) * cosTransform g τ ^ 2) (Set.Ioi 0) := by
        refine Integrable.bdd_mul (c := 1) hg2 ?_ ?_
        · exact (by fun_prop : Continuous fun τ : ℝ => Real.cos (τ * u)).aestronglyMeasurable.restrict
        · filter_upwards with τ
          simpa using Real.abs_cos_le_one (τ * u)
      exact hmul.congr (Filter.Eventually.of_forall fun τ => mul_comm _ _)
    have hpl := hS.plan
    have hwk := hS.auto u
    have hpt : (fun τ => F τ u) = fun τ => (2 * Real.exp (-b * u))
        * (cosTransform g τ ^ 2 - cosTransform g τ ^ 2 * Real.cos (τ * u)) := by
      funext τ; simp only [hFdef]; ring
    rw [hpt, MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hg2 hcos, hpl]
    have hwk' : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Real.cos (τ * u))
        = Real.pi * autocorr g u := by
      have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [hwk, ← mul_assoc, mul_one_div_cancel hπ, one_mul]
    rw [hwk']
    ring
  rw [hτ, hswap]
  simp_rw [hinner]
  rw [show (fun u : ℝ => 2 * Real.exp (-b * u) * (Real.pi * ((∫ w, g w ^ 2) - autocorr g u)))
      = fun u : ℝ => Real.pi * (2 * Real.exp (-b * u) * ((∫ w, g w ^ 2) - autocorr g u)) by
      funext u; ring]
  rw [MeasureTheory.integral_const_mul]
  field_simp

/-- **(★) under `Spectral`**: `(1/π)∫₀^∞ ĝ² k = k(0)‖g‖² + E(g)`. -/
theorem arch_eq_levy_of_spectral {g : ℝ → ℝ} (hS : Spectral g) :
    (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = archKernel 0 * (∫ w, g w ^ 2) + RH.Thesis.LevyEnergy.levyEnergy g := by
  have hk := hS.arch
  have hg2 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0) := hS.sq
  have hpl := hS.plan
  have hdiff : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (archKernel τ - archKernel 0))
      (Set.Ioi 0) := by
    refine (hk.sub (hg2.const_mul (archKernel 0))).congr (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Pi.sub_apply]; ring
  have hterm_int : ∀ n : ℕ, IntegrableOn (fun τ => cosTransform g τ ^ 2 * termK n τ) (Set.Ioi 0) := by
    intro n
    have hbd : ∀ τ : ℝ, termK n τ ≤ 1 / ((n : ℝ) + 1 / 4) := by
      intro τ
      unfold termK
      have : 0 ≤ ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2) := by positivity
      linarith
    have hmul : IntegrableOn (fun τ => termK n τ * cosTransform g τ ^ 2) (Set.Ioi 0) := by
      refine Integrable.bdd_mul (c := 1 / ((n : ℝ) + 1 / 4)) hg2
        (termK_continuous' n).aestronglyMeasurable.restrict ?_
      filter_upwards with τ
      rw [Real.norm_eq_abs, abs_of_nonneg (termK_nonneg n τ)]
      exact hbd τ
    exact hmul.congr (Filter.Eventually.of_forall fun τ => mul_comm _ _)
  have hpartial : ∀ N : ℕ, (∑ n ∈ Finset.range N,
      ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ)
      ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (archKernel τ - archKernel 0) := by
    intro N
    rw [← MeasureTheory.integral_finsetSum _ (fun n _ => hterm_int n)]
    refine setIntegral_mono_on (integrable_finsetSum _ (fun n _ => hterm_int n)) hdiff
      measurableSet_Ioi fun τ _ => ?_
    rw [archKernel_series' τ, add_sub_cancel_left, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (summable_termK' τ).sum_le_tsum (Finset.range N) (fun n _ => termK_nonneg n τ)
  have hsumInt : Summable (fun n : ℕ =>
      ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ) :=
    summable_of_sum_range_le
      (fun n => setIntegral_nonneg measurableSet_Ioi fun τ _ =>
        mul_nonneg (sq_nonneg _) (termK_nonneg n τ)) hpartial
  have hnn : ∀ n : ℕ, ∀ τ : ℝ, 0 ≤ cosTransform g τ ^ 2 * termK n τ :=
    fun n τ => mul_nonneg (sq_nonneg _) (termK_nonneg n τ)
  have hinter : (∫ τ in Set.Ioi (0 : ℝ), ∑' n : ℕ, cosTransform g τ ^ 2 * termK n τ)
      = ∑' n : ℕ, ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ := by
    refine MeasureTheory.integral_tsum (fun n => (hterm_int n).aestronglyMeasurable) ?_
    have heq : ∀ n : ℕ, (∫⁻ τ in Set.Ioi (0 : ℝ), ‖cosTransform g τ ^ 2 * termK n τ‖ₑ)
        = ENNReal.ofReal (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ) := by
      intro n
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hterm_int n)
        (Filter.Eventually.of_forall (hnn n))]
      refine lintegral_congr fun τ => ?_
      rw [Real.enorm_eq_ofReal (hnn n τ)]
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => setIntegral_nonneg measurableSet_Ioi
      fun τ _ => hnn n τ) hsumInt]
    exact ENNReal.ofReal_ne_top
  have hsplit : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = archKernel 0 * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2)
        + ∫ τ in Set.Ioi (0 : ℝ), ∑' n : ℕ, cosTransform g τ ^ 2 * termK n τ := by
    have hpt : ∀ τ : ℝ, cosTransform g τ ^ 2 * archKernel τ
        = archKernel 0 * cosTransform g τ ^ 2
          + ∑' n : ℕ, cosTransform g τ ^ 2 * termK n τ := by
      intro τ
      rw [archKernel_series' τ, mul_add, ← tsum_mul_left]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi fun τ _ => hpt τ,
      MeasureTheory.integral_add (hg2.const_mul _) ?_, MeasureTheory.integral_const_mul]
    · have : (fun τ => ∑' n : ℕ, cosTransform g τ ^ 2 * termK n τ)
          = fun τ => cosTransform g τ ^ 2 * (archKernel τ - archKernel 0) := by
        funext τ
        rw [archKernel_series' τ, add_sub_cancel_left, tsum_mul_left]
      rw [this]
      exact hdiff
  rw [hsplit, hinter, hpl]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hE : RH.Thesis.LevyEnergy.levyEnergy g = (1 / Real.pi) * ∑' n : ℕ,
      ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ := by
    unfold RH.Thesis.LevyEnergy.levyEnergy RH.Thesis.LevyEnergy.levyTerm
    rw [← tsum_mul_left]
    exact tsum_congr fun n => (pairing_term_of_spectral hS n).symm
  rw [hE]
  field_simp

/-! ## Polynomial pieces are `Spectral` -/

/-- **The autocorrelation identity for a piece**, by the cutoff limit: `A_q(u) = (1/π)∫₀^∞ q̂² cos(τu)`. -/
theorem autocorr_piece {p : ℝ → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hev : ∀ w, p (-w) = p w) {r : ℝ} (hr : 0 < r)
    (u : ℝ) :
    autocorr (piece p r) u =
      (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform (piece p r) τ ^ 2 * Real.cos (τ * u) := by
  have hp1 : ContDiff ℝ 1 p := hp.of_le (by exact_mod_cast le_top)
  have hpc : Continuous p := hp.continuous
  obtain ⟨C, hdom, hFc, -⟩ := sharp_family hp1 hr
  have hwin : ∀ k, IsWindow (Real.exp (2 * r)) (fun w => p w * cutoff r (sharp r k) w) := fun k =>
    isWindow_mul_cutoff hp hev (sharp_sq_lt hr k) hr.le (by rw [Real.log_exp]; linarith)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-r) r) hpc.continuousOn
  have hM' : ∀ w ∈ Set.Icc (-r) r, |p w| ≤ M := fun w hw => by simpa [Real.norm_eq_abs] using hM w hw
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0 ⟨by linarith, by linarith⟩)
  set bnd : ℝ → ℝ := fun w => Set.indicator (Set.Icc (-r) r) (fun w => |p w|) w
  have hbnd : Integrable bnd := (hpc.abs.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hle : ∀ k w, |p w * cutoff r (sharp r k) w| ≤ M := fun k w => by
    refine (abs_mul_cutoff_le (sharp_sq_lt hr k) hr.le p w).trans ?_
    by_cases hw : w ∈ Set.Icc (-r) r
    · rw [Set.indicator_of_mem hw]; exact hM' w hw
    · rw [Set.indicator_of_notMem hw]; exact hM0
  -- left side converges
  have hL : Tendsto (fun k => autocorr (fun w => p w * cutoff r (sharp r k) w) u) atTop
      (𝓝 (autocorr (piece p r) u)) := by
    unfold autocorr
    refine tendsto_integral_of_dominated_convergence (fun w => M * bnd w)
      (fun k => ((hpc.mul (cutoff_contDiff r _).continuous).mul
        ((hpc.mul (cutoff_contDiff r _).continuous).comp (continuous_id.add continuous_const))).aestronglyMeasurable)
      (hbnd.const_mul M) (fun k => Filter.Eventually.of_forall fun w => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, mul_comm M]
      exact mul_le_mul (abs_mul_cutoff_le (sharp_sq_lt hr k) hr.le p w) (hle k (w + u)) (abs_nonneg _)
        (Set.indicator_nonneg (fun w _ => abs_nonneg (p w)) w)
    · exact Filter.Eventually.of_forall fun w =>
        (tendsto_mul_cutoff_sharp hr p w).mul (tendsto_mul_cutoff_sharp hr p (w + u))
  -- right side converges
  have hR : Tendsto (fun k => (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
      cosTransform (fun w => p w * cutoff r (sharp r k) w) τ ^ 2 * Real.cos (τ * u)) atTop
      (𝓝 ((1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform (piece p r) τ ^ 2 * Real.cos (τ * u))) := by
    refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence (fun τ => C * (1 + τ ^ 2)⁻¹)
      (fun k => (((hFc k).pow 2).mul (Real.continuous_cos.comp
        (continuous_id.mul continuous_const))).aestronglyMeasurable)
      (integrable_inv_one_add_sq.const_mul C).integrableOn (fun k => ?_) ?_)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun τ hτ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)).trans (hdom k τ hτ)
    · exact Filter.Eventually.of_forall fun τ => ((tendsto_cosTransform_sharp hr hpc τ).pow 2).mul_const _
  exact tendsto_nhds_unique hL (hR.congr fun k =>
    (RH.Thesis.LevyEnergy.autocorr_eq_spectral_real (hwin k) u).symm)

/-- **A polynomial piece is `Spectral`.** -/
theorem spectral_piece {p : ℝ → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hev : ∀ w, p (-w) = p w) {r : ℝ} (hr : 0 < r) :
    Spectral (piece p r) := by
  have hp1 : ContDiff ℝ 1 p := hp.of_le (by exact_mod_cast le_top)
  obtain ⟨_, -, -, hcont⟩ := sharp_family hp1 hr
  obtain ⟨C, hC⟩ := piece_sq_le hp1 hr
  refine ⟨hcont, piece_integrableOn_sq hp1 hr, ?_, plancherel_piece hp hev hr, autocorr_piece hp hev hr⟩
  refine ((integrableOn_weight (|archKernel 0| + 6)).const_mul C).mono'
    ((hcont.pow 2).mul RH.ArchEnclosure.continuous_archKernel).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun τ hτ => ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc cosTransform (piece p r) τ ^ 2 * |archKernel τ|
      ≤ (C * (1 + τ ^ 2)⁻¹) * (|archKernel 0| + 6 + 2 * Real.sqrt τ) :=
        mul_le_mul (hC τ hτ) (abs_archKernel_le (le_of_lt hτ)) (abs_nonneg _) ((sq_nonneg _).trans (hC τ hτ))
    _ = C * ((1 + τ ^ 2)⁻¹ * (|archKernel 0| + 6 + 2 * Real.sqrt τ)) := by ring

/-- **The level-3 form of a polynomial piece in window space**: for `p` smooth and even and `r > 0`,
`(1/π)∫₀^∞ q̂² K₂ = k(0) ∫ q² + E(q) − √2 log 2 · A_q(log 2)`, `q = p 1_{(−r,r)}`. -/
theorem form_piece {p : ℝ → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hev : ∀ w, p (-w) = p w) {r : ℝ} (hr : 0 < r) :
    (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform (piece p r) τ ^ 2 * RH.RungTwo.K2 τ =
      archKernel 0 * (∫ w, piece p r w ^ 2) + RH.Thesis.LevyEnergy.levyEnergy (piece p r)
        - Real.sqrt 2 * Real.log 2 * autocorr (piece p r) (Real.log 2) := by
  have hS := spectral_piece hp hev hr
  have hcos : IntegrableOn (fun τ => cosTransform (piece p r) τ ^ 2 * Real.cos (τ * Real.log 2)) (Set.Ioi 0) := by
    refine hS.sq.mono' ((hS.cont.pow 2).mul (Real.continuous_cos.comp
      (continuous_id.mul continuous_const))).aestronglyMeasurable (Filter.Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  have hsplit : ∫ τ in Set.Ioi (0 : ℝ), cosTransform (piece p r) τ ^ 2 * RH.RungTwo.K2 τ =
      (∫ τ in Set.Ioi (0 : ℝ), cosTransform (piece p r) τ ^ 2 * archKernel τ) -
        Real.sqrt 2 * Real.log 2 *
          ∫ τ in Set.Ioi (0 : ℝ), cosTransform (piece p r) τ ^ 2 * Real.cos (τ * Real.log 2) := by
    rw [← integral_const_mul, ← integral_sub hS.arch (hcos.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    unfold RH.RungTwo.K2; ring
  rw [hsplit, mul_sub, arch_eq_levy_of_spectral hS, hS.auto (Real.log 2)]
  ring

end RH.LevelThree
