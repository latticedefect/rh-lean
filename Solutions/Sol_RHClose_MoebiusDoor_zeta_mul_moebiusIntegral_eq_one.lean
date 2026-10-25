-- GENERATED from thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/MoebiusDoor.lean @ new-physics 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). solution for RHClose.MoebiusDoor.zeta_mul_moebiusIntegral_eq_one: inline helpers ['mellin_mf_eq', 'mf_bound_abs', 'mf_eventuallyEq_zero', 'mf_isBigO_bot', 'mf_isBigO_top', 'mf_locallyIntegrable', 'mf_meas', 'moebiusIntegral_differentiableOn', 'moebiusIntegral_eq_mellin']; imports stubs ['mertens_abs_le', 'moebiusIntegral_eq_LSeries']; node hoisted out of namespace as `theorem solution`.
-- Do not edit; regenerate.
import Definitions.Def_RHClose_MoebiusDoor
import Definitions.Def_RiemannHypothesis_Xi
import Definitions.Def_RiemannHypothesis_Zeros
import Theorems.Thm_RHClose_MoebiusDoor_mertens_abs_le
import Theorems.Thm_RHClose_MoebiusDoor_moebiusIntegral_eq_LSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Basic
open Complex Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius


namespace RHClose.MoebiusDoor

open Complex Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius

noncomputable section

theorem mf_meas : Measurable mf := by
  unfold mf
  apply Measurable.indicator _ measurableSet_Ioi
  have hg : Measurable (fun m : ℕ => ((∑ n ∈ Finset.Icc 1 m, μ n : ℤ) : ℂ)) := measurable_from_nat
  have hf : Measurable (fun t : ℝ => ⌊t⌋₊) := Nat.measurable_floor
  exact hg.comp hf

theorem mf_bound_abs (t : ℝ) : ‖mf t‖ ≤ |t| := by
  unfold mf
  by_cases h1 : t ∈ Set.Ioi (1 : ℝ)
  · rw [Set.indicator_of_mem h1, Complex.norm_intCast]
    calc |(mertens t : ℝ)| ≤ t := mertens_abs_le h1.le
      _ ≤ |t| := le_abs_self t
  · rw [Set.indicator_of_notMem h1]; simp

theorem mf_locallyIntegrable : LocallyIntegrableOn mf (Set.Ioi (0 : ℝ)) := by
  have hbase : LocallyIntegrableOn (fun t : ℝ => |t|) (Set.Ioi (0 : ℝ)) :=
    (continuous_abs.locallyIntegrable).locallyIntegrableOn _
  refine hbase.mono_enorm mf_meas.aestronglyMeasurable ?_
  filter_upwards with t
  exact enorm_le_iff_norm_le.mpr (by simpa using mf_bound_abs t)

theorem mf_eventuallyEq_zero : mf =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
  have h : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [h] with t ht
  have hnotmem : t ∉ Set.Ioi (1 : ℝ) := by
    simp only [Set.mem_Iio] at ht
    simp only [Set.mem_Ioi, not_lt]
    linarith
  show mf t = 0
  unfold mf
  exact Set.indicator_of_notMem hnotmem _

/-- `mf` is `O(t^(-b))` near `0`, for any `b`, since it vanishes there (it is supported on
`Set.Ioi 1`). -/
theorem mf_isBigO_bot (b : ℝ) : mf =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-b)) := by
  calc mf =ᶠ[𝓝[>] (0 : ℝ)] 0 := mf_eventuallyEq_zero
    _ =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-b)) := Asymptotics.isBigO_zero _ _

/-- `mf` is `O(t^(1/2+ε))` at `∞`, under `MertensSqrt ε`. -/
theorem mf_isBigO_top (h : MertensSqrt) (ε : ℝ) (hε : 0 < ε) :
    mf =O[atTop] (fun t : ℝ => t ^ (-(-(1 / 2 + ε)))) := by
  obtain ⟨C, hC, hbnd⟩ := h ε hε
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hval : ‖mf t‖ ≤ |(mertens t : ℝ)| := by
    unfold mf
    by_cases hmem : t ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem hmem, Complex.norm_intCast]
    · rw [Set.indicator_of_notMem hmem]; simp
  have hpow : (0 : ℝ) ≤ t ^ (1 / 2 + ε : ℝ) := Real.rpow_nonneg (by linarith) _
  calc ‖mf t‖ ≤ |(mertens t : ℝ)| := hval
    _ ≤ C * t ^ (1 / 2 + ε : ℝ) := hbnd t ht
    _ = C * ‖t ^ (-(-(1 / 2 + ε)) : ℝ)‖ := by rw [neg_neg, Real.norm_of_nonneg hpow]

/-- `mellin mf w` recovers the tail integral `∫ t in Ioi 1, M(t) t^(w-1)`, since `mf` is
`mertens` on `Ioi 1` and `0` below (using `MeasureTheory.setIntegral_indicator`). -/
theorem mellin_mf_eq (w : ℂ) :
    mellin mf w = ∫ t in Set.Ioi (1 : ℝ), (mertens t : ℂ) * (t : ℂ) ^ (w - 1) := by
  unfold mellin mf
  have heq : (fun t : ℝ => (t : ℂ) ^ (w - 1) •
        Set.indicator (Set.Ioi (1 : ℝ)) (fun t => (mertens t : ℂ)) t) =
      Set.indicator (Set.Ioi (1 : ℝ)) (fun t => (t : ℂ) ^ (w - 1) * (mertens t : ℂ)) := by
    funext t
    by_cases h1 : t ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1, smul_eq_mul]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, smul_eq_mul, mul_zero]
  rw [heq, MeasureTheory.setIntegral_indicator measurableSet_Ioi]
  have hint : Set.Ioi (0 : ℝ) ∩ Set.Ioi (1 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi]
    exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩
  rw [hint]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro t _
  ring

/-- `moebiusIntegral s` is `s` times the Mellin transform of `mf` at `-s` (unconditional identity
of `moebiusIntegral`'s and `mellin`'s defining integrals, matching `w - 1 = -s - 1`). -/
theorem moebiusIntegral_eq_mellin (s : ℂ) : moebiusIntegral s = s * mellin mf (-s) := by
  unfold moebiusIntegral
  rw [mellin_mf_eq]

/-- Under `MertensSqrt`, `F` is holomorphic on `Re s > ½`: write `F(s) = s · mellin mf (-s)` and
apply `mellin_differentiableAt_of_isBigO_rpow` (`mf = O(t^{1/2+ε})` at `∞` from `MertensSqrt ε`
with `ε` chosen so `1/2 + ε < Re s₀`; `mf = O(t^{-b})` near `0` trivially, since `mf` vanishes
there), then compose with `s ↦ -s` and multiply by `id` (product rule). -/
theorem moebiusIntegral_differentiableOn (h : MertensSqrt) :
    DifferentiableOn ℂ moebiusIntegral {s : ℂ | 1 / 2 < s.re} := by
  intro s₀ hs₀
  simp only [Set.mem_setOf_eq] at hs₀
  refine DifferentiableAt.differentiableWithinAt ?_
  set ε : ℝ := (s₀.re - 1 / 2) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hfc : LocallyIntegrableOn mf (Set.Ioi (0 : ℝ)) := mf_locallyIntegrable
  have hf_top : mf =O[atTop] (fun t : ℝ => t ^ (-(-(1 / 2 + ε)))) := mf_isBigO_top h ε hε
  have hs_top : (-s₀).re < -(1 / 2 + ε) := by
    rw [Complex.neg_re]; linarith
  have hf_bot : mf =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-((-s₀).re - 1))) := mf_isBigO_bot _
  have hs_bot : (-s₀).re - 1 < (-s₀).re := by linarith
  have hMellinDiff : DifferentiableAt ℂ (mellin mf) (-s₀) :=
    mellin_differentiableAt_of_isBigO_rpow hfc hf_top hs_top hf_bot hs_bot
  have hfun : moebiusIntegral = fun s : ℂ => s * mellin mf (-s) :=
    funext moebiusIntegral_eq_mellin
  rw [hfun]
  have h1 : DifferentiableAt ℂ (fun s : ℂ => -s) s₀ := by fun_prop
  have h2 : DifferentiableAt ℂ (fun s : ℂ => mellin mf (-s)) s₀ := hMellinDiff.comp s₀ h1
  have h3 : DifferentiableAt ℂ (fun s : ℂ => s) s₀ := by fun_prop
  exact h3.mul h2
end

end RHClose.MoebiusDoor

open RHClose RHClose.MoebiusDoor in
theorem solution (h : MertensSqrt) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s * moebiusIntegral s = 1 := by
  have hbase : ∀ w : ℂ, 1 < w.re → riemannZeta w * moebiusIntegral w = 1 := by
    intro w hw
    rw [moebiusIntegral_eq_LSeries hw, ← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hw]
    exact ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hw
  have hkey : ∀ (V : Set ℂ), Convex ℝ V → IsOpen V → V ⊆ {s : ℂ | 1 / 2 < s.re} → (1 : ℂ) ∉ V →
      ∀ z₀ ∈ V, 1 < z₀.re →
      Set.EqOn (fun w => riemannZeta w * moebiusIntegral w) (fun _ => 1) V := by
    intro V hconv hopen hsub h1notin z₀ hz₀V hz₀
    have hAnalyticZeta : AnalyticOnNhd ℂ riemannZeta V := by
      apply DifferentiableOn.analyticOnNhd _ hopen
      intro w hw
      refine (differentiableAt_riemannZeta ?_).differentiableWithinAt
      intro he; apply h1notin; rw [← he]; exact hw
    have hAnalyticF : AnalyticOnNhd ℂ moebiusIntegral V :=
      ((moebiusIntegral_differentiableOn h).mono hsub).analyticOnNhd hopen
    have hAnalyticProd : AnalyticOnNhd ℂ (fun w => riemannZeta w * moebiusIntegral w) V :=
      hAnalyticZeta.mul hAnalyticF
    have hAnalyticOne : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) V := analyticOnNhd_const
    have heventually : (fun w => riemannZeta w * moebiusIntegral w) =ᶠ[𝓝 z₀] (fun _ => (1 : ℂ)) := by
      have hnbhd : {w : ℂ | 1 < w.re} ∈ 𝓝 z₀ :=
        IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re) hz₀
      filter_upwards [hnbhd] with w hw
      exact hbase w hw
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hAnalyticProd hAnalyticOne
      hconv.isPreconnected hz₀V heventually
  have hVpconvex : Convex ℝ {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} := by
    have h1 : {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} =
        (Complex.reLm ⁻¹' (Set.Ioi (1 / 2 : ℝ))) ∩ (Complex.imLm ⁻¹' (Set.Ioi (0 : ℝ))) := by
      ext s; simp [Complex.reLm, Complex.imLm]
    rw [h1]
    exact ((convex_Ioi _).linear_preimage _).inter ((convex_Ioi _).linear_preimage _)
  have hVpopen : IsOpen {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} :=
    IsOpen.inter (isOpen_lt continuous_const Complex.continuous_re)
      (isOpen_lt continuous_const Complex.continuous_im)
  have hVmconvex : Convex ℝ {s : ℂ | 1 / 2 < s.re ∧ s.im < 0} := by
    have h1 : {s : ℂ | 1 / 2 < s.re ∧ s.im < 0} =
        (Complex.reLm ⁻¹' (Set.Ioi (1 / 2 : ℝ))) ∩ (Complex.imLm ⁻¹' (Set.Iio (0 : ℝ))) := by
      ext s; simp [Complex.reLm, Complex.imLm]
    rw [h1]
    exact ((convex_Ioi _).linear_preimage _).inter ((convex_Iio _).linear_preimage _)
  have hVmopen : IsOpen {s : ℂ | 1 / 2 < s.re ∧ s.im < 0} :=
    IsOpen.inter (isOpen_lt continuous_const Complex.continuous_re)
      (isOpen_lt Complex.continuous_im continuous_const)
  have hVp : ∀ w : ℂ, (1 / 2 < w.re ∧ 0 < w.im) → riemannZeta w * moebiusIntegral w = 1 :=
    hkey {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} hVpconvex hVpopen (fun w hw => hw.1)
      (by norm_num) (2 + I) (by norm_num) (by norm_num)
  have hVm : ∀ w : ℂ, (1 / 2 < w.re ∧ w.im < 0) → riemannZeta w * moebiusIntegral w = 1 :=
    hkey {s : ℂ | 1 / 2 < s.re ∧ s.im < 0} hVmconvex hVmopen (fun w hw => hw.1)
      (by norm_num) (2 - I) (by norm_num) (by norm_num)
  rcases lt_trichotomy s.im 0 with him | him | him
  · exact hVm s ⟨hs, him⟩
  · -- real axis case (`Im s = 0`): continuity along `s + i/n → s`
    have hcontZeta : ContinuousAt riemannZeta s :=
      (differentiableAt_riemannZeta hs1).continuousAt
    have hcontF : ContinuousAt moebiusIntegral s := by
      have hop : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
      exact ((moebiusIntegral_differentiableOn h).continuousOn).continuousAt (hop.mem_nhds hs)
    have hcontProd : ContinuousAt (fun w => riemannZeta w * moebiusIntegral w) s :=
      hcontZeta.mul hcontF
    set g : ℕ → ℂ := fun n => s + ((1 : ℝ) / (n + 1) : ℝ) * I with hgdef
    have hgtends : Tendsto g atTop (𝓝 s) := by
      have h0 : Tendsto (fun n : ℕ => ((1 : ℝ) / (n + 1) : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ => (((1 : ℝ) / (n + 1) : ℝ) : ℂ) * I) atTop (𝓝 (0 * I)) := by
        apply Tendsto.mul_const
        exact_mod_cast (Complex.continuous_ofReal.tendsto' 0 0 rfl).comp h0
      simp only [zero_mul] at h2
      have h3 := Tendsto.const_add s h2
      simpa [hgdef] using h3
    have hgre : ∀ n, (g n).re = s.re := by
      intro n
      show (s + ((1 : ℝ) / (n + 1) : ℝ) * I).re = s.re
      rw [Complex.add_re, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
        mul_one, sub_zero, add_zero]
    have hgim : ∀ n, (g n).im = (1 : ℝ) / (n + 1) := by
      intro n
      show (s + ((1 : ℝ) / (n + 1) : ℝ) * I).im = (1 : ℝ) / (n + 1)
      rw [Complex.add_im, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
        mul_zero, add_zero, him, zero_add]
    have hgmem : ∀ n, 1 / 2 < (g n).re ∧ 0 < (g n).im := by
      intro n
      rw [hgre, hgim]
      exact ⟨hs, by positivity⟩
    have hconst : ∀ n, riemannZeta (g n) * moebiusIntegral (g n) = 1 := fun n => hVp (g n) (hgmem n)
    have hlim1 : Tendsto (fun n => riemannZeta (g n) * moebiusIntegral (g n)) atTop (𝓝 1) := by
      simp_rw [hconst]; exact tendsto_const_nhds
    have hlim2 : Tendsto (fun n => riemannZeta (g n) * moebiusIntegral (g n)) atTop
        (𝓝 (riemannZeta s * moebiusIntegral s)) := Filter.Tendsto.comp hcontProd hgtends
    exact tendsto_nhds_unique hlim2 hlim1
  · exact hVp s ⟨hs, him⟩