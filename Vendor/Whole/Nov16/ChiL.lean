-- VENDORED from intake/raw/plans_2026-11-16/qi_criterion/ChiL.lean@eb7f0089 (whole file, sealed as it is; source sha256 ddb1e2c6166ee9dbf5f9da2e83604f3e690f0f35646c83749a20ce4e75495ff5): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-16). What the `ℚ(i)` one-sided door needs of `L(·, χ₋₄)`, Mathlib only.
-- (1) `L(t, χ₋₄) ≠ 0` at every real `t > 0`: the partial sums of `χ₋₄` are `0` or `1`, so Abel summation writes
-- `L(s, χ₋₄) = s ∫₁^∞ S(x) x^(−s−1) dx` with `S ≥ 0`; the right side is holomorphic on `Re s > 0` (Mathlib's Mellin
-- transform) and equal to Mathlib's `LFunction` on `Re s > 1`, hence on `Re s > 0`; at real `t > 0` it is `t` times a
-- positive integral. (2) The Mellin transform of `ψ(x, χ₋₄) = Σ_{n ≤ x} Λ(n) χ₋₄(n)` and of its averages over dilations,
-- in terms of `L′/L`. Intake only: not built, not in the DAG.
import Mathlib

set_option autoImplicit false
noncomputable section

namespace RH.QiCriterion

open MeasureTheory Set Filter Topology

/-- `χ₋₄` with complex values (the same term as `RH.Plans.DedekindGaussian.chiC`). -/
abbrev chiL : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma chiL_natCast (n : ℕ) :
    chiL (n : ZMod 4) = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  simp only [chiL, MulChar.ringHomComp_apply, ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> simp

lemma chiL_ne_one : chiL ≠ 1 := by
  intro h
  have := congrArg (fun χ : DirichletCharacter ℂ 4 => χ (3 : ZMod 4)) h
  simp [chiL, MulChar.ringHomComp_apply] at this
  have hu : IsUnit (3 : ZMod 4) := by decide
  rw [MulChar.one_apply hu] at this
  norm_num at this

/-- The partial sums of `χ₋₄`: `1` when `n ≡ 1, 2 (mod 4)`, `0` otherwise. -/
def chiPart (n : ℕ) : ℝ := if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0

lemma sum_chiL_eq (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, chiL (k : ZMod 4) = (chiPart n : ℂ) := by
  induction n with
  | zero => simp [chiPart]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, chiL_natCast]
    unfold chiPart
    have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h4 with h | h | h | h
    · have h1 : (n + 1) % 4 = 1 := by omega
      have h2 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1, h2]
    · have h1 : (n + 1) % 4 = 2 := by omega
      have h2 : (n + 1) % 2 = 0 := by omega
      simp [h, h1, h2]
    · have h1 : (n + 1) % 4 = 3 := by omega
      have h2 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1, h2]
    · have h1 : (n + 1) % 4 = 0 := by omega
      have h2 : (n + 1) % 2 = 0 := by omega
      simp [h, h1, h2]

lemma chiPart_nonneg (n : ℕ) : 0 ≤ chiPart n := by
  unfold chiPart; split_ifs <;> norm_num

lemma chiPart_le_one (n : ℕ) : chiPart n ≤ 1 := by
  unfold chiPart; split_ifs <;> norm_num

/-- The partial-sum function `S(x) = Σ_{n ≤ x} χ₋₄(n)` on the reals. -/
def chiS (x : ℝ) : ℝ := chiPart ⌊x⌋₊

lemma chiS_nonneg (x : ℝ) : 0 ≤ chiS x := chiPart_nonneg _

lemma chiS_le_one (x : ℝ) : chiS x ≤ 1 := chiPart_le_one _

lemma measurable_chiS : Measurable chiS :=
  (measurable_from_nat (f := chiPart)).comp Nat.measurable_floor

lemma chiS_eq_one {x : ℝ} (h1 : 1 ≤ x) (h2 : x < 2) : chiS x = 1 := by
  have hf : ⌊x⌋₊ = 1 := (Nat.floor_eq_iff (by linarith)).mpr ⟨by simpa using h1, by norm_num; linarith⟩
  simp [chiS, hf, chiPart]

/-- The function whose Mellin transform at `−s` is `∫₁^∞ S(x) x^(−s−1) dx`. -/
def chiF (x : ℝ) : ℂ := Set.indicator (Ioi (1 : ℝ)) (fun y => ((chiS y : ℝ) : ℂ)) x

lemma norm_chiF_le (x : ℝ) : ‖chiF x‖ ≤ 1 := by
  unfold chiF
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · rw [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]
    unfold chiS
    rw [abs_of_nonneg (chiPart_nonneg _)]
    exact chiPart_le_one _
  · rw [Set.indicator_of_notMem hx, norm_zero]
    norm_num

lemma measurable_chiF : Measurable chiF :=
  (Complex.measurable_ofReal.comp measurable_chiS).indicator measurableSet_Ioi

lemma mellin_chiF (s : ℂ) :
    mellin chiF (-s) = ∫ x in Ioi (1 : ℝ), ((chiS x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  unfold mellin chiF
  have h : ∀ x : ℝ, (x : ℂ) ^ (-s - 1) • Set.indicator (Ioi (1 : ℝ)) (fun y => ((chiS y : ℝ) : ℂ)) x
      = Set.indicator (Ioi (1 : ℝ)) (fun y => ((chiS y : ℝ) : ℂ) * (y : ℂ) ^ (-(s + 1))) x := by
    intro x
    by_cases hx : x ∈ Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, smul_eq_mul, mul_comm]
      congr 2
      ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Ioi]
  congr 1
  rw [Set.Ioi_inter_Ioi, max_eq_right zero_le_one]

/-- `s ↦ s ∫₁^∞ S(x) x^(−s−1) dx` is holomorphic on `Re s > 0`. -/
lemma differentiableOn_chiMellin :
    DifferentiableOn ℂ (fun s : ℂ => s * mellin chiF (-s)) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  refine (differentiableAt_id.mul ?_).differentiableWithinAt
  have hloc : LocallyIntegrableOn chiF (Ioi 0) volume := by
    intro x _
    refine ⟨Ioo (x - 1) (x + 1), nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
    exact Measure.integrableOn_of_bounded (M := 1) (by simp [Real.volume_Ioo])
      measurable_chiF.aestronglyMeasurable (ae_of_all _ norm_chiF_le)
  have hO : chiF =O[atTop] fun x : ℝ => x ^ (-(0 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact norm_chiF_le x
  have hO0 : chiF =O[𝓝[>] (0 : ℝ)] fun x : ℝ => x ^ (-(-s.re - 1)) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    have : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
    filter_upwards [this] with x hx
    have hnot : x ∉ Ioi (1 : ℝ) := fun h => by simp at h; linarith [hx.2]
    simp [chiF, Set.indicator_of_notMem hnot]
  have hd := mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1) (s := -s) hloc hO
    (by simp; linarith) hO0 (by simp)
  exact hd.comp s differentiableAt_id.neg

/-- Abel summation: `L(s, χ₋₄) = s ∫₁^∞ S(x) x^(−s−1) dx` on `Re s > 1`. -/
lemma LFunction_chiL_eq_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction chiL s = s * mellin chiF (-s) := by
  rw [DirichletCharacter.LFunction_eq_LSeries chiL hs]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, chiL (k : ZMod 4)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    rw [sum_chiL_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (chiPart_nonneg _), Real.rpow_zero,
      norm_one, mul_one]
    exact chiPart_le_one _
  rw [LSeries_eq_mul_integral (fun n : ℕ => chiL (n : ZMod 4)) le_rfl (by linarith)
    (DirichletCharacter.LSeriesSummable_of_one_lt_re chiL hs) hO, mellin_chiF]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  rw [sum_chiL_eq]
  rfl

/-- `L(s, χ₋₄) = s ∫₁^∞ S(x) x^(−s−1) dx` on `Re s > 0`: both sides are holomorphic there and agree right of `1`. -/
theorem LFunction_chiL_eq {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction chiL s = s * mellin chiF (-s) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction chiL) U :=
    (DirichletCharacter.differentiable_LFunction chiL_ne_one).differentiableOn.analyticOnNhd hUo
  have h2 : AnalyticOnNhd ℂ (fun z : ℂ => z * mellin chiF (-z)) U :=
    differentiableOn_chiMellin.analyticOnNhd hUo
  have h2U : ((2 : ℝ) : ℂ) ∈ U := by show (0 : ℝ) < ((2 : ℝ) : ℂ).re; simp
  have hW : {z : ℂ | 1 < z.re} ∈ 𝓝 ((2 : ℝ) : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show (1 : ℝ) < ((2 : ℝ) : ℂ).re; simp)
  have hev : DirichletCharacter.LFunction chiL =ᶠ[𝓝 ((2 : ℝ) : ℂ)] fun z : ℂ => z * mellin chiF (-z) := by
    filter_upwards [hW] with z hz using LFunction_chiL_eq_of_one_lt hz
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 hUc h2U hev hs

/-- **`L(t, χ₋₄) ≠ 0` at every real `t > 0`.** At real `t` the transform is `t ∫₁^∞ S(x) x^(−t−1) dx`, the integral of
a nonnegative function equal to `x^(−t−1)` on `[1, 2)`.
Proof path: the real non-vanishing of `ζ_{ℚ(i)} = ζ · L(·, χ₋₄)` right of `½` that Landau's theorem needs on the `ℚ(i)`
route's one-sided door. -/
theorem LFunction_chiL_ne_zero_of_real {t : ℝ} (ht : 0 < t) : DirichletCharacter.LFunction chiL (t : ℂ) ≠ 0 := by
  rw [LFunction_chiL_eq (by simpa using ht), mellin_chiF]
  set f : ℝ → ℝ := fun x => chiS x * x ^ (-(t + 1)) with hf
  have hc : ∫ x in Ioi (1 : ℝ), ((chiS x : ℝ) : ℂ) * (x : ℂ) ^ (-((t : ℂ) + 1))
      = ((∫ x in Ioi (1 : ℝ), f x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_trans one_pos hx)
    simp only [hf]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx0]
    push_cast
    ring_nf
  rw [hc]
  have hint : IntegrableOn f (Ioi 1) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -(t + 1)) (by linarith) one_pos)
      (measurable_chiS.mul (measurable_id.pow_const _)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    simp only [hf]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (chiS_nonneg _), abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    exact mul_le_of_le_one_left (Real.rpow_pos_of_pos hx0 _).le (chiS_le_one _)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (chiS_nonneg _) (Real.rpow_pos_of_pos (lt_trans one_pos hx) _).le
  have hpos : 0 < ∫ x in Ioi (1 : ℝ), f x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
    have hsub : Ioo (1 : ℝ) 2 ⊆ Function.support f ∩ Ioi 1 := by
      intro x hx
      refine ⟨?_, hx.1⟩
      have hx0 : (0 : ℝ) < x := lt_trans one_pos hx.1
      simp only [Function.mem_support, hf, chiS_eq_one hx.1.le hx.2, one_mul]
      exact (Real.rpow_pos_of_pos hx0 _).ne'
    have h12 : 0 < volume (Ioo (1 : ℝ) 2) := by rw [Real.volume_Ioo]; norm_num
    exact lt_of_lt_of_le h12 (measure_mono hsub)
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') (Complex.ofReal_ne_zero.mpr hpos.ne')

/-! ### The twisted prime sum `ψ(x, χ₋₄)` and its Mellin transform -/

open scoped ArithmeticFunction

/-- `χ₋₄` with real values (the same term as `RH.Plans.DedekindGaussian.chi4`). -/
def chiR (n : ℕ) : ℝ := ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ)

lemma chiR_ofReal (n : ℕ) : ((chiR n : ℝ) : ℂ) = chiL (n : ZMod 4) := by
  simp [chiR, chiL, MulChar.ringHomComp_apply]

lemma abs_chiR_le (n : ℕ) : |chiR n| ≤ 1 := by
  unfold chiR
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

/-- `ψ(t, χ₋₄) = Σ_{n ≤ t} Λ(n) χ₋₄(n)` (the same term as `RH.OneSided.psiChi`). -/
def psiL (t : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, Λ k * chiR k

lemma measurable_psiL : Measurable psiL :=
  (measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, Λ k * chiR k)).comp Nat.measurable_floor

lemma psiL_eq_zero {v : ℝ} (h1 : 1 ≤ v) (h2 : v < 2) : psiL v = 0 := by
  have hf : ⌊v⌋₊ = 1 := (Nat.floor_eq_iff (by linarith)).mpr ⟨by simpa using h1, by norm_num; linarith⟩
  simp [psiL, hf, ArithmeticFunction.vonMangoldt_apply_one]

lemma abs_sum_twist_le (n : ℕ) : |∑ k ∈ Finset.Icc 1 n, Λ k * chiR k| ≤ (n : ℝ) ^ 2 := by
  have hterm : ∀ k ∈ Finset.Icc 1 n, |Λ k * chiR k| ≤ (n : ℝ) := by
    intro k hk
    have hk1 := Finset.mem_Icc.mp hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1.1
    have h1 : |Λ k| ≤ (k : ℝ) := by
      rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have h2 := Real.log_le_sub_one_of_pos hkpos
      have h3 : Λ k ≤ Real.log (k : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      linarith
    rw [abs_mul]
    calc |Λ k| * |chiR k| ≤ (k : ℝ) * 1 := mul_le_mul h1 (abs_chiR_le k) (abs_nonneg _) (Nat.cast_nonneg k)
      _ ≤ (n : ℝ) := by rw [mul_one]; exact_mod_cast hk1.2
  calc |∑ k ∈ Finset.Icc 1 n, Λ k * chiR k| ≤ ∑ k ∈ Finset.Icc 1 n, |Λ k * chiR k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (n : ℝ) := Finset.sum_le_sum hterm
    _ = (n : ℝ) ^ 2 := by simp; ring

lemma abs_psiL_le {t : ℝ} (ht : 0 ≤ t) : |psiL t| ≤ t ^ 2 := by
  have hn : ((⌊t⌋₊ : ℕ) : ℝ) ≤ t := Nat.floor_le ht
  calc |psiL t| ≤ ((⌊t⌋₊ : ℕ) : ℝ) ^ 2 := abs_sum_twist_le _
    _ ≤ t ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2

lemma sum_twist_eq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((fun m : ℕ => chiL (m : ZMod 4)) * fun m : ℕ => (Λ m : ℂ)) k
      = ((∑ k ∈ Finset.Icc 1 n, Λ k * chiR k : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.mul_apply, ← chiR_ofReal]
  ring

/-- The integrand of the transform of `ψ(·, χ₋₄)`. -/
def gfunL (s : ℂ) (v : ℝ) : ℂ := (v : ℂ) ^ (-(s + 1)) * ((psiL v : ℝ) : ℂ)

lemma integrableOn_gfunL {s : ℂ} (hs : 2 < s.re) : IntegrableOn (gfunL s) (Ioi 1) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := 1 - s.re) (by linarith) one_pos)
    ((Complex.measurable_ofReal.pow_const _).mul
      (Complex.measurable_ofReal.comp measurable_psiL)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv0 : (0 : ℝ) < v := lt_trans one_pos hv
  have hre : (-(s + 1)).re = -s.re - 1 := by simp; ring
  simp only [gfunL]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0, Complex.norm_real, Real.norm_eq_abs, hre]
  have hpw : v ^ (1 - s.re) = v ^ (-s.re - 1) * v ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hv0]
    congr 1
    push_cast
    ring
  rw [hpw]
  exact mul_le_mul_of_nonneg_left (abs_psiL_le hv0.le) (Real.rpow_pos_of_pos hv0 _).le

/-- **The transform of `ψ(·, χ₋₄)`.** For `Re s > 2`, `s ∫₁^∞ v^(−s−1) ψ(v, χ₋₄) dv = −L′(s, χ₋₄)/L(s, χ₋₄)`.
Proof path: Abel summation and Mathlib's `L`-series of `χ₋₄ · Λ`; the twisted half of the `ℚ(i)` reader relation. -/
theorem transform_psiL {s : ℂ} (hs : 2 < s.re) :
    s * ∫ v in Ioi (1 : ℝ), gfunL s v
      = -deriv (DirichletCharacter.LFunction chiL) s / DirichletCharacter.LFunction chiL s := by
  have h1 : 1 < s.re := by linarith
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ((fun m : ℕ => chiL (m : ZMod 4)) * fun m : ℕ => (Λ m : ℂ)) k)
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    rw [sum_twist_eq, Complex.norm_real, one_mul, Real.rpow_two]
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg (n : ℝ))]
    exact abs_sum_twist_le n
  have hL := LSeries_eq_mul_integral _ (by norm_num : (0 : ℝ) ≤ 2) hs
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt chiL h1) hO
  rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq chiL h1] at hL
  have hev : (LSeries fun n : ℕ => chiL (n : ZMod 4)) =ᶠ[𝓝 s] DirichletCharacter.LFunction chiL := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h1] with z hz
    exact (DirichletCharacter.LFunction_eq_LSeries chiL hz).symm
  rw [hev.deriv_eq, ← DirichletCharacter.LFunction_eq_LSeries chiL h1] at hL
  rw [hL]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun v _ => ?_)
  simp only [gfunL]
  rw [sum_twist_eq, mul_comm]
  rfl

/-- **The transform of one dilate of `ψ(·, χ₋₄)`.** For `1 < u < 2` and `Re s > 3`:
`∫₁^∞ x^(−s−1) ψ(x u, χ₋₄) dx = u^s ∫₁^∞ v^(−s−1) ψ(v, χ₋₄) dv` (no boundary term: `ψ(·, χ₋₄) = 0` on `[1, 2)`).
Proof path: the transform of a dilation average of the twisted error, one dilate at a time. -/
theorem dilate_transform_L {u : ℝ} (hu1 : 1 < u) (hu2 : u < 2) {s : ℂ} (hs : 3 < s.re) :
    ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-(s + 1)) * ((psiL (x * u) : ℝ) : ℂ)
      = (u : ℂ) ^ s * ∫ v in Ioi (1 : ℝ), gfunL s v := by
  have hu0 : (0 : ℝ) < u := by linarith
  have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
  have hpt : ∀ x ∈ Ioi (1 : ℝ), (x : ℂ) ^ (-(s + 1)) * ((psiL (x * u) : ℝ) : ℂ)
      = (u : ℂ) ^ (s + 1) * gfunL s (u * x) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    simp only [gfunL]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hu0.le hx0.le, mul_comm u x, ← mul_assoc,
      ← mul_assoc, ← Complex.cpow_add _ _ huc]
    simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_comp_mul_left_Ioi (gfunL s) 1 hu0, mul_one]
  have hI := integrableOn_gfunL (s := s) (by linarith)
  have hI1 : IntegrableOn (gfunL s) (Ioc 1 u) := hI.mono_set Ioc_subset_Ioi_self
  have hI2 : IntegrableOn (gfunL s) (Ioi u) := hI.mono_set (Ioi_subset_Ioi hu1.le)
  have hunion : ∫ v in Ioi (1 : ℝ), gfunL s v = (∫ v in Ioc 1 u, gfunL s v) + ∫ v in Ioi u, gfunL s v := by
    rw [← Ioc_union_Ioi_eq_Ioi hu1.le]
    exact MeasureTheory.setIntegral_union (Set.disjoint_left.mpr fun v hv hv' => not_lt.mpr hv.2 hv')
      measurableSet_Ioi hI1 hI2
  have hlow : ∫ v in Ioc 1 u, gfunL s v = 0 := by
    have hc : ∫ v in Ioc 1 u, gfunL s v = ∫ _v in Ioc 1 u, (0 : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun v hv => ?_)
      simp only [gfunL]
      rw [psiL_eq_zero hv.1.le (lt_of_le_of_lt hv.2 hu2)]
      simp
    rw [hc, integral_zero]
  have htail : ∫ v in Ioi u, gfunL s v = ∫ v in Ioi (1 : ℝ), gfunL s v := by
    rw [hunion, hlow, zero_add]
  have hpow : (u : ℂ) ^ (s + 1) = (u : ℂ) ^ s * (u : ℂ) := by
    rw [Complex.cpow_add _ _ huc, Complex.cpow_one]
  rw [htail, hpow, Complex.real_smul, Complex.ofReal_inv]
  field_simp

/-- The dilation average of `ψ(·, χ₋₄)` (the same term as `RH.OneSided.dilAvgChi`). -/
def dilAvgL (k : ℝ → ℝ) (w x : ℝ) : ℝ := ∫ u in (1 : ℝ)..w, psiL (x * u) * k u

lemma exists_bound_kL (k : ℝ → ℝ) (hk : Continuous k) (w : ℝ) :
    ∃ Kb : ℝ, 0 ≤ Kb ∧ ∀ u ∈ Icc (1 : ℝ) w, |k u| ≤ Kb := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := k) (s := Icc (1 : ℝ) w) hk.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun u hu => (hC u hu).trans (le_max_left _ _)⟩

lemma measurable_dilAvgL (k : ℝ → ℝ) (hk : Continuous k) (w : ℝ) (hw1 : 1 < w) :
    Measurable (dilAvgL k w) := by
  have hfun : dilAvgL k w = fun x => ∫ u in Ioc (1 : ℝ) w, psiL (x * u) * k u := by
    funext x
    unfold dilAvgL
    rw [intervalIntegral.integral_of_le hw1.le]
  rw [hfun]
  have hm : Measurable (Function.uncurry fun (x u : ℝ) => psiL (x * u) * k u) :=
    (measurable_psiL.comp (measurable_fst.mul measurable_snd)).mul (hk.measurable.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc (1 : ℝ) w))).measurable

lemma abs_dilAvgL_le (k : ℝ → ℝ) (w : ℝ) (hw1 : 1 < w) (hw2 : w < 2) {Kb : ℝ}
    (hKb : ∀ u ∈ Icc (1 : ℝ) w, |k u| ≤ Kb) (hKb0 : 0 ≤ Kb) {x : ℝ} (hx : 1 ≤ x) :
    |dilAvgL k w x| ≤ 4 * Kb * x ^ 2 := by
  unfold dilAvgL
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := w)
    (f := fun u => psiL (x * u) * k u) (C := 4 * Kb * x ^ 2) (fun u hu => by
      rw [Set.uIoc_of_le hw1.le] at hu
      have hu1 : (1 : ℝ) ≤ u := hu.1.le
      have hxu : (0 : ℝ) ≤ x * u := by positivity
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |psiL (x * u)| ≤ (x * u) ^ 2 := abs_psiL_le hxu
      have h2 : (x * u) ^ 2 ≤ 4 * x ^ 2 := by
        have hu2' : u ≤ 2 := by linarith [hu.2]
        have hu4 : u ^ 2 ≤ 4 := by nlinarith
        calc (x * u) ^ 2 = x ^ 2 * u ^ 2 := by ring
          _ ≤ x ^ 2 * 4 := mul_le_mul_of_nonneg_left hu4 (sq_nonneg x)
          _ = 4 * x ^ 2 := by ring
      calc |psiL (x * u)| * |k u| ≤ (4 * x ^ 2) * Kb :=
            mul_le_mul (h1.trans h2) (hKb u ⟨hu1, hu.2⟩) (abs_nonneg _) (by positivity)
        _ = 4 * Kb * x ^ 2 := by ring)
  rw [Real.norm_eq_abs] at h
  have hw : |w - 1| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  calc |∫ u in (1 : ℝ)..w, psiL (x * u) * k u| ≤ 4 * Kb * x ^ 2 * |w - 1| := h
    _ ≤ 4 * Kb * x ^ 2 * 1 := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = 4 * Kb * x ^ 2 := mul_one _

/-- **The transform of a dilation average of `ψ(·, χ₋₄)`.** For a continuous weight `k`, `1 < w < 2`, `Re s > 3`:
`∫₁^∞ x^(−s−1) (∫₁^w ψ(x u, χ₋₄) k(u) du) dx = K(s) ∫₁^∞ v^(−s−1) ψ(v, χ₋₄) dv`, `K(s) = ∫₁^w k(u) u^s du`.
Proof path: Fubini over `x > 1`, `1 < u ≤ w`, and `dilate_transform_L` for each `u`; the twisted half of the relation of
the `ℚ(i)` far pairing's reader. -/
theorem transform_dilAvgL (k : ℝ → ℝ) (hk : Continuous k) (w : ℝ) (hw1 : 1 < w) (hw2 : w < 2) {s : ℂ}
    (hs : 3 < s.re) :
    ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-(s + 1)) * ((dilAvgL k w x : ℝ) : ℂ)
      = (∫ u in (1 : ℝ)..w, ((k u : ℝ) : ℂ) * (u : ℂ) ^ s) * ∫ v in Ioi (1 : ℝ), gfunL s v := by
  obtain ⟨Kb, hKb0, hKb⟩ := exists_bound_kL k hk w
  set μ : Measure ℝ := volume.restrict (Ioi (1 : ℝ)) with hμ
  set ν : Measure ℝ := volume.restrict (Ioc (1 : ℝ) w) with hν
  have hfinν : IsFiniteMeasure ν := ⟨by rw [hν, Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  set T0 : ℂ := ∫ v in Ioi (1 : ℝ), gfunL s v with hT0
  let F : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) ^ (-(s + 1)) * ((psiL (p.1 * p.2) * k p.2 : ℝ) : ℂ)
  have hFm : Measurable F :=
    ((Complex.measurable_ofReal.comp measurable_fst).pow_const _).mul
      (Complex.measurable_ofReal.comp
        ((measurable_psiL.comp (measurable_fst.mul measurable_snd)).mul (hk.measurable.comp measurable_snd)))
  have hre : (-(s + 1)).re = -s.re - 1 := by simp; ring
  have hint : Integrable F (μ.prod ν) := by
    have hG : Integrable (fun p : ℝ × ℝ => p.1 ^ (1 - s.re) * (4 * Kb)) (μ.prod ν) :=
      Integrable.mul_prod (f := fun x : ℝ => x ^ (1 - s.re)) (g := fun _ : ℝ => 4 * Kb)
        (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos) (integrable_const _)
    refine Integrable.mono' hG hFm.aestronglyMeasurable ?_
    rw [hμ, hν, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
    have hp1 : (1 : ℝ) < p.1 := hp.1
    have hp2 : p.2 ∈ Ioc (1 : ℝ) w := hp.2
    have hx0 : (0 : ℝ) < p.1 := lt_trans one_pos hp1
    have hxu : (0 : ℝ) ≤ p.1 * p.2 := mul_nonneg hx0.le (by linarith [hp2.1])
    have h1 : |psiL (p.1 * p.2)| ≤ 4 * p.1 ^ 2 := by
      have hu4 : p.2 ^ 2 ≤ 4 := by nlinarith [hp2.1, hp2.2]
      calc |psiL (p.1 * p.2)| ≤ (p.1 * p.2) ^ 2 := abs_psiL_le hxu
        _ = p.1 ^ 2 * p.2 ^ 2 := by ring
        _ ≤ p.1 ^ 2 * 4 := mul_le_mul_of_nonneg_left hu4 (sq_nonneg _)
        _ = 4 * p.1 ^ 2 := by ring
    have hpw : p.1 ^ (1 - s.re) = p.1 ^ (-s.re - 1) * p.1 ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
      congr 1
      push_cast
      ring
    simp only [F]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs, abs_mul, hre]
    calc p.1 ^ (-s.re - 1) * (|psiL (p.1 * p.2)| * |k p.2|)
        ≤ p.1 ^ (-s.re - 1) * (4 * p.1 ^ 2 * Kb) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 (hKb p.2 ⟨hp2.1.le, hp2.2⟩) (abs_nonneg _) (by positivity))
            (Real.rpow_pos_of_pos hx0 _).le
      _ = p.1 ^ (1 - s.re) * (4 * Kb) := by rw [hpw]; ring
  have hinner : ∀ x : ℝ, 1 < x →
      ∫ u, F (x, u) ∂ν = (x : ℂ) ^ (-(s + 1)) * ((dilAvgL k w x : ℝ) : ℂ) := by
    intro x _
    simp only [F]
    rw [integral_const_mul, integral_complex_ofReal]
    congr 2
    unfold dilAvgL
    rw [intervalIntegral.integral_of_le hw1.le]
  have houter : ∀ u : ℝ, u ∈ Ioc (1 : ℝ) w →
      ∫ x, F (x, u) ∂μ = ((k u : ℝ) : ℂ) * ((u : ℂ) ^ s * T0) := by
    intro u hu
    have hpt : ∀ x : ℝ, F (x, u) = ((k u : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1)) * ((psiL (x * u) : ℝ) : ℂ)) := by
      intro x
      simp only [F]
      push_cast
      ring
    simp only [hpt]
    rw [integral_const_mul]
    congr 1
    exact dilate_transform_L hu.1 (lt_of_le_of_lt hu.2 hw2) hs
  have hL : ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-(s + 1)) * ((dilAvgL k w x : ℝ) : ℂ) = ∫ x, (∫ u, F (x, u) ∂ν) ∂μ :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => (hinner x hx).symm)
  have hswap : ∫ x, (∫ u, F (x, u) ∂ν) ∂μ = ∫ u, (∫ x, F (x, u) ∂μ) ∂ν :=
    integral_integral_swap (f := fun x u => F (x, u)) hint
  have hR : ∫ u, (∫ x, F (x, u) ∂μ) ∂ν = ∫ u, ((k u : ℝ) : ℂ) * ((u : ℂ) ^ s * T0) ∂ν :=
    setIntegral_congr_fun measurableSet_Ioc (fun u hu => houter u hu)
  have hKs : (∫ u in (1 : ℝ)..w, ((k u : ℝ) : ℂ) * (u : ℂ) ^ s) = ∫ u, ((k u : ℝ) : ℂ) * (u : ℂ) ^ s ∂ν := by
    rw [intervalIntegral.integral_of_le hw1.le]
  have hsplit : ∫ u, ((k u : ℝ) : ℂ) * ((u : ℂ) ^ s * T0) ∂ν = (∫ u, ((k u : ℝ) : ℂ) * (u : ℂ) ^ s ∂ν) * T0 := by
    rw [← integral_mul_const]
    congr 1
    funext u
    ring
  rw [hL, hswap, hR, hsplit, hKs]

end RH.QiCriterion

#print axioms RH.QiCriterion.LFunction_chiL_eq
#print axioms RH.QiCriterion.LFunction_chiL_ne_zero_of_real
#print axioms RH.QiCriterion.transform_psiL
#print axioms RH.QiCriterion.dilate_transform_L
#print axioms RH.QiCriterion.transform_dilAvgL
