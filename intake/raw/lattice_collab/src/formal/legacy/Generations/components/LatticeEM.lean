import Mathlib

/-!
# The lattice pins ζ in the strip (Euler–Maclaurin, first order)

For every `N ≥ 1` and every `s` with `Re s > 0`, `s ≠ 1`:

`ζ(s) = Σ_{n=1}^N n^{-s} + N^{1-s}/(s - 1) + Σ_{m ≥ N} stepMiss m s`,

where `stepMiss m s = (m+1)^{-s} - ∫_m^{m+1} x^{-s} dx` is one unit step of the lattice ℤ against the continuum,
and `‖stepMiss m s‖ ≤ ‖s‖ m^{-Re s - 1}` (`unit_step_le`, Shells). So inside the critical strip ζ is its lattice
partial sum plus the continuum correction `N^{1-s}/(s-1)`, up to a remainder pinned by the lattice:
`‖remainder‖ ≤ ‖s‖ Σ_{m ≥ N} m^{-Re s - 1}`.

* `stepMiss_closed`: the closed form of one step (`s ≠ 1`).
* `latticeSum_telescope`: the finite identity `S_M = S_N + (M^{1-s} - N^{1-s})/(1-s) + Σ_{N ≤ m < M} stepMiss m s`.
* `zeta_lattice_of_one_lt`: the identity for `Re s > 1` (let `M → ∞`).
* **`zeta_lattice`**: the identity on `Re s > 0`, `s ≠ 1` (identity theorem on the connected set `Re s > 0, s ≠ 1`).
* **`norm_zeta_lattice_remainder_le`**: the pinning bound.
-/

open Complex Real Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Generations

/-- The lattice partial sum `S_N(s) = Σ_{n=1}^N n^{-s}`. -/
noncomputable def latticeSum (N : ℕ) (s : ℂ) : ℂ := ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)

/-- One unit step of the lattice against the continuum. -/
noncomputable def stepMiss (m : ℕ) (s : ℂ) : ℂ :=
  ((m + 1 : ℕ) : ℂ) ^ (-s) - ∫ x in (m : ℝ)..(m + 1 : ℕ), (x : ℂ) ^ (-s)

lemma stepMiss_closed {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : s ≠ 1) :
    stepMiss m s = ((m + 1 : ℕ) : ℂ) ^ (-s) - (((m + 1 : ℕ) : ℂ) ^ (1 - s) - (m : ℂ) ^ (1 - s)) / (1 - s) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 : (0 : ℝ) ∉ [[(m : ℝ), ((m + 1 : ℕ) : ℝ)]] := by
    rw [uIcc_of_le (by push_cast; linarith)]
    intro h; linarith [h.1]
  have hr : -s ≠ -1 := by intro h; apply hs; linear_combination -h
  rw [stepMiss, integral_cpow (Or.inr ⟨hr, h0⟩)]
  have e : -s + 1 = 1 - s := by ring
  rw [e]
  push_cast
  ring

lemma norm_stepMiss_le {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 0 < s.re) :
    ‖stepMiss m s‖ ≤ ‖s‖ * (m : ℝ) ^ (-s.re - 1) := unit_step_le hm hs

/-- **The finite lattice identity.** -/
theorem latticeSum_telescope {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) {s : ℂ} (hs : s ≠ 1) :
    latticeSum M s = latticeSum N s + ((M : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s)
      + ∑ m ∈ Finset.Ico N M, stepMiss m s := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    have hM : 1 ≤ M := le_trans hN hNM
    rw [latticeSum, Finset.sum_Icc_succ_top (by omega), ← latticeSum, ih,
      Finset.sum_Ico_succ_top hNM, stepMiss_closed hM hs]
    have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
    push_cast
    field_simp
    ring

lemma summable_shift_rpow (N : ℕ) {a : ℝ} (ha : 1 < a) :
    Summable (fun m : ℕ => ((m + N : ℕ) : ℝ) ^ (-a)) := by
  have h := Real.summable_nat_rpow.mpr (show -a < -1 by linarith)
  exact (summable_nat_add_iff N).mpr h |>.congr (fun m => by push_cast; ring_nf)

lemma norm_stepMiss_shift_le {N : ℕ} (hN : 1 ≤ N) (m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖stepMiss (m + N) s‖ ≤ ‖s‖ * ((m + N : ℕ) : ℝ) ^ (-(s.re + 1)) := by
  have := norm_stepMiss_le (m := m + N) (by omega) hs
  rwa [show -s.re - 1 = -(s.re + 1) by ring] at this

lemma summable_stepMiss {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun m : ℕ => stepMiss (m + N) s) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ => ‖s‖ * ((m + N : ℕ) : ℝ) ^ (-(s.re + 1))) ?_ ?_
  · exact (summable_shift_rpow N (by linarith)).mul_left _
  · exact fun m => norm_stepMiss_shift_le hN m hs

/-- The lattice remainder `Σ_{m ≥ N} stepMiss m s`. -/
noncomputable def latticeRem (N : ℕ) (s : ℂ) : ℂ := ∑' m : ℕ, stepMiss (m + N) s

/-- **The pinning bound.** -/
theorem norm_zeta_lattice_remainder_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    ‖latticeRem N s‖ ≤ ‖s‖ * ∑' m : ℕ, ((m + N : ℕ) : ℝ) ^ (-(s.re + 1)) := by
  rw [latticeRem, ← tsum_mul_left]
  exact tsum_of_norm_bounded ((summable_shift_rpow N (by linarith)).mul_left _).hasSum
    (fun m => norm_stepMiss_shift_le hN m hs)

/-- The lattice representation, for `Re s > 1`. -/
theorem zeta_lattice_of_one_lt {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = latticeSum N s + (N : ℂ) ^ (1 - s) / (s - 1) + latticeRem N s := by
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hspos : 0 < s.re := by linarith
  -- the partial sums tend to ζ(s)
  have hζ : Tendsto (fun M : ℕ => latticeSum M s) atTop (𝓝 (riemannZeta s)) := by
    have hsum : HasSum (fun n : ℕ => 1 / (n : ℂ) ^ s) (riemannZeta s) := by
      rw [zeta_eq_tsum_one_div_nat_cpow hs]
      exact (Complex.summable_one_div_nat_cpow.mpr hs).hasSum
    have ht := hsum.tendsto_sum_nat
    have heq : ∀ M : ℕ, ∑ i ∈ Finset.range (M + 1), 1 / (i : ℂ) ^ s = latticeSum M s := by
      intro M
      rw [latticeSum, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp only [Nat.cast_zero, Complex.zero_cpow hs0, div_zero, zero_add]
      refine Finset.sum_congr (by ext n; simp [Finset.mem_Ico, Finset.mem_Icc]) (fun n _ => ?_)
      rw [Complex.cpow_neg, one_div]
    have := ht.comp (tendsto_add_atTop_nat 1)
    refine this.congr (fun M => ?_)
    simp only [Function.comp_apply]
    exact heq M
  -- `M^{1-s} → 0`
  have hpow : Tendsto (fun M : ℕ => (M : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre : (1 - s).re < 0 := by simp; linarith
    have hev : (fun M : ℕ => ‖(M : ℂ) ^ (1 - s)‖) =ᶠ[atTop] fun M : ℕ => (M : ℝ) ^ (1 - s).re := by
      filter_upwards [eventually_gt_atTop 0] with M hM
      rw [show (M : ℂ) = ((M : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hM)]
    rw [tendsto_congr' hev]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - s).re)).comp tendsto_natCast_atTop_atTop
      |>.congr (fun M => by simp only [Function.comp_apply, neg_neg])
  -- the finite stepMiss sums tend to the remainder
  have hrem : Tendsto (fun M : ℕ => ∑ m ∈ Finset.Ico N M, stepMiss m s) atTop (𝓝 (latticeRem N s)) := by
    have ht := (summable_stepMiss hN hspos).hasSum.tendsto_sum_nat
    have := ht.comp (tendsto_sub_atTop_nat N)
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    simp only [Function.comp_apply]
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl (fun m _ => by rw [add_comm])
  -- pass to the limit in the finite identity
  have hlim : Tendsto (fun M : ℕ => latticeSum N s + ((M : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s)
      + ∑ m ∈ Finset.Ico N M, stepMiss m s) atTop
      (𝓝 (latticeSum N s + ((0 : ℂ) - (N : ℂ) ^ (1 - s)) / (1 - s) + latticeRem N s)) :=
    ((tendsto_const_nhds.add ((hpow.sub tendsto_const_nhds).div_const _)).add hrem)
  have hfin : (fun M : ℕ => latticeSum M s) =ᶠ[atTop] fun M : ℕ => latticeSum N s
      + ((M : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) + ∑ m ∈ Finset.Ico N M, stepMiss m s := by
    filter_upwards [eventually_ge_atTop N] with M hM
    exact latticeSum_telescope hN hM hs1
  have huniq := tendsto_nhds_unique (hζ.congr' hfin) hlim
  rw [huniq]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp
  ring

/-! ### Analytic continuation -/

lemma lem_preconnected : IsPreconnected {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  have hA : IsPreconnected {s : ℂ | 0 < s.re ∧ 0 < s.im} :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hB : IsPreconnected {s : ℂ | 0 < s.re ∧ s.im < 0} :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hC : IsPreconnected {s : ℂ | 1 < s.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hD : IsPreconnected {s : ℂ | 0 < s.re ∧ s.re < 1} :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hAC := hA.union (2 + I) (by simp) (by simp) hC
  have hACB := hAC.union (2 - I) (by right; simp) (by simp) hB
  have hACBD := hACB.union (1 / 2 + I) (by left; left; simp) (by simp; norm_num) hD
  convert hACBD using 1
  ext s
  simp only [Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨h0, h1⟩
    rcases lt_trichotomy s.im 0 with hi | hi | hi
    · left; right; exact ⟨h0, hi⟩
    · rcases lt_trichotomy s.re 1 with hr | hr | hr
      · right; exact ⟨h0, hr⟩
      · exfalso; apply h1; apply Complex.ext <;> simp [hr, hi]
      · left; left; right; exact hr
    · left; left; left; exact ⟨h0, hi⟩
  · rintro (((⟨h0, hi⟩ | hr) | ⟨h0, hi⟩) | ⟨h0, hr⟩)
    · exact ⟨h0, fun h => by rw [h] at hi; simp at hi⟩
    · exact ⟨by linarith, fun h => by rw [h] at hr; simp at hr⟩
    · exact ⟨h0, fun h => by rw [h] at hi; simp at hi⟩
    · exact ⟨h0, fun h => by rw [h] at hr; simp at hr⟩

lemma differentiableAt_stepMiss {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun z => stepMiss m z) s := by
  have hev : (fun z => stepMiss m z) =ᶠ[𝓝 s] fun z => ((m + 1 : ℕ) : ℂ) ^ (-z)
      - (((m + 1 : ℕ) : ℂ) ^ (1 - z) - (m : ℂ) ^ (1 - z)) / (1 - z) := by
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    exact stepMiss_closed hm hz
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have d1 : DifferentiableAt ℂ (fun z : ℂ => ((m + 1 : ℕ) : ℂ) ^ (-z)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hm1)
  have d2 : DifferentiableAt ℂ (fun z : ℂ => ((m + 1 : ℕ) : ℂ) ^ (1 - z)) s :=
    (differentiableAt_const _).sub differentiableAt_id |>.const_cpow (Or.inl hm1)
  have d3 : DifferentiableAt ℂ (fun z : ℂ => (m : ℂ) ^ (1 - z)) s :=
    (differentiableAt_const _).sub differentiableAt_id |>.const_cpow (Or.inl hm0)
  exact d1.sub ((d2.sub d3).div ((differentiableAt_const _).sub differentiableAt_id) h1s)

lemma differentiableAt_latticeRem {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (latticeRem N) s := by
  set δ : ℝ := s.re / 2 with hδ
  set R : ℝ := ‖s‖ + 1 with hR
  set V : Set ℂ := {z : ℂ | δ < z.re ∧ ‖z‖ < R ∧ z ≠ 1} with hV
  have hVopen : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_norm continuous_const).inter isOpen_ne)
  have hsV : s ∈ V := ⟨by rw [hδ]; linarith, by rw [hR]; linarith, hs1⟩
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hdiff : DifferentiableOn ℂ (fun z => ∑' m : ℕ, stepMiss (m + N) z) V := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun m : ℕ => R * ((m + N : ℕ) : ℝ) ^ (-(δ + 1)))
      ((summable_shift_rpow N (by linarith)).mul_left _)
      (fun m => fun z hz => (differentiableAt_stepMiss (by omega) hz.2.2).differentiableWithinAt)
      hVopen (fun m z hz => ?_)
    have hz0 : 0 < z.re := by linarith [hz.1]
    refine (norm_stepMiss_shift_le hN m hz0).trans ?_
    have hbase : (1 : ℝ) ≤ ((m + N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + N by omega)
    have hexp : (-(z.re + 1)) ≤ (-(δ + 1)) := by linarith [hz.1]
    exact mul_le_mul hz.2.1.le (Real.rpow_le_rpow_of_exponent_le hbase hexp) (by positivity)
      (by linarith [norm_nonneg s])
  exact (hdiff s hsV).differentiableAt (hVopen.mem_nhds hsV)

/-- **The lattice pins ζ in the strip.** For `N ≥ 1`, `Re s > 0`, `s ≠ 1`:
`ζ(s) = Σ_{n ≤ N} n^{-s} + N^{1-s}/(s-1) + Σ_{m ≥ N} stepMiss m s`. -/
theorem zeta_lattice {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = latticeSum N s + (N : ℂ) ^ (1 - s) / (s - 1) + latticeRem N s := by
  set U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1} with hU
  have hUopen : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hF : DifferentiableOn ℂ (fun z => latticeSum N z + (N : ℂ) ^ (1 - z) / (z - 1) + latticeRem N z) U := by
    intro z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2
    have d1 : DifferentiableAt ℂ (fun z => latticeSum N z) z := by
      unfold latticeSum
      refine DifferentiableAt.fun_sum (fun n hn => ?_)
      have hn0 : (n : ℂ) ≠ 0 := by
        have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show n ≠ 0 by omega)
      exact differentiableAt_id.neg.const_cpow (Or.inl hn0)
    have d2 : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ) ^ (1 - z) / (z - 1)) z :=
      (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hN0)).div
        (differentiableAt_id.sub (differentiableAt_const _)) hz1
    exact ((d1.add d2).add (differentiableAt_latticeRem hN hz.1 hz.2)).differentiableWithinAt
  have hZ : DifferentiableOn ℂ riemannZeta U := fun z hz =>
    (differentiableAt_riemannZeta hz.2).differentiableWithinAt
  have key : Set.EqOn riemannZeta
      (fun z => latticeSum N z + (N : ℂ) ^ (1 - z) / (z - 1) + latticeRem N z) U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (z₀ := 2)
      (hZ.analyticOnNhd hUopen) (hF.analyticOnNhd hUopen) lem_preconnected
      ⟨by simp, by norm_num⟩ ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by simp)] with z hz
    exact zeta_lattice_of_one_lt hN hz
  exact key ⟨hs0, hs1⟩

/-! ### A closed form for the pinning -/

lemma lem_step_rpow {n : ℝ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    (n + 1) ^ (-(σ + 1)) ≤ (n ^ (-σ) - (n + 1) ^ (-σ)) / σ := by
  have hn0 : 0 < n := by linarith
  have hd : ∀ x ∈ Set.Ioo n (n + 1), HasDerivAt (fun y : ℝ => y ^ (-σ)) (-σ * x ^ (-σ - 1)) x := by
    intro x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (show (0 : ℝ) < x by linarith [hx.1]).ne'))
  have hc : ContinuousOn (fun y : ℝ => y ^ (-σ)) (Set.Icc n (n + 1)) := by
    intro x hx
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (show (0 : ℝ) < x by linarith [hx.1]).ne')).continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ (-σ)) (fun x => -σ * x ^ (-σ - 1))
    (by linarith) hc hd
  have hξ0 : 0 < ξ := by linarith [hξ.1]
  simp only [add_sub_cancel_left, div_one] at hslope
  have hmono : (n + 1) ^ (-σ - 1) ≤ ξ ^ (-σ - 1) :=
    Real.rpow_le_rpow_of_nonpos hξ0 hξ.2.le (by linarith)
  rw [le_div_iff₀ hσ, show -(σ + 1) = -σ - 1 by ring]
  nlinarith

/-- `Σ_{m ≥ 0} (m + N)^{-(σ+1)} ≤ N^{-(σ+1)} + N^{-σ}/σ`. -/
theorem tsum_shift_rpow_le {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ) :
    ∑' m : ℕ, ((m + N : ℕ) : ℝ) ^ (-(σ + 1)) ≤ (N : ℝ) ^ (-(σ + 1)) + (N : ℝ) ^ (-σ) / σ := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hinv : ∀ K : ℕ, ∑ m ∈ Finset.range (K + 1), ((m + N : ℕ) : ℝ) ^ (-(σ + 1))
      + ((K + N : ℕ) : ℝ) ^ (-σ) / σ ≤ (N : ℝ) ^ (-(σ + 1)) + (N : ℝ) ^ (-σ) / σ := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hstep := lem_step_rpow (n := ((K + N : ℕ) : ℝ)) (by exact_mod_cast (show 1 ≤ K + N by omega)) hσ
      have e : (((K + 1 + N : ℕ) : ℝ)) = ((K + N : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [e]
      have : ((K + N : ℕ) : ℝ) + 1 = (((K + 1 + N : ℕ) : ℝ)) := e.symm
      have hdiv : (((K + N : ℕ) : ℝ) ^ (-σ) - (((K + N : ℕ) : ℝ) + 1) ^ (-σ)) / σ
          = ((K + N : ℕ) : ℝ) ^ (-σ) / σ - (((K + N : ℕ) : ℝ) + 1) ^ (-σ) / σ := by ring
      linarith
  have hsum := summable_shift_rpow N (a := σ + 1) (by linarith)
  refine hsum.tsum_le_of_sum_range_le (fun K => ?_)
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp; positivity
  · obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have := hinv K'
    have hnn : 0 ≤ ((K' + N : ℕ) : ℝ) ^ (-σ) / σ := by positivity
    linarith

/-- **The lattice pins ζ, with a closed bound:**
`‖ζ(s) - Σ_{n ≤ N} n^{-s} - N^{1-s}/(s-1)‖ ≤ ‖s‖ (N^{-σ-1} + N^{-σ}/σ)` for `σ = Re s > 0`, `s ≠ 1`. -/
theorem norm_zeta_sub_lattice_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - latticeSum N s - (N : ℂ) ^ (1 - s) / (s - 1)‖
      ≤ ‖s‖ * ((N : ℝ) ^ (-(s.re + 1)) + (N : ℝ) ^ (-s.re) / s.re) := by
  rw [zeta_lattice hN hs0 hs1, show latticeSum N s + (N : ℂ) ^ (1 - s) / (s - 1) + latticeRem N s
      - latticeSum N s - (N : ℂ) ^ (1 - s) / (s - 1) = latticeRem N s by ring]
  exact (norm_zeta_lattice_remainder_le hN hs0).trans
    (mul_le_mul_of_nonneg_left (tsum_shift_rpow_le hN hs0) (norm_nonneg _))

end Generations
