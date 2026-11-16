-- VENDORED from intake/raw/plans_2026-11-14/photon_pole/PhotonPole.lean@b57a7914 (whole file, sealed as it is; source sha256 fca2915eda4f05a8ebf9805bb86eee753eee5a1496e3b88892d8e0332c822163): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own. The photon line of a Hecke tower carries the pole of the Weil form: the height Gram of the all-ones
-- vector with a window's coefficients at weight `n^{-3/2}` is the square of a functional that tends, after scaling, to
-- `ζ(2)` times the sealed pole moment.
import Mathlib
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_HeckeTower
import Definitions.Def_RH_Thesis_HeightGram
import Theorems.Thm_RH_Thesis_DeBruijnBudget_heightGram_photon_sq

set_option autoImplicit false
noncomputable section

namespace RH.PhotonPole

open MeasureTheory Filter Topology

/-! ### Riemann sums over the multiples of a step -/

/-- The Riemann sum of `ψ` over the multiples of the step `δ`: `δ Σ_m ψ(m δ)`. -/
def riemannSum (ψ : ℝ → ℝ) (δ : ℝ) : ℝ := δ * ∑' m : ℕ, ψ (m * δ)

variable {ψ : ℝ → ℝ} {b : ℝ}

/-- For `ψ` vanishing at `0` and from `b` on, the Riemann sum is a finite sum.
Proof path: the finite form of the sums in the photon functional. -/
lemma riemannSum_eq_sum (h0 : ψ 0 = 0) (hb : ∀ t, b ≤ t → ψ t = 0) {δ : ℝ} {K : ℕ}
    (hK : ∀ m : ℕ, K < m → b ≤ m * δ) :
    riemannSum ψ δ = δ * ∑ m ∈ Finset.Ioc 0 K, ψ (m * δ) := by
  unfold riemannSum
  rw [tsum_eq_sum (s := Finset.Ioc 0 K)]
  intro m hm
  simp only [Finset.mem_Ioc, not_and, not_le] at hm
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simpa using h0
  · exact hb _ (hK m (hm hpos))

/-- The Riemann sums of a continuous function supported in `[0, b]` are bounded uniformly in the step.
Proof path: the domination in the limit of the photon functional. -/
lemma riemannSum_bounded (hc : Continuous ψ) (h0 : ∀ t, t ≤ 0 → ψ t = 0) (hbpos : 0 < b)
    (hb : ∀ t, b ≤ t → ψ t = 0) : ∃ C, ∀ δ, 0 < δ → |riemannSum ψ δ| ≤ C := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Set.Icc 0 b))
  have hBall : ∀ t, |ψ t| ≤ max B 0 := by
    intro t
    by_cases ht : t ∈ Set.Icc 0 b
    · exact (hB t ht).trans (le_max_left _ _)
    · have : ψ t = 0 := by
        simp only [Set.mem_Icc, not_and_or, not_le] at ht
        rcases ht with ht | ht
        · exact h0 t ht.le
        · exact hb t ht.le
      simp [this]
  refine ⟨b * max B 0, fun δ hδ => ?_⟩
  have hK : ∀ m : ℕ, ⌊b / δ⌋₊ < m → b ≤ m * δ := by
    intro m hm
    have h1 : b / δ < m := by
      have := Nat.lt_floor_add_one (b / δ)
      have h2 : ((⌊b / δ⌋₊ : ℝ) + 1) ≤ m := by exact_mod_cast hm
      linarith
    exact ((div_lt_iff₀ hδ).mp h1).le
  rw [riemannSum_eq_sum (h0 0 le_rfl) hb hK, abs_mul, abs_of_pos hδ]
  have hsum : |∑ m ∈ Finset.Ioc 0 ⌊b / δ⌋₊, ψ (m * δ)| ≤ ⌊b / δ⌋₊ * max B 0 := by
    calc |∑ m ∈ Finset.Ioc 0 ⌊b / δ⌋₊, ψ (m * δ)| ≤ ∑ m ∈ Finset.Ioc 0 ⌊b / δ⌋₊, |ψ (m * δ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.Ioc 0 ⌊b / δ⌋₊, max B 0 := Finset.sum_le_sum fun m _ => hBall _
      _ = ⌊b / δ⌋₊ * max B 0 := by simp
  have hfl : (⌊b / δ⌋₊ : ℝ) ≤ b / δ := Nat.floor_le (div_nonneg hbpos.le hδ.le)
  have hM : 0 ≤ max B 0 := le_max_right _ _
  calc δ * |∑ m ∈ Finset.Ioc 0 ⌊b / δ⌋₊, ψ (m * δ)| ≤ δ * (⌊b / δ⌋₊ * max B 0) := by gcongr
    _ ≤ δ * (b / δ * max B 0) := by gcongr
    _ = b * max B 0 := by field_simp

/-- **Riemann sums converge.** For `ψ` continuous and supported in `[0, b]`, `δ Σ_m ψ(m δ) → ∫₀^∞ ψ` as the step `δ → 0⁺`.
Proof path: each dilation of the photon functional is such a sum, with step `d / X`. -/
lemma tendsto_riemannSum (hc : Continuous ψ) (h0 : ∀ t, t ≤ 0 → ψ t = 0) (hbpos : 0 < b)
    (hb : ∀ t, b ≤ t → ψ t = 0) :
    Tendsto (riemannSum ψ) (𝓝[>] 0) (𝓝 (∫ t in Set.Ioi 0, ψ t)) := by
  have hcs : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := b)) fun x hx => ?_
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · exact h0 x hx.le
    · exact hb x hx.le
  have huc : UniformContinuous ψ := hcs.uniformContinuous_of_continuous hc
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε' : 0 < ε / (2 * (b + 1)) := by positivity
  obtain ⟨η, hη, hηψ⟩ := Metric.uniformContinuous_iff.mp huc (ε / (2 * (b + 1))) hε'
  refine ⟨min η 1, lt_min hη one_pos, fun δ hδ hdist => ?_⟩
  have hδpos : 0 < δ := hδ
  rw [Real.dist_eq, sub_zero, abs_of_pos hδpos] at hdist
  have hδη : δ < η := lt_of_lt_of_le hdist (min_le_left _ _)
  have hδ1 : δ < 1 := lt_of_lt_of_le hdist (min_le_right _ _)
  set K : ℕ := ⌈b / δ⌉₊ with hKdef
  have hKb : b ≤ K * δ := (div_le_iff₀ hδpos).mp (Nat.le_ceil (b / δ))
  have hKlt : (K : ℝ) * δ < b + 1 := by
    have h1 : (K : ℝ) < b / δ + 1 := Nat.ceil_lt_add_one (div_nonneg hbpos.le hδpos.le)
    calc (K:ℝ) * δ < (b / δ + 1) * δ := by gcongr
      _ = b + δ := by field_simp
      _ < b + 1 := by linarith
  have hR : riemannSum ψ δ = ∑ m ∈ Finset.range K, δ * ψ (m * δ) := by
    have hK' : ∀ m : ℕ, K < m → b ≤ m * δ := fun m hm => by
      have : (K : ℝ) ≤ m := by exact_mod_cast hm.le
      calc b ≤ K * δ := hKb
        _ ≤ m * δ := by gcongr
    have hins : Finset.range (K + 1) = insert 0 (Finset.Ioc 0 K) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
    have h1 : ∑ m ∈ Finset.Ioc 0 K, ψ (m * δ) = ∑ m ∈ Finset.range (K + 1), ψ (m * δ) := by
      rw [hins, Finset.sum_insert (by simp)]
      simp [h0 0 le_rfl]
    rw [riemannSum_eq_sum (h0 0 le_rfl) hb hK', h1, Finset.sum_range_succ, hb _ hKb, add_zero, Finset.mul_sum]
  have hI : ∫ t in Set.Ioi 0, ψ t = ∑ m ∈ Finset.range K, ∫ t in (m:ℝ) * δ..((m + 1 : ℕ) : ℝ) * δ, ψ t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun m : ℕ => (m:ℝ) * δ)
      (fun k _ => hc.intervalIntegrable _ _)]
    simp only [Nat.cast_zero, zero_mul]
    rw [intervalIntegral.integral_of_le (by positivity)]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      (fun x hx => hb x ?_)
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at hx
    exact hKb.trans (hx.2 hx.1).le
  rw [Real.dist_eq, hR, hI, ← Finset.sum_sub_distrib]
  have hterm : ∀ m ∈ Finset.range K,
      |δ * ψ (m * δ) - ∫ t in (m:ℝ) * δ..((m + 1 : ℕ) : ℝ) * δ, ψ t| ≤ ε / (2 * (b + 1)) * δ := by
    intro m _
    have hle : (m:ℝ) * δ ≤ ((m + 1 : ℕ) : ℝ) * δ := by push_cast; nlinarith
    have hlen : ((m + 1 : ℕ) : ℝ) * δ - (m:ℝ) * δ = δ := by push_cast; ring
    have heq : δ * ψ (m * δ) - ∫ t in (m:ℝ) * δ..((m + 1 : ℕ) : ℝ) * δ, ψ t
        = ∫ t in (m:ℝ) * δ..((m + 1 : ℕ) : ℝ) * δ, (ψ (m * δ) - ψ t) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
        intervalIntegral.integral_const, hlen, smul_eq_mul]
    rw [heq]
    have hb' := intervalIntegral.norm_integral_le_of_norm_le_const (a := (m:ℝ) * δ)
      (b := ((m + 1 : ℕ) : ℝ) * δ) (C := ε / (2 * (b + 1))) (f := fun t => ψ (m * δ) - ψ t) (fun x hx => by
        rw [Set.uIoc_of_le hle] at hx
        have hd : dist ((m:ℝ) * δ) x < η := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hx.1])]
          linarith [hx.2]
        have := hηψ hd
        rw [Real.dist_eq] at this
        exact this.le)
    rw [hlen, abs_of_pos hδpos] at hb'
    exact hb'
  calc |∑ m ∈ Finset.range K, (δ * ψ (m * δ) - ∫ t in (m:ℝ) * δ..((m + 1 : ℕ) : ℝ) * δ, ψ t)|
      ≤ ∑ m ∈ Finset.range K, |δ * ψ (m * δ) - ∫ t in (m:ℝ) * δ..((m + 1 : ℕ) : ℝ) * δ, ψ t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Finset.range K, ε / (2 * (b + 1)) * δ := Finset.sum_le_sum hterm
    _ = (K * δ) * (ε / (2 * (b + 1))) := by simp; ring
    _ < (b + 1) * (ε / (2 * (b + 1))) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-! ### The photon sum and its dilations -/

/-- `X⁻¹ Σ_n ψ(n / X) σ₁(n) / n`: the photon functional in the multiplicative variable. -/
def photonSum (ψ : ℝ → ℝ) (X : ℝ) : ℝ :=
  X⁻¹ * ∑' n : ℕ, ψ (n / X) * ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / n

/-- `σ₁(n) / n = Σ_{d e = n} 1 / d`.
Proof path: the photon's eigenvalue as a sum over dilations. -/
lemma sigma_div_eq (n : ℕ) :
    ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / n = ∑ x ∈ n.divisorsAntidiagonal, 1 / (x.1 : ℝ) := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum, Finset.sum_div,
    ← Nat.sum_divisorsAntidiagonal' (f := fun _ d => (d : ℝ) / n)]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : (x.1 : ℝ) ≠ 0 := by
    have : x.1 ≠ 0 := by rintro h; rw [h, zero_mul] at hmul; exact hne hmul.symm
    exact_mod_cast this
  have h2 : (x.2 : ℝ) ≠ 0 := by
    have : x.2 ≠ 0 := by rintro h; rw [h, mul_zero] at hmul; exact hne hmul.symm
    exact_mod_cast this
  rw [← hmul]; push_cast; field_simp

/-- **The dilation identity.** `X⁻¹ Σ_n ψ(n/X) σ₁(n)/n = Σ_d d⁻² · (Riemann sum of ψ with step d / X)`.
Proof path: the photon functional as a `ζ(2)`-weighted family of Riemann sums. -/
lemma photonSum_eq (h0 : ψ 0 = 0) (hb : ∀ t, b ≤ t → ψ t = 0) {X : ℝ} (hX : 0 < X) :
    photonSum ψ X = ∑' d : ℕ, 1 / (d : ℝ) ^ 2 * riemannSum ψ (d / X) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (b * X)
  have hbig : ∀ n : ℕ, K < n → b ≤ n / X := by
    intro n hn
    rw [le_div_iff₀ hX]
    exact hK.trans (by exact_mod_cast hn.le)
  set G : ℕ → ℕ → ℝ := fun d m => ψ ((d : ℝ) * m / X) / d with hG
  have hGzero : ∀ d m : ℕ, 0 < d → K < d * m → G d m = 0 := by
    intro d m _ hdm
    have : b ≤ ((d * m : ℕ) : ℝ) / X := hbig _ hdm
    rw [hG]; simp only
    rw [hb _ (by push_cast at this; exact this), zero_div]
  -- the left side
  have hL : ∑' n : ℕ, ψ (n / X) * ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / n
      = ∑ d ∈ Finset.Ioc 0 K, ∑ m ∈ Finset.Ioc 0 K, G d m := by
    rw [tsum_eq_sum (s := Finset.Ioc 0 K)]
    · have hterm : ∀ n ∈ Finset.Ioc 0 K, ψ (n / X) * ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / n
          = ∑ x ∈ Finset.Ioc 0 K ×ˢ Finset.Ioc 0 K with x.1 * x.2 = n, G x.1 x.2 := by
        intro n hn
        simp only [Finset.mem_Ioc] at hn
        rw [mul_div_assoc, sigma_div_eq n, Finset.mul_sum,
          ← Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn.1.ne' hn.2]
        refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
        rw [hG]; simp only
        rw [← hmul]; push_cast; ring
      rw [Finset.sum_congr rfl hterm]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm, Finset.sum_product]
      refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun m hm => ?_
      simp only [Finset.mem_Ioc] at hd hm
      rw [Finset.sum_ite_eq]
      split_ifs with hmem
      · rfl
      · simp only [Finset.mem_Ioc, not_and, not_le] at hmem
        exact (hGzero d m hd.1 (hmem (Nat.mul_pos hd.1 hm.1))).symm
    · intro n hn
      simp only [Finset.mem_Ioc, not_and, not_le] at hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [h0]
      · rw [hb _ (hbig n (hn hpos))]; simp
  -- the right side
  have hR : ∑' d : ℕ, 1 / (d : ℝ) ^ 2 * riemannSum ψ (d / X)
      = X⁻¹ * ∑ d ∈ Finset.Ioc 0 K, ∑ m ∈ Finset.Ioc 0 K, G d m := by
    rw [tsum_eq_sum (s := Finset.Ioc 0 K), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun d hd => ?_
      simp only [Finset.mem_Ioc] at hd
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.1.ne'
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.1
      have hKd : ∀ m : ℕ, K < m → b ≤ m * ((d : ℝ) / X) := by
        intro m hm
        have h1 : b ≤ (m : ℝ) / X := hbig m hm
        have h2 : (m : ℝ) / X ≤ m * ((d : ℝ) / X) := by
          rw [← mul_div_assoc]
          gcongr
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        exact h1.trans h2
      rw [riemannSum_eq_sum h0 hb hKd, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hG]; simp only
      have harg : (m : ℝ) * ((d : ℝ) / X) = (d : ℝ) * m / X := by ring
      rw [harg]
      field_simp
    · intro d hd
      simp only [Finset.mem_Ioc, not_and, not_le] at hd
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp
      · have hK0 : ∀ m : ℕ, 0 < m → b ≤ m * ((d : ℝ) / X) := by
          intro m hm
          have h1 : b ≤ (d : ℝ) / X := hbig d (hd hpos)
          have h2 : (d : ℝ) / X ≤ m * ((d : ℝ) / X) := by
            have : (1 : ℝ) ≤ m := by exact_mod_cast hm
            have hnn : 0 ≤ (d : ℝ) / X := by positivity
            nlinarith
          exact h1.trans h2
        rw [riemannSum_eq_sum (K := 0) h0 hb hK0]
        simp
  unfold photonSum
  rw [hL, hR]

/-- **The mean value of `σ₁(n)/n` against a test function.** For `ψ` continuous and supported in `[0, b]`,
`X⁻¹ Σ_n ψ(n/X) σ₁(n)/n → ζ(2) ∫₀^∞ ψ` as `X → ∞`, with `ζ(2) = π²/6`.
Proof path: the limit of the photon functional, before the change of variable to the window. -/
theorem tendsto_photonSum (hc : Continuous ψ) (h0 : ∀ t, t ≤ 0 → ψ t = 0) (hbpos : 0 < b)
    (hb : ∀ t, b ≤ t → ψ t = 0) :
    Tendsto (photonSum ψ) atTop (𝓝 (Real.pi ^ 2 / 6 * ∫ t in Set.Ioi 0, ψ t)) := by
  obtain ⟨C, hC⟩ := riemannSum_bounded hc h0 hbpos hb
  have hRS := tendsto_riemannSum hc h0 hbpos hb
  have hlim : Tendsto (fun X : ℝ => ∑' d : ℕ, 1 / (d : ℝ) ^ 2 * riemannSum ψ (d / X)) atTop
      (𝓝 (∑' d : ℕ, 1 / (d : ℝ) ^ 2 * ∫ t in Set.Ioi 0, ψ t)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun d : ℕ => 1 / (d : ℝ) ^ 2 * C) ?_ ?_ ?_
    · exact hasSum_zeta_two.summable.mul_right C
    · intro d
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · refine Tendsto.const_mul _ (hRS.comp ?_)
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
        filter_upwards [eventually_gt_atTop 0] with X hX
        exact div_pos (by exact_mod_cast hd) hX
    · filter_upwards [eventually_gt_atTop 0] with X hX d
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        gcongr
        exact hC _ (div_pos (by exact_mod_cast hd) hX)
  have hsum : ∑' d : ℕ, 1 / (d : ℝ) ^ 2 * ∫ t in Set.Ioi 0, ψ t
      = Real.pi ^ 2 / 6 * ∫ t in Set.Ioi 0, ψ t := by
    rw [tsum_mul_right, hasSum_zeta_two.tsum_eq]
  rw [← hsum]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  exact (photonSum_eq (h0 0 le_rfl) hb hX).symm

/-! ### From the multiplicative variable to the window -/

/-- The multiplicative form of a window `h`: `u ↦ u^{-1/2} h(−log u)` for `u > 0`, zero elsewhere. -/
def lift (h : ℝ → ℝ) (u : ℝ) : ℝ := if 0 < u then u ^ (-(1 / 2 : ℝ)) * h (-Real.log u) else 0

variable {h : ℝ → ℝ} {A : ℝ}

lemma lift_of_nonpos {u : ℝ} (hu : u ≤ 0) : lift h u = 0 := by simp [lift, not_lt.mpr hu]

lemma lift_of_ge (hA : ∀ w, A ≤ |w| → h w = 0) {u : ℝ} (hu : Real.exp A ≤ u) : lift h u = 0 := by
  have hpos : 0 < u := (Real.exp_pos A).trans_le hu
  have hlog : A ≤ Real.log u := (Real.le_log_iff_exp_le hpos).mpr hu
  simp only [lift, hpos, if_true]
  rw [hA (-Real.log u) (by rw [abs_neg]; exact hlog.trans (le_abs_self _)), mul_zero]

lemma lift_of_lt (hA : ∀ w, A ≤ |w| → h w = 0) {u : ℝ} (hu : u < Real.exp (-A)) : lift h u = 0 := by
  rcases le_or_gt u 0 with h0 | hpos
  · exact lift_of_nonpos h0
  · have hlog : Real.log u < -A := (Real.log_lt_iff_lt_exp hpos).mpr hu
    have hAw : A ≤ |-Real.log u| := by
      have : A < -Real.log u := by linarith
      exact this.le.trans (le_abs_self _)
    simp only [lift, hpos, if_true]
    rw [hA _ hAw, mul_zero]

/-- The multiplicative form of a continuous window supported in `[−A, A]` is continuous.
Proof path: the hypothesis of the Riemann-sum limit, for windows. -/
lemma continuous_lift (hc : Continuous h) (hA : ∀ w, A ≤ |w| → h w = 0) : Continuous (lift h) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rcases lt_or_ge 0 u₀ with hpos | hle
  · have hev : (fun u => u ^ (-(1 / 2 : ℝ)) * h (-Real.log u)) =ᶠ[𝓝 u₀] lift h := by
      filter_upwards [Ioi_mem_nhds hpos] with u hu
      simp [lift, Set.mem_Ioi.mp hu]
    refine ContinuousAt.congr ?_ hev
    have h2 : ContinuousAt (fun u => h (-Real.log u)) u₀ :=
      hc.continuousAt.comp (Real.continuousAt_log hpos.ne').neg
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hpos.ne')).mul h2
  · have hlt : u₀ < Real.exp (-A) := hle.trans_lt (Real.exp_pos _)
    have hev : (fun _ => (0 : ℝ)) =ᶠ[𝓝 u₀] lift h := by
      filter_upwards [Iio_mem_nhds hlt] with u hu
      exact (lift_of_lt hA hu).symm
    exact continuousAt_const.congr hev

/-- **The change of variable.** `∫₀^∞ u^{-1/2} h(−log u) du = ∫ h(w) e^{−w/2} dw`, the sealed pole moment.
Proof path: the limit of the photon functional is the pole functional of the Weil form. -/
lemma integral_lift (h : ℝ → ℝ) : ∫ u in Set.Ioi 0, lift h u = RH.Thesis.poleMoment h := by
  have himg : (fun w : ℝ => Real.exp (-w)) '' Set.univ = Set.Ioi 0 := by
    rw [Set.image_univ]
    ext y
    constructor
    · rintro ⟨w, rfl⟩; exact Real.exp_pos _
    · intro hy; exact ⟨-Real.log y, by simp [Real.exp_log hy]⟩
  have hderiv : ∀ w ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (fun w : ℝ => Real.exp (-w)) (-Real.exp (-w)) Set.univ w := by
    intro w _
    have h1 : HasDerivAt (fun w : ℝ => Real.exp (-w)) (Real.exp (-w) * -1) w :=
      (Real.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w)
    have h2 : HasDerivAt (fun w : ℝ => Real.exp (-w)) (-Real.exp (-w)) w := by
      convert h1 using 1; ring
    exact h2.hasDerivWithinAt
  have hinj : Set.InjOn (fun w : ℝ => Real.exp (-w)) Set.univ := by
    intro x _ y _ hxy
    simpa using hxy
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj, setIntegral_univ]
  unfold RH.Thesis.poleMoment
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [lift, Real.exp_pos, if_true, smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp, neg_neg]
  rw [← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
  rw [mul_comm]
  congr 2
  ring

/-- The photon functional of a window at scale `X`: `Σ_n h(log(X/n)) n^{-3/2} σ₁(n)`. -/
def photonFunctional (h : ℝ → ℝ) (X : ℝ) : ℝ :=
  ∑' n : ℕ, h (Real.log (X / n)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ)

/-- The photon sum of the multiplicative form is the scaled photon functional of the window.
Proof path: the dictionary between the two variables. -/
lemma photonSum_lift (h : ℝ → ℝ) {X : ℝ} (hX : 0 < X) :
    photonSum (lift h) X = X ^ (-(1 / 2 : ℝ)) * photonFunctional h X := by
  unfold photonSum photonFunctional
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lift]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hpos : 0 < (n : ℝ) / X := div_pos hn' hX
    have hlog : -Real.log ((n : ℝ) / X) = Real.log (X / n) := by rw [← Real.log_inv, inv_div]
    simp only [lift, hpos, if_true, hlog]
    have eX : X⁻¹ / X ^ (-(1 / 2 : ℝ)) = X ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_sub hX]; norm_num
    have en : (n : ℝ) ^ (-(1 / 2 : ℝ)) / n = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn']; norm_num
    have key : ∀ y t : ℝ, X⁻¹ * ((n : ℝ) ^ (-(1 / 2 : ℝ)) / X ^ (-(1 / 2 : ℝ)) * y * t / n)
        = X ^ (-(1 / 2 : ℝ)) * (y * (n : ℝ) ^ (-(3 / 2 : ℝ)) * t) := by
      intro y t
      calc X⁻¹ * ((n : ℝ) ^ (-(1 / 2 : ℝ)) / X ^ (-(1 / 2 : ℝ)) * y * t / n)
          = (X⁻¹ / X ^ (-(1 / 2 : ℝ))) * (y * ((n : ℝ) ^ (-(1 / 2 : ℝ)) / n) * t) := by ring
        _ = X ^ (-(1 / 2 : ℝ)) * (y * (n : ℝ) ^ (-(3 / 2 : ℝ)) * t) := by rw [eX, en]
    rw [Real.div_rpow hn'.le hX.le]
    exact key _ _

/-- **The photon functional tends to the pole moment.** For a continuous window `h` supported in `[−A, A]`,
`X^{-1/2} Σ_n h(log(X/n)) n^{-3/2} σ₁(n) → ζ(2) · ∫ h(w) e^{−w/2} dw` as `X → ∞`, with `ζ(2) = π²/6`.
Proof path: the photon line of a level, with the window laid across the Hecke indices at weight `n^{-3/2}`, carries the
pole functional of the Weil form. -/
theorem tendsto_photonFunctional (hc : Continuous h) (hA : ∀ w, A ≤ |w| → h w = 0) :
    Tendsto (fun X : ℝ => X ^ (-(1 / 2 : ℝ)) * photonFunctional h X) atTop
      (𝓝 (Real.pi ^ 2 / 6 * RH.Thesis.poleMoment h)) := by
  have key := tendsto_photonSum (ψ := lift h) (b := Real.exp A) (continuous_lift hc hA)
    (fun t ht => lift_of_nonpos ht) (Real.exp_pos A) (fun t ht => lift_of_ge hA ht)
  rw [integral_lift] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  exact photonSum_lift h hX

/-- **The square of the photon functional tends to the pole term.** `X⁻¹ Φ_X(h)² → ζ(2)² · poleMoment(h)²`; the pole term of
the sealed Weil form is `2 · poleMoment²`.
Proof path: the photon's height Gram, which is `⟨𝟙, 𝟙⟩ Φ²`, is the pole term of the Weil form in the limit. -/
theorem tendsto_photonFunctional_sq (hc : Continuous h) (hA : ∀ w, A ≤ |w| → h w = 0) :
    Tendsto (fun X : ℝ => X⁻¹ * photonFunctional h X ^ 2) atTop
      (𝓝 ((Real.pi ^ 2 / 6) ^ 2 * RH.Thesis.poleMoment h ^ 2)) := by
  have key := (tendsto_photonFunctional hc hA).pow 2
  rw [mul_pow] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  rw [mul_pow, ← Real.rpow_natCast (X ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hX.le]
  norm_num [Real.rpow_neg_one]

/-! ### The height Gram of the photon -/

open RH.Thesis.HeckeLOperator RH.Thesis.DeBruijnBudget in
/-- **The photon's height Gram with a window's coefficients is the square of the photon functional.** On a Hecke tower
of level `N`, for a finite set `s` of positive indices coprime to `N` outside which the window's coefficients vanish,
`Σ_{m,n ∈ s} c(m) c(n) ⟨T_m 𝟙, T_n 𝟙⟩ = Φ_X(h)² ⟨𝟙, 𝟙⟩` with `c(n) = h(log(X/n)) n^{-3/2}`.
Proof path: the sealed `heightGram_photon_sq` with the window as coefficients; with `tendsto_photonFunctional_sq` it
identifies the photon's Gram with the pole term. -/
theorem photon_heightGram_eq {H N : ℕ} {S : HeckeTower H N} (P : HeckeInnerProduct S) (h : ℝ → ℝ) (X : ℝ)
    (s : Finset ℕ) (hs : ∀ m ∈ s, 0 < m ∧ Nat.Coprime m N)
    (hsupp : ∀ n : ℕ, n ∉ s → h (Real.log (X / n)) = 0) :
    ∑ m ∈ s, ∑ n ∈ s, (h (Real.log (X / m)) * (m : ℝ) ^ (-(3 / 2 : ℝ))) * (h (Real.log (X / n)) * (n : ℝ) ^ (-(3 / 2 : ℝ)))
        * heightGram P (fun _ => (1 : ℝ)) m n
      = photonFunctional h X ^ 2 * P.ip (fun _ => 1) (fun _ => 1) := by
  rw [heightGram_photon_sq P s (fun n => h (Real.log (X / n)) * (n : ℝ) ^ (-(3 / 2 : ℝ))) hs]
  congr 2
  unfold photonFunctional
  rw [tsum_eq_sum (s := s) (fun n hn => by rw [hsupp n hn]; simp)]

end RH.PhotonPole

#print axioms RH.PhotonPole.tendsto_riemannSum
#print axioms RH.PhotonPole.photonSum_eq
#print axioms RH.PhotonPole.tendsto_photonSum
#print axioms RH.PhotonPole.integral_lift
#print axioms RH.PhotonPole.tendsto_photonFunctional
#print axioms RH.PhotonPole.tendsto_photonFunctional_sq
#print axioms RH.PhotonPole.photon_heightGram_eq
