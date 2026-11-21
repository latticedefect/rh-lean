import Mathlib

/-!
# GeometricClock: with geometry, deep RH holds at every level

Tom, 2026-11-21: "use geometry" (after "okay so provie it", on the clock sum `RH.ClockSum`).

Geometry is what proves RH where it is proved: for a curve over a finite field (Weil), and in the record at every prime level,
where the FLT tree's geometry gives each Hecke eigenvalue the bound `λ² ≤ 4ℓ` (`RH.FLTRamanujan.Levels.ramanujan_every_level`;
here it is the hypothesis `hram`). With it the two Satake roots `a, b` of `X² − λX + ℓ` lie on the circle `|a| = |b| = √ℓ`
(`ramanujan_on_circle`), and the clocks of the level are the powers `(au)^x, (bu)^x` of one Frobenius: on the critical circle
`|u| = ℓ^{−½}` they are pure twists.

* `twist_sums_bounded`: a twist snakes back, its partial sums `Σ_{i<n} w^{i+1}` stay below `2/|w − 1|`.
* `twist_clockSum_converges`: so its clock sum `Σ_{n ≥ 1} wⁿ/n` converges (Dirichlet's test).
* `level_deepRH`: deep RH at a level, in clock-sum form: for every finite family of Hecke eigenvalues with `λ² ≤ 4ℓ`, the level's
  clock sum `Σ_x (Σ_j (a_j^x + b_j^x)) u^x / x` converges at every `u` on the critical circle that is not one of its zeros.
* `photon_clockSum_diverges`, `level_photon_diverges`: the photon (roots `ℓ, 1`) is a boost, `|ℓu| = √ℓ > 1`, and its clock sum
  diverges: it has to be taken out, as the pole is for `ζ`.
* `no_single_frobenius`: where the geometry stops for `ζ`: no length `c` with `log p = c · n_p` for every prime, so the clocks
  `p^{−it}` of `ζ` are not the powers of one Frobenius.
-/

namespace RH.GeometricClock

open Complex Filter Topology Finset

/-- **A twist snakes back.** For `‖w‖ = 1`, `w ≠ 1`, the partial sums of its clock stay bounded. -/
theorem twist_sums_bounded {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) (n : ℕ) :
    ‖∑ i ∈ range n, w ^ (i + 1)‖ ≤ 2 / ‖w - 1‖ := by
  have e : ∑ i ∈ range n, w ^ (i + 1) = w * (w ^ n - 1) / (w - 1) := by
    simp_rw [pow_succ']
    rw [← Finset.mul_sum, geom_sum_eq hw1]
    ring
  rw [e, norm_div, norm_mul, hw, one_mul]
  gcongr
  calc ‖w ^ n - 1‖ ≤ ‖w ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hw, one_pow, norm_one]; norm_num

/-- **A twist's clock sum converges.** For `‖w‖ = 1`, `w ≠ 1`, `Σ_{n ≥ 1} wⁿ/n` converges. -/
theorem twist_clockSum_converges {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    ∃ L : ℂ, Tendsto (fun N => ∑ i ∈ range N, w ^ (i + 1) / ((i : ℂ) + 1)) atTop (𝓝 L) := by
  have hanti : Antitone (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 1)) := fun a b hab => by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hab 1
  have hc := hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded (z := fun i => w ^ (i + 1))
    tendsto_one_div_add_atTop_nhds_zero_nat (twist_sums_bounded hw hw1)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, hL.congr fun N => Finset.sum_congr rfl fun i _ => ?_⟩
  rw [Complex.real_smul]
  push_cast
  ring

/-- The Satake root `a = (λ + i√(4ℓ − λ²))/2`. -/
noncomputable def satA (lam ℓ : ℝ) : ℂ := ⟨lam / 2, Real.sqrt (4 * ℓ - lam ^ 2) / 2⟩

/-- The Satake root `b = (λ − i√(4ℓ − λ²))/2`. -/
noncomputable def satB (lam ℓ : ℝ) : ℂ := ⟨lam / 2, -(Real.sqrt (4 * ℓ - lam ^ 2) / 2)⟩

theorem satA_add_satB (lam ℓ : ℝ) : satA lam ℓ + satB lam ℓ = lam := by
  apply Complex.ext <;> simp [satA, satB]

theorem satA_mul_satB {lam ℓ : ℝ} (h : lam ^ 2 ≤ 4 * ℓ) : satA lam ℓ * satB lam ℓ = ℓ := by
  have hs := Real.sq_sqrt (show 0 ≤ 4 * ℓ - lam ^ 2 by linarith)
  apply Complex.ext
  · simp only [satA, satB, Complex.mul_re, Complex.ofReal_re]
    nlinarith [hs]
  · simp only [satA, satB, Complex.mul_im, Complex.ofReal_im]
    ring

/-- **Geometry puts the roots on the circle.** If `λ² ≤ 4ℓ`, both Satake roots have modulus `√ℓ`. -/
theorem ramanujan_on_circle {lam ℓ : ℝ} (h : lam ^ 2 ≤ 4 * ℓ) :
    ‖satA lam ℓ‖ = Real.sqrt ℓ ∧ ‖satB lam ℓ‖ = Real.sqrt ℓ := by
  have hs := Real.sq_sqrt (show 0 ≤ 4 * ℓ - lam ^ 2 by linarith)
  have hA : Complex.normSq (satA lam ℓ) = ℓ := by
    simp only [satA, Complex.normSq_mk]; nlinarith [hs]
  have hB : Complex.normSq (satB lam ℓ) = ℓ := by
    simp only [satB, Complex.normSq_mk]; nlinarith [hs]
  constructor
  · rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, hA]
  · rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, hB]

/-- The level's clock sum at the prime `ℓ`, over a finite family of Hecke eigenvalues `λ_j`:
`Σ_{x ≤ N} (Σ_j (a_j^x + b_j^x)) u^x / x`. -/
noncomputable def levelClockSum {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (ℓ : ℝ) (u : ℂ) (N : ℕ) : ℂ :=
  ∑ i ∈ range N, (∑ j ∈ s, (satA (lam j) ℓ ^ (i + 1) + satB (lam j) ℓ ^ (i + 1))) * u ^ (i + 1) / ((i : ℂ) + 1)

/-- **Deep RH at a level.** If every eigenvalue of the family satisfies the geometric bound `λ² ≤ 4ℓ`, the level's clock sum
converges at every point `u` of the critical circle `‖u‖ = ℓ^{−½}` that is not a zero (`a_j u ≠ 1`, `b_j u ≠ 1`). -/
theorem level_deepRH {ι : Type*} (s : Finset ι) (lam : ι → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hram : ∀ j ∈ s, lam j ^ 2 ≤ 4 * ℓ) {u : ℂ} (hu : ‖u‖ = (Real.sqrt ℓ)⁻¹)
    (hA : ∀ j ∈ s, satA (lam j) ℓ * u ≠ 1) (hB : ∀ j ∈ s, satB (lam j) ℓ * u ≠ 1) :
    ∃ L : ℂ, Tendsto (levelClockSum s lam ℓ u) atTop (𝓝 L) := by
  have hsq : Real.sqrt ℓ ≠ 0 := (Real.sqrt_pos.mpr hℓ).ne'
  have hj : ∀ j ∈ s, ∃ L : ℂ, Tendsto (fun N => ∑ i ∈ range N, (satA (lam j) ℓ * u) ^ (i + 1) / ((i : ℂ) + 1) +
      ∑ i ∈ range N, (satB (lam j) ℓ * u) ^ (i + 1) / ((i : ℂ) + 1)) atTop (𝓝 L) := by
    intro j hjs
    obtain ⟨nA, nB⟩ := ramanujan_on_circle (hram j hjs)
    have h1 : ‖satA (lam j) ℓ * u‖ = 1 := by rw [norm_mul, nA, hu, mul_inv_cancel₀ hsq]
    have h2 : ‖satB (lam j) ℓ * u‖ = 1 := by rw [norm_mul, nB, hu, mul_inv_cancel₀ hsq]
    obtain ⟨LA, hLA⟩ := twist_clockSum_converges h1 (hA j hjs)
    obtain ⟨LB, hLB⟩ := twist_clockSum_converges h2 (hB j hjs)
    exact ⟨LA + LB, hLA.add hLB⟩
  choose! L hL using hj
  refine ⟨∑ j ∈ s, L j, (tendsto_finsetSum s hL).congr fun N => ?_⟩
  simp only [levelClockSum, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, mul_pow]
  ring

/-- **The photon's clock sum diverges.** For `‖w‖ > 1` (a boost) the partial sums of `Σ wⁿ/n` do not converge. -/
theorem photon_clockSum_diverges {w : ℂ} (hw : 1 < ‖w‖) :
    ¬ ∃ L : ℂ, Tendsto (fun N => ∑ i ∈ range N, w ^ (i + 1) / ((i : ℂ) + 1)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have ht : Tendsto (fun N : ℕ => w ^ (N + 1) / ((N : ℂ) + 1)) atTop (𝓝 0) := by
    have := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    rw [sub_self] at this
    exact this.congr fun N => by simp [Function.comp, Finset.sum_range_succ]
  have hr := (tendsto_pow_const_div_const_pow_of_one_lt 1 hw).comp (tendsto_add_atTop_nat 1)
  have hev : ∀ᶠ N : ℕ in atTop, (N : ℝ) + 1 < ‖w‖ ^ (N + 1) := by
    filter_upwards [hr.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with N hN
    simp only [Function.comp_apply, pow_one] at hN
    push_cast at hN
    rwa [div_lt_one (by positivity)] at hN
  have h1 := ht.norm
  rw [norm_zero] at h1
  obtain ⟨N, hN1, hN2⟩ := ((h1.eventually (gt_mem_nhds one_pos)).and hev).exists
  have hn : ‖((N : ℂ) + 1)‖ = (N : ℝ) + 1 := by
    rw [show ((N : ℂ) + 1) = ((N + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  have : 1 < ‖w ^ (N + 1) / ((N : ℂ) + 1)‖ := by
    rw [norm_div, norm_pow, hn, one_lt_div (by positivity)]
    exact hN2
  linarith

/-- **The level's photon diverges on the critical circle**: its root `ℓ` gives `‖ℓu‖ = √ℓ > 1`. -/
theorem level_photon_diverges {ℓ : ℝ} (hℓ : 1 < ℓ) {u : ℂ} (hu : ‖u‖ = (Real.sqrt ℓ)⁻¹) :
    ¬ ∃ L : ℂ, Tendsto (fun N => ∑ i ∈ range N, ((ℓ : ℂ) * u) ^ (i + 1) / ((i : ℂ) + 1)) atTop (𝓝 L) := by
  apply photon_clockSum_diverges
  have hl0 : 0 < ℓ := by linarith
  have hs : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hl0
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl0, hu]
  have : ℓ * (Real.sqrt ℓ)⁻¹ = Real.sqrt ℓ := by
    field_simp
    rw [Real.sq_sqrt hl0.le]
  rw [this, show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) hℓ

/-- **Where the geometry stops for `ζ`.** At a level the clocks are the powers of one Frobenius. For `ℚ` that would need one
length `c` with `log p = c · n_p` for every prime `p` (as `|P| = q^{deg P}` over a finite field); the primes 2 and 3 already
rule it out. -/
theorem no_single_frobenius : ¬ ∃ (c : ℝ) (n : ℕ → ℕ), ∀ p : ℕ, p.Prime → Real.log p = c * n p := by
  rintro ⟨c, n, h⟩
  have h2 := h 2 Nat.prime_two
  have h3 := h 3 Nat.prime_three
  push_cast at h2 h3
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : (2 : ℝ) ^ (n 3) = (3 : ℝ) ^ (n 2) := by
    have : Real.log ((2 : ℝ) ^ (n 3)) = Real.log ((3 : ℝ) ^ (n 2)) := by
      rw [Real.log_pow, Real.log_pow, h2, h3]; ring
    exact Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) this
  have key' : (2 : ℕ) ^ (n 3) = 3 ^ (n 2) := by exact_mod_cast key
  have hn2 : n 2 ≠ 0 := by
    intro h0
    rw [h0] at h2
    simp at h2
    linarith
  rcases Nat.eq_zero_or_pos (n 3) with h0 | hpos
  · rw [h0, pow_zero] at key'
    have h1 := Nat.one_lt_pow hn2 (by norm_num : 1 < 3)
    rw [← key'] at h1
    exact lt_irrefl _ h1
  · have hev : 2 ∣ 2 ^ (n 3) := dvd_pow_self 2 hpos.ne'
    rw [key'] at hev
    have := Nat.prime_two.dvd_of_dvd_pow hev
    omega

end RH.GeometricClock
