import Mathlib
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Zeros
import Vendor.Nov01.Xi
import Vendor.Nov01.Hadamard
import Theorems.Thm_RH_Thesis_Xi_xiZeros_summable_divisor_inv_sq
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_Thesis_Reflection_xi_one_sub
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_Hub_leaf_iff_thesisRH

open Complex Finset Filter Topology

namespace RH.Plans.DoorDeBruijn.Li

/-- The Li variable `w = 1 - 1/ρ`.  `|w| = 1 ↔ Re ρ = 1/2`. -/
noncomputable def wOf (ρ : ℂ) : ℂ := 1 - ρ⁻¹

theorem normSq_wOf {ρ : ℂ} (hρ : ρ ≠ 0) :
    ‖wOf ρ‖ ^ 2 = 1 - (2 * ρ.re - 1) / ‖ρ‖ ^ 2 := by
  have hn : (0:ℝ) < ‖ρ‖ ^ 2 := by positivity
  have hw : wOf ρ = (ρ - 1) / ρ := by unfold wOf; field_simp
  rw [hw, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at *
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hn.ne']
  ring

theorem one_lt_norm_wOf_iff {ρ : ℂ} (hρ : ρ ≠ 0) : 1 < ‖wOf ρ‖ ↔ ρ.re < 1 / 2 := by
  have h := normSq_wOf hρ
  have hn : (0:ℝ) < ‖ρ‖ ^ 2 := by positivity
  have h1 : 1 < ‖wOf ρ‖ ↔ 1 < ‖wOf ρ‖ ^ 2 := by
    constructor
    · intro h; nlinarith
    · intro h2; by_contra hc; push Not at hc; nlinarith [norm_nonneg (wOf ρ)]
  rw [h1, h]
  constructor
  · intro h2
    have : 0 < -((2 * ρ.re - 1) / ‖ρ‖ ^ 2) := by linarith
    have : (2 * ρ.re - 1) / ‖ρ‖ ^ 2 < 0 := by linarith
    have := (div_neg_iff.1 this)
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · linarith
    · linarith
  · intro h2
    have : (2 * ρ.re - 1) / ‖ρ‖ ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) hn
    linarith

/-- `‖w^k - 1‖ ≤ k ‖w-1‖ W^k` for `‖w‖ ≤ W`, `1 ≤ W`. -/
theorem norm_pow_sub_one_le (w : ℂ) {W : ℝ} (hW1 : 1 ≤ W) (hw : ‖w‖ ≤ W) (k : ℕ) :
    ‖w ^ k - 1‖ ≤ k * ‖w - 1‖ * W ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : w ^ (k + 1) - 1 = w * (w ^ k - 1) + (w - 1) := by ring
    rw [e]
    have hWk : (1:ℝ) ≤ W ^ k := one_le_pow₀ hW1
    have hWk1 : (1:ℝ) ≤ W ^ (k+1) := one_le_pow₀ hW1
    calc ‖w * (w ^ k - 1) + (w - 1)‖ ≤ ‖w‖ * ‖w ^ k - 1‖ + ‖w - 1‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ W * (k * ‖w - 1‖ * W ^ k) + ‖w - 1‖ := by
          gcongr
      _ ≤ ((k + 1 : ℕ) : ℝ) * ‖w - 1‖ * W ^ (k + 1) := by
          push_cast
          have h0 : 0 ≤ ‖w - 1‖ := norm_nonneg _
          have : W * (k * ‖w - 1‖ * W ^ k) = k * ‖w - 1‖ * W ^ (k+1) := by ring
          rw [this]
          nlinarith [mul_le_mul_of_nonneg_left hWk1 h0]

/-- The key bound making the Li terms summable: `|Re (1 - w^n)| ≤ (n + n² W^n) / ‖ρ‖²`
(uses `|Re ρ| ≤ 1`, so that `Re (n/ρ)` is `O(1/‖ρ‖²)`). -/
theorem re_one_sub_pow_le {ρ : ℂ} (hρ : ρ ≠ 0) (hre : |ρ.re| ≤ 1) {W : ℝ} (hW1 : 1 ≤ W)
    (hw : ‖wOf ρ‖ ≤ W) (n : ℕ) :
    |(1 - wOf ρ ^ n).re| ≤ ((n : ℝ) + (n : ℝ) ^ 2 * W ^ n) / ‖ρ‖ ^ 2 := by
  have hn : (0:ℝ) < ‖ρ‖ := norm_pos_iff.2 hρ
  have hgeom : 1 - wOf ρ ^ n = ρ⁻¹ * ((n : ℂ) + ∑ k ∈ range n, (wOf ρ ^ k - 1)) := by
    have h := geom_sum_mul_neg (wOf ρ) n
    have h1 : (1 - wOf ρ) = ρ⁻¹ := by unfold wOf; ring
    rw [h1] at h
    rw [← h, mul_comm]
    congr 1
    rw [Finset.sum_sub_distrib]; simp
  rw [hgeom, mul_add]
  have h1 : |(ρ⁻¹ * (n : ℂ)).re| ≤ n / ‖ρ‖ ^ 2 := by
    have : ρ⁻¹ * (n : ℂ) = ((n : ℝ) : ℂ) * ρ⁻¹ := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_eq_norm_sq, abs_mul,
      abs_div, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖ρ‖ ^ 2)]
    calc (n:ℝ) * (|ρ.re| / ‖ρ‖ ^ 2) ≤ n * (1 / ‖ρ‖ ^ 2) := by gcongr
      _ = n / ‖ρ‖ ^ 2 := by ring
  have h2 : ‖ρ⁻¹ * ∑ k ∈ range n, (wOf ρ ^ k - 1)‖ ≤ (n : ℝ) ^ 2 * W ^ n / ‖ρ‖ ^ 2 := by
    rw [norm_mul, norm_inv]
    have hw1 : ‖wOf ρ - 1‖ = ‖ρ‖⁻¹ := by
      unfold wOf; simp
    have hterm : ∀ k ∈ range n, ‖wOf ρ ^ k - 1‖ ≤ (n : ℝ) * ‖ρ‖⁻¹ * W ^ n := by
      intro k hk
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.1 hk).le
      calc ‖wOf ρ ^ k - 1‖ ≤ k * ‖wOf ρ - 1‖ * W ^ k := norm_pow_sub_one_le _ hW1 hw k
        _ ≤ n * ‖ρ‖⁻¹ * W ^ n := by
          rw [hw1]
          have : W ^ k ≤ W ^ n := pow_le_pow_right₀ hW1 (Finset.mem_range.1 hk).le
          gcongr
    have hsum : ‖∑ k ∈ range n, (wOf ρ ^ k - 1)‖ ≤ n * ((n : ℝ) * ‖ρ‖⁻¹ * W ^ n) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum hterm).trans ?_
      simp
    calc ‖ρ‖⁻¹ * ‖∑ k ∈ range n, (wOf ρ ^ k - 1)‖ ≤ ‖ρ‖⁻¹ * (n * ((n : ℝ) * ‖ρ‖⁻¹ * W ^ n)) := by gcongr
      _ = (n : ℝ) ^ 2 * W ^ n / ‖ρ‖ ^ 2 := by field_simp
  calc |(ρ⁻¹ * (n : ℂ) + ρ⁻¹ * ∑ k ∈ range n, (wOf ρ ^ k - 1)).re|
      ≤ |(ρ⁻¹ * (n : ℂ)).re| + |(ρ⁻¹ * ∑ k ∈ range n, (wOf ρ ^ k - 1)).re| := by
        rw [Complex.add_re]; exact abs_add_le _ _
    _ ≤ n / ‖ρ‖ ^ 2 + (n : ℝ) ^ 2 * W ^ n / ‖ρ‖ ^ 2 :=
        add_le_add h1 ((Complex.abs_re_le_norm _).trans h2)
    _ = _ := by ring


/-- **Simultaneous recurrence (Dirichlet / pigeonhole).**  For finitely many unit complex numbers there are
arbitrarily large `n` with every `u i ^ n` within `ε` of `1`. -/
theorem exists_pow_near_one {ι : Type*} (S : Finset ι) (u : ι → ℂ) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∀ i ∈ S, ‖u i ^ n - 1‖ < ε := by
  classical
  let x : ℕ → (S → ℂ) := fun k i => (u i.1) ^ ((N + 1) * k)
  have hx : ∀ k, x k ∈ Metric.closedBall (0 : S → ℂ) 1 := by
    intro k
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp [x, norm_pow, hu i.1 i.2]
  obtain ⟨L, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : S → ℂ) 1).tendsto_subseq hx
  have hev := (Metric.tendsto_nhds.1 hlim) (ε / 2) (by positivity)
  obtain ⟨m, hm⟩ := (hev.and (hev.filter_mono (Filter.tendsto_add_atTop_nat 1))).exists
  have h1 := hm.1
  have h2 := hm.2
  have hd : dist (x (φ m)) (x (φ (m + 1))) < ε := by
    calc dist (x (φ m)) (x (φ (m + 1))) ≤ dist (x (φ m)) L + dist L (x (φ (m + 1))) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          have := h2; simp only [Function.comp] at h1 h2 ⊢
          rw [dist_comm L]; exact add_lt_add h1 h2
      _ = ε := by ring
  have hlt : φ m < φ (m + 1) := hφ (Nat.lt_succ_self m)
  refine ⟨(N + 1) * (φ (m + 1) - φ m), ?_, ?_⟩
  · have : 1 ≤ φ (m + 1) - φ m := by omega
    nlinarith
  · intro i hi
    rw [dist_pi_lt_iff hε] at hd
    have hdi := hd ⟨i, hi⟩
    simp only [x, dist_eq_norm] at hdi
    have e : u i ^ ((N + 1) * φ (m + 1)) = u i ^ ((N + 1) * φ m) * u i ^ ((N + 1) * (φ (m + 1) - φ m)) := by
      rw [← pow_add]; congr 1
      have : φ (m + 1) = φ m + (φ (m + 1) - φ m) := by omega
      conv_lhs => rw [this]
      ring
    rw [e] at hdi
    have e2 : ∀ a b : ℂ, a - a * b = -(a * (b - 1)) := fun a b => by ring
    rw [e2, norm_neg, norm_mul, norm_pow, hu i hi, one_pow, one_mul] at hdi
    exact hdi


/-! ## The abstract zero data and the Li coefficients -/

/-- Abstract data of a zero set: points `ρ i ≠ 0` with `|Re ρ i| ≤ 1`, multiplicities `m i ≥ 1`, and
`Σ m/‖ρ‖² < ∞`.  (For `ξ`: `ρ` the zeros, `m` = `xiDivisor`.) -/
structure ZeroData (ι : Type*) where
  ρ : ι → ℂ
  m : ι → ℕ
  ne_zero : ∀ i, ρ i ≠ 0
  re_abs_le : ∀ i, |(ρ i).re| ≤ 1
  one_le_m : ∀ i, 1 ≤ m i
  summable : Summable (fun i => (m i : ℝ) / ‖ρ i‖ ^ 2)

namespace ZeroData

variable {ι : Type*} (D : ZeroData ι)

/-- **The Li coefficient** `λ_n = Σ_ρ m_ρ Re (1 - (1 - 1/ρ)^n)` (real parts termwise; since the zero set is closed
under `ρ ↦ ρ̄` this is the usual `Σ_ρ [1 - (1-1/ρ)^n]`, and unlike the latter it converges absolutely). -/
noncomputable def lam (n : ℕ) : ℝ := ∑' i, (D.m i : ℝ) * (1 - wOf (D.ρ i) ^ n).re

theorem finite_ball (R : ℝ) : {i | ‖D.ρ i‖ ≤ R}.Finite := by
  have h := D.summable.tendsto_cofinite_zero
  have hev : ∀ᶠ i in Filter.cofinite, (D.m i : ℝ) / ‖D.ρ i‖ ^ 2 < 1 / (R ^ 2 + 1) :=
    h.eventually (gt_mem_nhds (by positivity))
  rw [Filter.eventually_cofinite] at hev
  refine hev.subset ?_
  intro i hi
  simp only [Set.mem_ofPred_eq] at hi ⊢
  intro hlt
  have hpos : 0 < ‖D.ρ i‖ := norm_pos_iff.2 (D.ne_zero i)
  have hm : (1:ℝ) ≤ D.m i := by exact_mod_cast D.one_le_m i
  have hsq : ‖D.ρ i‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hi 2
  have h1 : 1 / (R ^ 2 + 1) ≤ 1 / ‖D.ρ i‖ ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : 1 / ‖D.ρ i‖ ^ 2 ≤ (D.m i : ℝ) / ‖D.ρ i‖ ^ 2 :=
    div_le_div_of_nonneg_right hm (by positivity)
  linarith

theorem finite_norm_w_ge {s : ℝ} (hs : 1 < s) : {i | s ≤ ‖wOf (D.ρ i)‖}.Finite := by
  refine (D.finite_ball (1 + 3 / (s ^ 2 - 1))).subset ?_
  intro i hi
  simp only [Set.mem_ofPred_eq] at hi ⊢
  have hs2 : 0 < s ^ 2 - 1 := by nlinarith
  have hpos : 0 < ‖D.ρ i‖ := norm_pos_iff.2 (D.ne_zero i)
  have hx : 0 < ‖D.ρ i‖ ^ 2 := by positivity
  have hnorm := normSq_wOf (D.ne_zero i)
  have hge : s ^ 2 ≤ ‖wOf (D.ρ i)‖ ^ 2 := pow_le_pow_left₀ (by linarith) hi 2
  rw [hnorm] at hge
  have hre := abs_le.1 (D.re_abs_le i)
  have h3 : (s ^ 2 - 1) * ‖D.ρ i‖ ^ 2 ≤ 3 := by
    have : (2 * (D.ρ i).re - 1) / ‖D.ρ i‖ ^ 2 ≤ 1 - s ^ 2 := by linarith
    rw [div_le_iff₀ hx] at this
    nlinarith [hre.1]
  have h4 : ‖D.ρ i‖ ^ 2 ≤ 3 / (s ^ 2 - 1) := by
    rw [le_div_iff₀ hs2]; linarith
  nlinarith [sq_nonneg (‖D.ρ i‖ - 1)]

/-- **The dominant set.**  If some zero has `Re ρ < 1/2` there is `r > 1`, a nonempty finite set `S` of zeros with
`‖w‖ = r`, and `q < r` bounding `‖w‖` off `S`. -/
theorem exists_dominant (h : ∃ i, (D.ρ i).re < 1 / 2) :
    ∃ (r q : ℝ) (S : Finset ι), 1 < q ∧ q < r ∧ S.Nonempty ∧
      (∀ i ∈ S, ‖wOf (D.ρ i)‖ = r) ∧ (∀ i ∉ S, ‖wOf (D.ρ i)‖ ≤ q) := by
  classical
  obtain ⟨i₀, hi₀⟩ := h
  have hr₁ : 1 < ‖wOf (D.ρ i₀)‖ := (one_lt_norm_wOf_iff (D.ne_zero i₀)).2 hi₀
  have hA := D.finite_norm_w_ge hr₁
  obtain ⟨i₁, hi₁A, hmax⟩ := hA.toFinset.exists_max_image (fun i => ‖wOf (D.ρ i)‖)
    ⟨i₀, by simp⟩
  set r := ‖wOf (D.ρ i₁)‖ with hr
  have hrle : ∀ i, ‖wOf (D.ρ i)‖ ≤ r := by
    intro i
    by_cases hi : i ∈ hA.toFinset
    · exact hmax i hi
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hi
      have := hmax i₀ (by simp)
      linarith
  have hr1 : 1 < r := lt_of_lt_of_le hr₁ (hmax i₀ (by simp))
  set r₃ := (1 + r) / 2 with hr₃
  have hr₃1 : 1 < r₃ := by rw [hr₃]; linarith
  have hr₃r : r₃ < r := by rw [hr₃]; linarith
  have hT := D.finite_norm_w_ge hr₃1
  set T := hT.toFinset with hTdef
  set S := T.filter (fun i => ‖wOf (D.ρ i)‖ = r) with hS
  have hi₁S : i₁ ∈ S := by
    simp only [hS, hTdef, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨hr₃r.le, rfl⟩
  set F := T.filter (fun i => ‖wOf (D.ρ i)‖ ≠ r) with hF
  obtain ⟨q₀, hq₀r, hq₀⟩ : ∃ q₀ < r, ∀ i ∈ F, ‖wOf (D.ρ i)‖ ≤ q₀ := by
    rcases F.eq_empty_or_nonempty with hFe | hFne
    · exact ⟨0, by linarith, by simp [hFe]⟩
    · obtain ⟨j, hjF, hj⟩ := F.exists_max_image (fun i => ‖wOf (D.ρ i)‖) hFne
      refine ⟨‖wOf (D.ρ j)‖, ?_, hj⟩
      have hjne : ‖wOf (D.ρ j)‖ ≠ r := (Finset.mem_filter.1 hjF).2
      exact lt_of_le_of_ne (hrle j) hjne
  refine ⟨r, max q₀ r₃, S, lt_of_lt_of_le hr₃1 (le_max_right _ _), max_lt hq₀r hr₃r, ⟨i₁, hi₁S⟩, ?_, ?_⟩
  · intro i hi
    exact (Finset.mem_filter.1 hi).2
  · intro i hi
    by_cases hiT : i ∈ T
    · have hne : ‖wOf (D.ρ i)‖ ≠ r := by
        intro heq; exact hi (Finset.mem_filter.2 ⟨hiT, heq⟩)
      exact (hq₀ i (Finset.mem_filter.2 ⟨hiT, hne⟩)).trans (le_max_left _ _)
    · simp only [hTdef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hiT
      exact hiT.le.trans (le_max_right _ _)


/-- The Li terms are summable, and the part off the dominant set `S` is `O((n+1)² q^n)`. -/
theorem tail_estimate (S : Finset ι) {q : ℝ} (hq : 1 ≤ q) (hS : ∀ i ∉ S, ‖wOf (D.ρ i)‖ ≤ q) (n : ℕ) :
    Summable (fun i => (D.m i : ℝ) * (1 - wOf (D.ρ i) ^ n).re) ∧
    |∑' i : {x // x ∉ S}, (D.m i : ℝ) * (1 - wOf (D.ρ i) ^ n).re|
      ≤ ((n : ℝ) + (n : ℝ) ^ 2 * q ^ n) * ∑' i, (D.m i : ℝ) / ‖D.ρ i‖ ^ 2 := by
  set c : ℝ := (n : ℝ) + (n : ℝ) ^ 2 * q ^ n with hc
  have hb : Summable (fun i => c * ((D.m i : ℝ) / ‖D.ρ i‖ ^ 2)) := D.summable.mul_left c
  have hbound : ∀ i : {x // x ∉ S}, ‖(D.m i.1 : ℝ) * (1 - wOf (D.ρ i.1) ^ n).re‖
      ≤ c * ((D.m i.1 : ℝ) / ‖D.ρ i.1‖ ^ 2) := by
    intro i
    have h1 := re_one_sub_pow_le (D.ne_zero i.1) (D.re_abs_le i.1) hq (hS i.1 i.2) n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc (D.m i.1 : ℝ) * |(1 - wOf (D.ρ i.1) ^ n).re| ≤ (D.m i.1 : ℝ) * (c / ‖D.ρ i.1‖ ^ 2) := by
          gcongr
      _ = _ := by ring
  have hsub : Summable (fun i : {x // x ∉ S} => (D.m i.1 : ℝ) * (1 - wOf (D.ρ i.1) ^ n).re) :=
    Summable.of_norm_bounded (hb.subtype _) hbound
  refine ⟨(Finset.summable_compl_iff S).1 hsub, ?_⟩
  have h1 := tsum_of_norm_bounded (hb.subtype {x | x ∉ S}).hasSum hbound
  rw [← Real.norm_eq_abs]
  refine h1.trans ?_
  simp only [Function.comp_apply]
  rw [tsum_mul_left]
  have hnn : 0 ≤ c := by positivity
  have hnonneg : ∀ i, 0 ≤ (D.m i : ℝ) / ‖D.ρ i‖ ^ 2 := fun i => by positivity
  have := D.summable.sum_add_tsum_compl (s := S)
  have h0 : 0 ≤ ∑ i ∈ S, (D.m i : ℝ) / ‖D.ρ i‖ ^ 2 := Finset.sum_nonneg (fun i _ => hnonneg i)
  have this' : ∑ i ∈ S, (D.m i : ℝ) / ‖D.ρ i‖ ^ 2
      + ∑' i : {x // x ∉ S}, (D.m i.1 : ℝ) / ‖D.ρ i.1‖ ^ 2 = ∑' i, (D.m i : ℝ) / ‖D.ρ i‖ ^ 2 := this
  have hle : ∑' i : {x // x ∉ S}, (D.m i.1 : ℝ) / ‖D.ρ i.1‖ ^ 2 ≤ ∑' i, (D.m i : ℝ) / ‖D.ρ i‖ ^ 2 := by
    linarith
  exact mul_le_mul_of_nonneg_left hle hnn

end ZeroData

/-- Polynomial times `q^n` is eventually below `r^n / 2` when `q < r`. -/
theorem eventually_lt_geom {q r : ℝ} (hq : 1 ≤ q) (hqr : q < r) (K : ℕ) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, B * (((n : ℝ) + 1) ^ K * q ^ n) < r ^ n / 2 := by
  have hr : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  set a : ℝ := q / r with ha
  have ha0 : 0 < a := div_pos hq0 hr
  have ha1 : a < 1 := (div_lt_one hr).2 hqr
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one K (r := a) (by rw [abs_of_pos ha0]; exact ha1)
  have h2 := (h1.comp (tendsto_add_atTop_nat 1))
  have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ K * a ^ n) atTop (𝓝 0) := by
    have := h2.mul_const a⁻¹
    simp only [zero_mul] at this
    refine this.congr (fun n => ?_)
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
  have h4 := (h3.const_mul B)
  rw [mul_zero] at h4
  have h5 : ∀ᶠ n : ℕ in atTop, B * (((n : ℝ) + 1) ^ K * a ^ n) < 1 / 2 :=
    h4.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h5] with n hn
  have hrn : 0 < r ^ n := pow_pos hr n
  have e : q ^ n = a ^ n * r ^ n := by
    rw [ha, div_pow]; field_simp
  rw [e]
  have : B * (((n : ℝ) + 1) ^ K * (a ^ n * r ^ n)) = (B * (((n : ℝ) + 1) ^ K * a ^ n)) * r ^ n := by ring
  rw [this]
  nlinarith

/-- **The amplification lemma (Weil–Deligne's trick for ζ).**  If the Li coefficients are bounded below by a
polynomial, `λ_n ≥ -C (n+1)^K`, then every zero has `Re ρ ≥ 1/2`.  (An off-line zero gives a dominant `|w| = r > 1`;
by simultaneous recurrence `Re w^n ≥ r^n / 2` for infinitely many `n`; the rest is `O(n² q^n)`, `q < r`.) -/
theorem re_ge_half_of_poly_lower {ι : Type*} (D : ZeroData ι)
    (hC : ∃ (C : ℝ) (K : ℕ), ∀ n : ℕ, -C * ((n : ℝ) + 1) ^ K ≤ D.lam n) :
    ∀ i, 1 / 2 ≤ (D.ρ i).re := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, hi₀⟩ := hcon
  obtain ⟨r, q, S, hq1, hqr, hSne, hSr, hSq⟩ := D.exists_dominant ⟨i₀, hi₀⟩
  obtain ⟨C, K, hCK⟩ := hC
  have hr0 : 0 < r := by linarith
  set T : ℝ := ∑' i, (D.m i : ℝ) / ‖D.ρ i‖ ^ 2 with hT
  have hT0 : 0 ≤ T := tsum_nonneg (fun i => by positivity)
  set M : ℝ := ∑ i ∈ S, (D.m i : ℝ) with hM
  have hM1 : 1 ≤ M := by
    obtain ⟨j, hj⟩ := hSne
    calc (1:ℝ) ≤ D.m j := by exact_mod_cast D.one_le_m j
      _ ≤ M := Finset.single_le_sum (f := fun i => (D.m i : ℝ)) (fun i _ => Nat.cast_nonneg _) hj
  let u : ι → ℂ := fun i => wOf (D.ρ i) / (r : ℂ)
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hu : ∀ i ∈ S, ‖u i‖ = 1 := by
    intro i hi
    simp only [u, norm_div, hSr i hi, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact div_self hr0.ne'
  have hlam : ∀ n, D.lam n = ∑ i ∈ S, (D.m i : ℝ) * (1 - wOf (D.ρ i) ^ n).re
      + ∑' i : {x // x ∉ S}, (D.m i.1 : ℝ) * (1 - wOf (D.ρ i.1) ^ n).re := by
    intro n
    obtain ⟨hs, -⟩ := D.tail_estimate S hq1.le hSq n
    exact (hs.sum_add_tsum_compl (s := S)).symm
  have hgood : ∀ n : ℕ, (∀ i ∈ S, ‖u i ^ n - 1‖ < 1 / 2) →
      D.lam n ≤ M - r ^ n / 2 + ((n : ℝ) + (n : ℝ) ^ 2 * q ^ n) * T := by
    intro n hn
    rw [hlam n]
    have hrn : 0 < r ^ n := pow_pos hr0 n
    have hterm : ∀ i ∈ S, (D.m i : ℝ) * (1 - wOf (D.ρ i) ^ n).re ≤ (D.m i : ℝ) * (1 - r ^ n / 2) := by
      intro i hi
      have hw : wOf (D.ρ i) = (r : ℂ) * u i := by simp only [u]; field_simp
      have hre : r ^ n / 2 ≤ (wOf (D.ρ i) ^ n).re := by
        rw [hw, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
        have h1 : 1 / 2 ≤ (u i ^ n).re := by
          have := Complex.abs_re_le_norm (u i ^ n - 1)
          rw [Complex.sub_re, Complex.one_re] at this
          have := (abs_le.1 this).1
          linarith [hn i hi]
        nlinarith
      have hm0 : (0 : ℝ) ≤ D.m i := Nat.cast_nonneg _
      rw [Complex.sub_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_left (by linarith) hm0
    have h1 : ∑ i ∈ S, (D.m i : ℝ) * (1 - wOf (D.ρ i) ^ n).re ≤ M - r ^ n / 2 := by
      calc ∑ i ∈ S, (D.m i : ℝ) * (1 - wOf (D.ρ i) ^ n).re
          ≤ ∑ i ∈ S, (D.m i : ℝ) * (1 - r ^ n / 2) := Finset.sum_le_sum hterm
        _ = M * (1 - r ^ n / 2) := by rw [hM, Finset.sum_mul]
        _ ≤ M - r ^ n / 2 := by nlinarith
    have h2 := (D.tail_estimate S hq1.le hSq n).2
    have h3 := le_abs_self (∑' i : {x // x ∉ S}, (D.m i.1 : ℝ) * (1 - wOf (D.ρ i.1) ^ n).re)
    linarith
  set B : ℝ := M + 2 * T + |C| with hB
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (eventually_lt_geom hq1.le hqr (K + 2) B)
  obtain ⟨n, hn, hnear⟩ := exists_pow_near_one S u hu (ε := 1 / 2) (by norm_num) N₀
  have h1 := hgood n hnear
  have h2 := hCK n
  have h3 := hN₀ n hn.le
  have hx1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hy1 : (1 : ℝ) ≤ q ^ n := one_le_pow₀ hq1.le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set x : ℝ := (n : ℝ) + 1 with hx
  set P : ℝ := x ^ (K + 2) * q ^ n with hP
  have hxK : x ^ K ≤ x ^ (K + 2) := pow_le_pow_right₀ hx1 (by omega)
  have hx2 : x ^ 2 ≤ x ^ (K + 2) := pow_le_pow_right₀ hx1 (by omega)
  have hx3 : x ≤ x ^ (K + 2) := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ K + 2 by omega)
  have hP1 : x ^ (K + 2) ≤ P := le_mul_of_one_le_right (by positivity) hy1
  have hnP : (n : ℝ) ≤ P := by linarith
  have hn2P : (n : ℝ) ^ 2 * q ^ n ≤ P := by
    have : (n : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
    calc (n : ℝ) ^ 2 * q ^ n ≤ x ^ 2 * q ^ n := by gcongr
      _ ≤ x ^ (K + 2) * q ^ n := by gcongr
  have hKP : x ^ K ≤ P := hxK.trans hP1
  have hP0 : 1 ≤ P := by
    calc (1:ℝ) ≤ x := hx1
      _ ≤ P := hx3.trans hP1
  have hCabs : -C * x ^ K ≥ -|C| * x ^ K := by
    have : -|C| ≤ -C := by linarith [le_abs_self C]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have key : M + ((n : ℝ) + (n : ℝ) ^ 2 * q ^ n) * T + |C| * x ^ K ≤ B * P := by
    have hC0 : 0 ≤ |C| := abs_nonneg C
    have e1 : ((n : ℝ) + (n : ℝ) ^ 2 * q ^ n) * T ≤ (2 * P) * T :=
      mul_le_mul_of_nonneg_right (by linarith) hT0
    have e2 : |C| * x ^ K ≤ |C| * P := mul_le_mul_of_nonneg_left hKP hC0
    have e3 : M ≤ M * P := le_mul_of_one_le_right (by linarith) hP0
    rw [hB]; nlinarith
  have h3' : B * P < r ^ n / 2 := by
    simpa [hP, mul_assoc] using h3
  nlinarith

/-- Upper bound on `λ_n` at the recurrence times (the core of the amplification, shared by both versions). -/
theorem lam_upper_of_near {ι : Type*} (D : ZeroData ι) (S : Finset ι) {r q : ℝ} (hr0 : 0 < r) (hq1 : 1 ≤ q)
    (hSne : S.Nonempty) (hSr : ∀ i ∈ S, ‖wOf (D.ρ i)‖ = r) (hSq : ∀ i ∉ S, ‖wOf (D.ρ i)‖ ≤ q) (n : ℕ)
    (hn : ∀ i ∈ S, ‖(wOf (D.ρ i) / (r : ℂ)) ^ n - 1‖ < 1 / 2) :
    D.lam n ≤ (∑ i ∈ S, (D.m i : ℝ)) - r ^ n / 2
      + ((n : ℝ) + (n : ℝ) ^ 2 * q ^ n) * ∑' i, (D.m i : ℝ) / ‖D.ρ i‖ ^ 2 := by
  have hM1 : 1 ≤ ∑ i ∈ S, (D.m i : ℝ) := by
    obtain ⟨j, hj⟩ := hSne
    calc (1:ℝ) ≤ D.m j := by exact_mod_cast D.one_le_m j
      _ ≤ _ := Finset.single_le_sum (f := fun i => (D.m i : ℝ)) (fun i _ => Nat.cast_nonneg _) hj
  have hlam : D.lam n = ∑ i ∈ S, (D.m i : ℝ) * (1 - wOf (D.ρ i) ^ n).re
      + ∑' i : {x // x ∉ S}, (D.m i.1 : ℝ) * (1 - wOf (D.ρ i.1) ^ n).re := by
    obtain ⟨hs, -⟩ := D.tail_estimate S hq1 hSq n
    exact (hs.sum_add_tsum_compl (s := S)).symm
  rw [hlam]
  have hrn : 0 < r ^ n := pow_pos hr0 n
  have hterm : ∀ i ∈ S, (D.m i : ℝ) * (1 - wOf (D.ρ i) ^ n).re ≤ (D.m i : ℝ) * (1 - r ^ n / 2) := by
    intro i hi
    have hw : wOf (D.ρ i) = (r : ℂ) * (wOf (D.ρ i) / (r : ℂ)) := by
      have : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
      field_simp
    have hre : r ^ n / 2 ≤ (wOf (D.ρ i) ^ n).re := by
      rw [hw, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      have h1 : 1 / 2 ≤ ((wOf (D.ρ i) / (r : ℂ)) ^ n).re := by
        have := Complex.abs_re_le_norm ((wOf (D.ρ i) / (r : ℂ)) ^ n - 1)
        rw [Complex.sub_re, Complex.one_re] at this
        have := (abs_le.1 this).1
        linarith [hn i hi]
      have hh : (r : ℂ) * (wOf (D.ρ i) / (r : ℂ)) = wOf (D.ρ i) := hw.symm
      rw [← hw] at *
      nlinarith
    have hm0 : (0 : ℝ) ≤ D.m i := Nat.cast_nonneg _
    rw [Complex.sub_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left (by linarith) hm0
  have h1 : ∑ i ∈ S, (D.m i : ℝ) * (1 - wOf (D.ρ i) ^ n).re ≤ (∑ i ∈ S, (D.m i : ℝ)) - r ^ n / 2 := by
    calc ∑ i ∈ S, (D.m i : ℝ) * (1 - wOf (D.ρ i) ^ n).re
        ≤ ∑ i ∈ S, (D.m i : ℝ) * (1 - r ^ n / 2) := Finset.sum_le_sum hterm
      _ = (∑ i ∈ S, (D.m i : ℝ)) * (1 - r ^ n / 2) := by rw [Finset.sum_mul]
      _ ≤ (∑ i ∈ S, (D.m i : ℝ)) - r ^ n / 2 := by nlinarith
  have h2 := (D.tail_estimate S hq1 hSq n).2
  have h3 := le_abs_self (∑' i : {x // x ∉ S}, (D.m i.1 : ℝ) * (1 - wOf (D.ρ i.1) ^ n).re)
  linarith

/-- **Amplification, sub-exponential version.**  If for every `b > 1` there is `C` with `λ_n ≥ -C b^n` for all `n`
(i.e. `λ_n ≥ -e^{o(n)}`), then every zero has `Re ρ ≥ 1/2`. -/
theorem re_ge_half_of_subexp_lower {ι : Type*} (D : ZeroData ι)
    (hC : ∀ b : ℝ, 1 < b → ∃ C : ℝ, ∀ n : ℕ, -C * b ^ n ≤ D.lam n) :
    ∀ i, 1 / 2 ≤ (D.ρ i).re := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, hi₀⟩ := hcon
  obtain ⟨r, q, S, hq1, hqr, hSne, hSr, hSq⟩ := D.exists_dominant ⟨i₀, hi₀⟩
  have hr0 : 0 < r := by linarith
  set b : ℝ := (q + r) / 2 with hb
  have hb1 : 1 < b := by rw [hb]; linarith
  have hbr : b < r := by rw [hb]; linarith
  have hqb : q ≤ b := by rw [hb]; linarith
  obtain ⟨C, hCb⟩ := hC b hb1
  set T : ℝ := ∑' i, (D.m i : ℝ) / ‖D.ρ i‖ ^ 2 with hT
  have hT0 : 0 ≤ T := tsum_nonneg (fun i => by positivity)
  set M : ℝ := ∑ i ∈ S, (D.m i : ℝ) with hM
  have hM1 : 1 ≤ M := by
    obtain ⟨j, hj⟩ := hSne
    calc (1:ℝ) ≤ D.m j := by exact_mod_cast D.one_le_m j
      _ ≤ M := Finset.single_le_sum (f := fun i => (D.m i : ℝ)) (fun i _ => Nat.cast_nonneg _) hj
  let u : ι → ℂ := fun i => wOf (D.ρ i) / (r : ℂ)
  have hu : ∀ i ∈ S, ‖u i‖ = 1 := by
    intro i hi
    simp only [u, norm_div, hSr i hi, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact div_self hr0.ne'
  set B : ℝ := M + 2 * T + |C| with hB
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (eventually_lt_geom hb1.le hbr 2 B)
  obtain ⟨n, hn, hnear⟩ := exists_pow_near_one S u hu (ε := 1 / 2) (by norm_num) N₀
  have h1 := lam_upper_of_near D S hr0 hq1.le hSne hSr hSq n hnear
  have h2 := hCb n
  have h3 := hN₀ n hn.le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hy1 : (1 : ℝ) ≤ b ^ n := one_le_pow₀ hb1.le
  have hqn : q ^ n ≤ b ^ n := pow_le_pow_left₀ (by linarith) hqb n
  set x : ℝ := (n : ℝ) + 1 with hx
  set P : ℝ := x ^ 2 * b ^ n with hP
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have hnP : (n : ℝ) ≤ P := by
    calc (n : ℝ) ≤ x ^ 2 := by nlinarith
      _ ≤ P := le_mul_of_one_le_right (by positivity) hy1
  have hn2P : (n : ℝ) ^ 2 * q ^ n ≤ P := by
    have : (n : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
    calc (n : ℝ) ^ 2 * q ^ n ≤ x ^ 2 * b ^ n := by gcongr
      _ = P := rfl
  have hbP : b ^ n ≤ P := le_mul_of_one_le_left (by positivity) hx2
  have hP0 : 1 ≤ P := hy1.trans hbP
  have key : M + ((n : ℝ) + (n : ℝ) ^ 2 * q ^ n) * T + |C| * b ^ n ≤ B * P := by
    have hC0 : 0 ≤ |C| := abs_nonneg C
    have e1 : ((n : ℝ) + (n : ℝ) ^ 2 * q ^ n) * T ≤ (2 * P) * T :=
      mul_le_mul_of_nonneg_right (by linarith) hT0
    have e2 : |C| * b ^ n ≤ |C| * P := mul_le_mul_of_nonneg_left hbP hC0
    have e3 : M ≤ M * P := le_mul_of_one_le_right (by linarith) hP0
    rw [hB]; nlinarith
  have hCabs : -C * b ^ n ≥ -|C| * b ^ n := by
    have : -|C| ≤ -C := by linarith [le_abs_self C]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h3' : B * P < r ^ n / 2 := by
    simpa [hP, mul_assoc] using h3
  nlinarith

end RH.Plans.DoorDeBruijn.Li

namespace RH.Plans.DoorDeBruijn.Li

/-- **Li's criterion, easy direction, for abstract data:** if every `Re ρ = 1/2` then every `λ_n ≥ 0`. -/
theorem lam_nonneg_of_half {ι : Type*} (D : ZeroData ι) (h : ∀ i, (D.ρ i).re = 1 / 2) (n : ℕ) :
    0 ≤ D.lam n := by
  refine tsum_nonneg (fun i => mul_nonneg (Nat.cast_nonneg _) ?_)
  have hw : ‖wOf (D.ρ i)‖ = 1 := by
    have h1 := normSq_wOf (D.ne_zero i)
    rw [h i] at h1
    have : ‖wOf (D.ρ i)‖ ^ 2 = 1 := by rw [h1]; ring
    nlinarith [norm_nonneg (wOf (D.ρ i))]
  have h2 : ‖wOf (D.ρ i) ^ n‖ = 1 := by rw [norm_pow, hw, one_pow]
  have := Complex.abs_re_le_norm (wOf (D.ρ i) ^ n)
  rw [Complex.sub_re, Complex.one_re]
  have := (abs_le.1 this).2
  linarith

end RH.Plans.DoorDeBruijn.Li

namespace RH.Plans.DoorDeBruijn.LiXi

open RH.Thesis RH.Thesis.Xi

/-- ξ's zeros with multiplicity, as `ZeroData`. -/
noncomputable def xiZeroData : Li.ZeroData XiZeros where
  ρ u := u.val
  m u := (xiDivisor u.val).toNat
  ne_zero u := by
    intro h
    have := u.property
    rw [h, xi_zero] at this
    norm_num at this
  re_abs_le u := by
    have h := ((xi_zero_iff u.val).1 u.property).2
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  one_le_m u := by
    have h1 := one_le_ball_divisor (R := ‖u.val‖) u.property le_rfl
    have h2 := xiDivisor_eq_ball_divisor (R := ‖u.val‖) (z := u.val) le_rfl
    omega
  summable := by
    refine (xiZeros_summable_divisor_inv_sq).congr (fun u => ?_)
    have h1 := one_le_ball_divisor (R := ‖u.val‖) u.property le_rfl
    have h2 := xiDivisor_eq_ball_divisor (R := ‖u.val‖) (z := u.val) le_rfl
    have h3 : (xiDivisor u.val : ℝ) = (((xiDivisor u.val).toNat : ℕ) : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
    show (xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2 = (((xiDivisor u.val).toNat : ℕ) : ℝ) / ‖u.val‖ ^ 2
    rw [← h3]

/-- **The Keiper–Li coefficient** `λ_n = Σ_ρ m_ρ Re (1 - (1 - 1/ρ)^n)` over the zeros of ξ. -/
noncomputable def liCoeff (n : ℕ) : ℝ := xiZeroData.lam n

/-- **Amplification, for the thesis RH:** a polynomial lower bound on the Li coefficients is RH. -/
theorem thesisRH_of_li_poly_lower
    (hC : ∃ (C : ℝ) (K : ℕ), ∀ n : ℕ, -C * ((n : ℝ) + 1) ^ K ≤ liCoeff n) :
    RH.Thesis.RiemannHypothesis := by
  have h := Li.re_ge_half_of_poly_lower xiZeroData hC
  intro s hs
  have hxi : xi s = 0 := (xi_zero_iff s).2 hs
  have hxi' : xi (1 - s) = 0 := by rw [RH.Thesis.Reflection.xi_one_sub]; exact hxi
  have h1 : 1 / 2 ≤ s.re := h ⟨s, hxi⟩
  have h2 : 1 / 2 ≤ (1 - s).re := h ⟨1 - s, hxi'⟩
  rw [Complex.sub_re, Complex.one_re] at h2
  linarith

/-- **Amplification, Mathlib's `RiemannHypothesis`.** -/
theorem riemannHypothesis_of_li_poly_lower
    (hC : ∃ (C : ℝ) (K : ℕ), ∀ n : ℕ, -C * ((n : ℝ) + 1) ^ K ≤ liCoeff n) :
    _root_.RiemannHypothesis :=
  RH.Hub.leaf_iff_mathlibRH.1 (RH.Hub.leaf_iff_thesisRH.2 (thesisRH_of_li_poly_lower hC))

/-- **Li's criterion, easy direction:** RH ⇒ every `λ_n ≥ 0`. -/
theorem liCoeff_nonneg_of_thesisRH (h : RH.Thesis.RiemannHypothesis) (n : ℕ) : 0 ≤ liCoeff n :=
  Li.lam_nonneg_of_half xiZeroData (fun u => h u.val ((xi_zero_iff u.val).1 u.property)) n

/-- **RH ⟺ polynomial lower bound on `λ_n` ⟺ (all `λ_n ≥ 0`).** -/
theorem thesisRH_iff_li_poly_lower :
    RH.Thesis.RiemannHypothesis ↔ ∃ (C : ℝ) (K : ℕ), ∀ n : ℕ, -C * ((n : ℝ) + 1) ^ K ≤ liCoeff n :=
  ⟨fun h => ⟨0, 0, fun n => by simpa using liCoeff_nonneg_of_thesisRH h n⟩, thesisRH_of_li_poly_lower⟩

/-- **Sub-exponential amplification:** `λ_n ≥ -C_b b^n` for every `b > 1` (i.e. `λ_n ≥ -e^{o(n)}`) is RH. -/
theorem thesisRH_of_li_subexp_lower
    (hC : ∀ b : ℝ, 1 < b → ∃ C : ℝ, ∀ n : ℕ, -C * b ^ n ≤ liCoeff n) :
    RH.Thesis.RiemannHypothesis := by
  have h := Li.re_ge_half_of_subexp_lower xiZeroData hC
  intro s hs
  have hxi : xi s = 0 := (xi_zero_iff s).2 hs
  have hxi' : xi (1 - s) = 0 := by rw [RH.Thesis.Reflection.xi_one_sub]; exact hxi
  have h1 : 1 / 2 ≤ s.re := h ⟨s, hxi⟩
  have h2 : 1 / 2 ≤ (1 - s).re := h ⟨1 - s, hxi'⟩
  rw [Complex.sub_re, Complex.one_re] at h2
  linarith

theorem riemannHypothesis_of_li_subexp_lower
    (hC : ∀ b : ℝ, 1 < b → ∃ C : ℝ, ∀ n : ℕ, -C * b ^ n ≤ liCoeff n) :
    _root_.RiemannHypothesis :=
  RH.Hub.leaf_iff_mathlibRH.1 (RH.Hub.leaf_iff_thesisRH.2 (thesisRH_of_li_subexp_lower hC))

/-- **RH ⇔ `λ_n ≥ -e^{o(n)}`.**  (⇒: RH gives `λ_n ≥ 0`.) -/
theorem thesisRH_iff_li_subexp_lower :
    RH.Thesis.RiemannHypothesis ↔ ∀ b : ℝ, 1 < b → ∃ C : ℝ, ∀ n : ℕ, -C * b ^ n ≤ liCoeff n :=
  ⟨fun h _ _ => ⟨0, fun n => by simpa using liCoeff_nonneg_of_thesisRH h n⟩, thesisRH_of_li_subexp_lower⟩

end RH.Plans.DoorDeBruijn.LiXi
