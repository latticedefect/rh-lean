import V312Convexity

/-!
V312 (T2), (T3): width and variance guards, strict endpoint positivity and the
three-zone sign partition of the projected kernel `V298.ktilde` on the literal block
`V282.blk x w`, for `0 < x`, `w ≤ 16` and at least three block elements.

The finite two-moment sign lemma (`nodes_le`, `moment_pos_of_prefix`,
`moment_neg_of_prefix`, `two_moment_sign_lemma`) is a local reproof with the same
statement as the committed V306 `SC1Flip.lean` lemma; that module is not importable
under the two-module closure `ProjectedReader -> WindowLPFindings` used here.

Scope: kernel-side structure only. Interior lattice zeros are possible when the
block has four or more elements; they can occur only at the two zone boundaries.
-/

noncomputable section
open Finset

namespace DesertTargetAudit.V312

/-! ### Guards -/

theorem one_lt_w_of_three_le_card {x w : ℝ} (hx : 0 < x)
    (hcard : 3 ≤ (V282.blk x w).card) :
    1 < w := by
  have hc := card_blk x w
  have h1 : ⌈x⌉₊ + 2 < ⌈w * x⌉₊ := by omega
  have h2 : ((⌈x⌉₊ + 2 : ℕ) : ℝ) < w * x := Nat.lt_ceil.mp h1
  have h3 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  push_cast at h2
  by_contra h
  push_neg at h
  have h4 : w * x ≤ 1 * x := mul_le_mul_of_nonneg_right h hx.le
  linarith

theorem variance_pos_of_two_le_card {x w : ℝ} (hx : 0 < x)
    (hcard : 2 ≤ (V282.blk x w).card) :
    0 < V298.variance x w := by
  have hc := card_blk x w
  have hL : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx
  have hm : ⌈x⌉₊ ∈ V282.blk x w := (mem_blk_iff x w _).mpr ⟨le_rfl, by omega⟩
  have hn : ⌈x⌉₊ + 1 ∈ V282.blk x w := (mem_blk_iff x w _).mpr ⟨by omega, by omega⟩
  have hm0 : (0 : ℝ) < ((⌈x⌉₊ : ℕ) : ℝ) := by exact_mod_cast hL
  have hn0 : (0 : ℝ) < ((⌈x⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos ⌈x⌉₊
  exact V298.variance_pos_of_two hm hn hm0 hn0 (by omega)

theorem ktilde_eq_zero_of_card_le_two {x w : ℝ} (hx : 0 < x)
    (hcard : (V282.blk x w).card ≤ 2) {n : ℕ} (hn : n ∈ V282.blk x w) :
    V298.ktilde x w n = 0 := by
  have hc := card_blk x w
  have hL : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx
  have hnm := (mem_blk_iff x w n).mp hn
  by_cases h2 : (V282.blk x w).card = 2
  · have hblk : V282.blk x w = {⌈x⌉₊, ⌈x⌉₊ + 1} := by
      ext k
      rw [mem_blk_iff, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hv : 0 < V298.variance x w := variance_pos_of_two_le_card hx (by omega)
    have s0 := V298.ktilde_sum_zero w hx
    have s1 := V298.ktilde_log_moment_of_ne hv.ne'
    have hne : ⌈x⌉₊ ≠ ⌈x⌉₊ + 1 := by omega
    rw [hblk, Finset.sum_pair hne] at s0 s1
    have hL0 : (0 : ℝ) < ((⌈x⌉₊ : ℕ) : ℝ) := by exact_mod_cast hL
    have hlt : ((⌈x⌉₊ : ℕ) : ℝ) < ((⌈x⌉₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self ⌈x⌉₊
    have hlog := Real.log_lt_log hL0 hlt
    have h3 : V298.ktilde x w ⌈x⌉₊ *
        (Real.log ((⌈x⌉₊ : ℕ) : ℝ) - Real.log ((⌈x⌉₊ + 1 : ℕ) : ℝ)) = 0 := by
      linear_combination s1 - Real.log ((⌈x⌉₊ + 1 : ℕ) : ℝ) * s0
    have hk0 : V298.ktilde x w ⌈x⌉₊ = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact h
      · exfalso
        linarith
    have hk1 : V298.ktilde x w (⌈x⌉₊ + 1) = 0 := by linarith
    have hcases : n = ⌈x⌉₊ ∨ n = ⌈x⌉₊ + 1 := by omega
    rcases hcases with h | h
    · rw [h]
      exact hk0
    · rw [h]
      exact hk1
  · have hblk : V282.blk x w = {⌈x⌉₊} := by
      ext k
      rw [mem_blk_iff, Finset.mem_singleton]
      omega
    have s0 := V282.kW_sum_zero x w hx
    have e0 := V298.ell_sum_zero x w
    rw [hblk, Finset.sum_singleton] at s0 e0
    have hn' : n = ⌈x⌉₊ := by omega
    rw [hn']
    show V282.kW x w ⌈x⌉₊ - V298.b x w * V298.ell x w ⌈x⌉₊ = 0
    rw [s0, e0]
    ring

/-! ### The finite two-moment sign lemma (local reproof of the V306 statement) -/

theorem nodes_le {a c : ℕ} {z : ℕ → ℝ}
    (hz : ∀ i ∈ Icc a c, ∀ j ∈ Icc a c, i < j → z i < z j)
    {i j : ℕ} (hi : i ∈ Icc a c) (hj : j ∈ Icc a c) (hij : i ≤ j) : z i ≤ z j := by
  rcases hij.lt_or_eq with h | h
  · exact (hz i hi j hj h).le
  · rw [h]

/-- Nonpositive samples on the prefix `[a, q]`, positive samples after `q`: the moment
about the midpoint of the nodes `q`, `q + 1` is strictly positive. -/
theorem moment_pos_of_prefix {a c q : ℕ} {K z : ℕ → ℝ}
    (hz : ∀ i ∈ Icc a c, ∀ j ∈ Icc a c, i < j → z i < z j)
    (haq : a ≤ q) (hqc : q + 1 ≤ c)
    (hle : ∀ i ∈ Icc a c, i ≤ q → K i ≤ 0)
    (hpos : ∀ i ∈ Icc a c, q < i → 0 < K i) :
    0 < ∑ i ∈ Icc a c, K i * (z i - (z q + z (q + 1)) / 2) := by
  set t := (z q + z (q + 1)) / 2 with ht
  have hq : q ∈ Icc a c := Finset.mem_Icc.mpr ⟨haq, by omega⟩
  have hq1 : q + 1 ∈ Icc a c := Finset.mem_Icc.mpr ⟨by omega, hqc⟩
  have hc : c ∈ Icc a c := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hqq := hz q hq (q + 1) hq1 (Nat.lt_succ_self q)
  apply Finset.sum_pos'
  · intro i hi
    rcases le_or_gt i q with h | h
    · have h1 := hle i hi h
      have h2 : z i - t < 0 := by linarith [nodes_le hz hi hq h]
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2.le
    · have h1 := hpos i hi h
      have h2 : 0 < z i - t := by linarith [nodes_le hz hq1 hi (by omega : q + 1 ≤ i)]
      exact (mul_pos h1 h2).le
  · refine ⟨c, hc, ?_⟩
    have h1 := hpos c hc (by omega)
    have h2 : 0 < z c - t := by linarith [nodes_le hz hq1 hc hqc]
    exact mul_pos h1 h2

/-- Positive samples on the prefix `[a, p]`, nonpositive samples after `p`: the moment
about the midpoint of the nodes `p`, `p + 1` is strictly negative. -/
theorem moment_neg_of_prefix {a c p : ℕ} {K z : ℕ → ℝ}
    (hz : ∀ i ∈ Icc a c, ∀ j ∈ Icc a c, i < j → z i < z j)
    (hap : a ≤ p) (hpc : p + 1 ≤ c)
    (hpos : ∀ i ∈ Icc a c, i ≤ p → 0 < K i)
    (hle : ∀ i ∈ Icc a c, p < i → K i ≤ 0) :
    ∑ i ∈ Icc a c, K i * (z i - (z p + z (p + 1)) / 2) < 0 := by
  set t := (z p + z (p + 1)) / 2 with ht
  have hp : p ∈ Icc a c := Finset.mem_Icc.mpr ⟨hap, by omega⟩
  have hp1 : p + 1 ∈ Icc a c := Finset.mem_Icc.mpr ⟨by omega, hpc⟩
  have ha : a ∈ Icc a c := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hpp := hz p hp (p + 1) hp1 (Nat.lt_succ_self p)
  have hneg : 0 < ∑ i ∈ Icc a c, -(K i * (z i - t)) := by
    apply Finset.sum_pos'
    · intro i hi
      rcases le_or_gt i p with h | h
      · have h1 := hpos i hi h
        have h2 : z i - t < 0 := by linarith [nodes_le hz hi hp h]
        have := mul_neg_of_pos_of_neg h1 h2
        linarith
      · have h1 := hle i hi h
        have h2 : 0 < z i - t := by linarith [nodes_le hz hp1 hi (by omega : p + 1 ≤ i)]
        have := mul_nonpos_of_nonpos_of_nonneg h1 h2.le
        linarith
    · refine ⟨a, ha, ?_⟩
      have h1 := hpos a ha hap
      have h2 : z a - t < 0 := by linarith [nodes_le hz ha hp hap]
      have := mul_neg_of_pos_of_neg h1 h2
      linarith
  rw [Finset.sum_neg_distrib] at hneg
  linarith

/-- Finite two-moment sign lemma on the integer interval `Icc a c` with `a + 2 ≤ c`:
strictly increasing nodes in `D`, `G` strictly convex on `D`, and the two zero moments
force both endpoint samples positive and an interior sample negative. -/
theorem two_moment_sign_lemma {a c : ℕ} (hac : a + 2 ≤ c) {z : ℕ → ℝ} {G : ℝ → ℝ}
    {D : Set ℝ}
    (hz : ∀ i ∈ Icc a c, ∀ j ∈ Icc a c, i < j → z i < z j)
    (hmem : ∀ i ∈ Icc a c, z i ∈ D)
    (hconv : StrictConvexOn ℝ D G)
    (h0 : ∑ i ∈ Icc a c, G (z i) = 0)
    (h1 : ∑ i ∈ Icc a c, G (z i) * z i = 0) :
    0 < G (z a) ∧ 0 < G (z c) ∧ ∃ i ∈ Ioo a c, G (z i) < 0 := by
  have ha : a ∈ Icc a c := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hc : c ∈ Icc a c := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have ha1 : a + 1 ∈ Icc a c := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  -- convexity between nodes
  have hbetween : ∀ p ∈ Icc a c, ∀ q ∈ Icc a c, ∀ i ∈ Icc a c, p ≤ i → i ≤ q →
      G (z i) ≤ max (G (z p)) (G (z q)) := by
    intro p hp q hq i hi hpi hiq
    have hpq : p ≤ q := hpi.trans hiq
    apply hconv.convexOn.le_on_segment (hmem p hp) (hmem q hq)
    rw [segment_eq_Icc (nodes_le hz hp hq hpq)]
    exact ⟨nodes_le hz hp hi hpi, nodes_le hz hi hq hiq⟩
  -- the moment about any centre vanishes
  have hmom : ∀ t : ℝ, ∑ i ∈ Icc a c, G (z i) * (z i - t) = 0 := by
    intro t
    have hterm : ∀ i ∈ Icc a c, G (z i) * (z i - t) = G (z i) * z i - t * G (z i) :=
      fun i _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, h0, h1]
    ring
  -- not both endpoints nonpositive
  have hnot : ¬ (G (z a) ≤ 0 ∧ G (z c) ≤ 0) := by
    rintro ⟨hA, hC⟩
    have hall : ∀ i ∈ Icc a c, G (z i) ≤ 0 := fun i hi =>
      (hbetween a ha c hc i hi (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).trans
        (max_le hA hC)
    have hac' : z a < z c := hz a ha c hc (by omega)
    have hstrict : G (z (a + 1)) < 0 := by
      have hlt : G (z (a + 1)) < max (G (z a)) (G (z c)) := by
        apply hconv.lt_on_openSegment (hmem a ha) (hmem c hc) hac'.ne
        rw [openSegment_eq_Ioo hac']
        exact ⟨hz a ha (a + 1) ha1 (by omega), hz (a + 1) ha1 c hc (by omega)⟩
      exact lt_of_lt_of_le hlt (max_le hA hC)
    have hneg : 0 < ∑ i ∈ Icc a c, -G (z i) := by
      apply Finset.sum_pos'
      · intro i hi
        linarith [hall i hi]
      · exact ⟨a + 1, ha1, by linarith⟩
    rw [Finset.sum_neg_distrib, h0] at hneg
    norm_num at hneg
  -- left endpoint positive
  have hKa : 0 < G (z a) := by
    by_contra hA
    push_neg at hA
    have hC : 0 < G (z c) := by
      by_contra hC
      push_neg at hC
      exact hnot ⟨hA, hC⟩
    set T := (Icc a c).filter (fun i => G (z i) ≤ 0) with hT
    have hTne : T.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hA⟩⟩
    have hqT : T.max' hTne ∈ T := Finset.max'_mem T hTne
    obtain ⟨hqI, hKq⟩ := Finset.mem_filter.mp hqT
    have hqc : T.max' hTne + 1 ≤ c := by
      have hne : T.max' hTne ≠ c := fun h => by
        rw [h] at hKq
        linarith
      have := (Finset.mem_Icc.mp hqI).2
      omega
    have hle : ∀ i ∈ Icc a c, i ≤ T.max' hTne → G (z i) ≤ 0 := fun i hi hiq =>
      (hbetween a ha _ hqI i hi (Finset.mem_Icc.mp hi).1 hiq).trans (max_le hA hKq)
    have hpos : ∀ i ∈ Icc a c, T.max' hTne < i → 0 < G (z i) := by
      intro i hi hqi
      by_contra h
      push_neg at h
      have hle_q : i ≤ T.max' hTne := Finset.le_max' T i (Finset.mem_filter.mpr ⟨hi, h⟩)
      omega
    have := moment_pos_of_prefix (K := fun i => G (z i)) hz (Finset.mem_Icc.mp hqI).1 hqc
      hle hpos
    rw [hmom] at this
    exact lt_irrefl _ this
  -- right endpoint positive
  have hKc : 0 < G (z c) := by
    by_contra hC
    push_neg at hC
    set T := (Icc a c).filter (fun i => G (z i) ≤ 0) with hT
    have hTne : T.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hc, hC⟩⟩
    have hqT : T.min' hTne ∈ T := Finset.min'_mem T hTne
    obtain ⟨hqI, hKq⟩ := Finset.mem_filter.mp hqT
    have haq : a + 1 ≤ T.min' hTne := by
      have hne : T.min' hTne ≠ a := fun h => by
        rw [h] at hKq
        linarith
      have := (Finset.mem_Icc.mp hqI).1
      omega
    obtain ⟨p, hp⟩ : ∃ p, p + 1 = T.min' hTne := ⟨T.min' hTne - 1, by omega⟩
    have hpc : p + 1 ≤ c := by
      have := (Finset.mem_Icc.mp hqI).2
      omega
    have hpos : ∀ i ∈ Icc a c, i ≤ p → 0 < G (z i) := by
      intro i hi hip
      by_contra h
      push_neg at h
      have hle_q : T.min' hTne ≤ i := Finset.min'_le T i (Finset.mem_filter.mpr ⟨hi, h⟩)
      omega
    have hle : ∀ i ∈ Icc a c, p < i → G (z i) ≤ 0 := fun i hi hpi =>
      (hbetween _ hqI c hc i hi (by omega) (Finset.mem_Icc.mp hi).2).trans (max_le hKq hC)
    have := moment_neg_of_prefix (K := fun i => G (z i)) hz (by omega : a ≤ p) hpc hpos hle
    rw [hmom] at this
    exact lt_irrefl _ this
  -- an interior sample is negative
  refine ⟨hKa, hKc, ?_⟩
  by_contra hall
  push_neg at hall
  have hnn : ∀ i ∈ Icc a c, 0 ≤ G (z i) := by
    intro i hi
    obtain ⟨hai, hic⟩ := Finset.mem_Icc.mp hi
    rcases hai.lt_or_eq with h | h
    · rcases hic.lt_or_eq with h' | h'
      · exact hall i (Finset.mem_Ioo.mpr ⟨h, h'⟩)
      · rw [h']
        exact hKc.le
    · rw [← h]
      exact hKa.le
  have hpos : 0 < ∑ i ∈ Icc a c, G (z i) := Finset.sum_pos' hnn ⟨a, ha, hKa⟩
  rw [h0] at hpos
  exact lt_irrefl _ hpos

/-! ### (T2) endpoint positivity -/

theorem blk_eq_Icc_of_nonempty {x w : ℝ} (hne : (V282.blk x w).Nonempty) :
    V282.blk x w = Finset.Icc ⌈x⌉₊ (⌈w * x⌉₊ - 1) := by
  have h := ceil_lt_ceil_of_nonempty hne
  ext n
  rw [mem_blk_iff, Finset.mem_Icc]
  omega

theorem node_pos {x : ℝ} (hx : 0 < x) {n : ℕ} (h1 : ⌈x⌉₊ ≤ n) : (0 : ℝ) < (n : ℝ) := by
  have hL := Nat.ceil_pos.mpr hx
  have hn : 0 < n := by omega
  exact_mod_cast hn

theorem sum_profile_eq {x w : ℝ} (hx : 0 < x) (hne : (V282.blk x w).Nonempty)
    (g : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc ⌈x⌉₊ (⌈w * x⌉₊ - 1),
        ktildeLogProfile x w (Real.log (i : ℝ)) * g i =
      ∑ i ∈ V282.blk x w, V298.ktilde x w i * g i := by
  rw [blk_eq_Icc_of_nonempty hne]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hL := Nat.ceil_pos.mpr hx
  have h1 := (Finset.mem_Icc.mp hi).1
  have hi0 : 0 < i := by omega
  rw [ktilde_eq_ktildeLogProfile_log x w hi0]

theorem ktilde_endpoints_pos {x w : ℝ} (hx : 0 < x) (hw : w ≤ 16)
    (hcard : 3 ≤ (V282.blk x w).card) :
    0 < V298.ktilde x w ⌈x⌉₊ ∧
      0 < V298.ktilde x w (⌈w * x⌉₊ - 1) ∧
      ∃ m ∈ Finset.Ioo ⌈x⌉₊ (⌈w * x⌉₊ - 1), V298.ktilde x w m < 0 := by
  have hc := card_blk x w
  have hL1 : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx
  have hne : (V282.blk x w).Nonempty := Finset.card_pos.mp (by omega)
  have hac : ⌈x⌉₊ + 2 ≤ ⌈w * x⌉₊ - 1 := by omega
  have hv : 0 < V298.variance x w := variance_pos_of_two_le_card hx (by omega)
  have hz : ∀ i ∈ Finset.Icc ⌈x⌉₊ (⌈w * x⌉₊ - 1),
      ∀ j ∈ Finset.Icc ⌈x⌉₊ (⌈w * x⌉₊ - 1), i < j →
        Real.log (i : ℝ) < Real.log (j : ℝ) := by
    intro i hi j _ hij
    have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    exact Real.log_lt_log (node_pos hx (Finset.mem_Icc.mp hi).1) hij'
  have hmem : ∀ i ∈ Finset.Icc ⌈x⌉₊ (⌈w * x⌉₊ - 1),
      Real.log (i : ℝ) ∈ Set.Iio (Real.log (16 * (⌈x⌉₊ : ℝ))) := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    exact log_mem_Iio_of_lt_ceil hx hw (by omega) (by omega)
  have h0 : ∑ i ∈ Finset.Icc ⌈x⌉₊ (⌈w * x⌉₊ - 1),
      ktildeLogProfile x w (Real.log (i : ℝ)) = 0 := by
    have h := sum_profile_eq hx hne (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [h]
    exact V298.ktilde_sum_zero w hx
  have h1 : ∑ i ∈ Finset.Icc ⌈x⌉₊ (⌈w * x⌉₊ - 1),
      ktildeLogProfile x w (Real.log (i : ℝ)) * Real.log (i : ℝ) = 0 :=
    (sum_profile_eq hx hne (fun i => Real.log (i : ℝ))).trans
      (V298.ktilde_log_moment_of_ne hv.ne')
  have key : 0 < ktildeLogProfile x w (Real.log ((⌈x⌉₊ : ℕ) : ℝ)) ∧
      0 < ktildeLogProfile x w (Real.log ((⌈w * x⌉₊ - 1 : ℕ) : ℝ)) ∧
      ∃ i ∈ Finset.Ioo ⌈x⌉₊ (⌈w * x⌉₊ - 1),
        ktildeLogProfile x w (Real.log (i : ℝ)) < 0 :=
    two_moment_sign_lemma hac (z := fun i : ℕ => Real.log (i : ℝ)) hz hmem
      (ktildeLogProfile_strictConvexOn_Iio hx hne) h0 h1
  obtain ⟨hA, hC, n, hn, hneg⟩ := key
  have hn1 := (Finset.mem_Ioo.mp hn).1
  refine ⟨?_, ?_, n, hn, ?_⟩
  · rw [ktilde_eq_ktildeLogProfile_log x w hL1]
    exact hA
  · rw [ktilde_eq_ktildeLogProfile_log x w (by omega : 0 < ⌈w * x⌉₊ - 1)]
    exact hC
  · rw [ktilde_eq_ktildeLogProfile_log x w (by omega : 0 < n)]
    exact hneg

/-! ### Convexity between block nodes -/

theorem ktilde_le_max {x w : ℝ} (hx : 0 < x) (hw : w ≤ 16) {p n q : ℕ}
    (hp : ⌈x⌉₊ ≤ p) (hpn : p ≤ n) (hnq : n ≤ q) (hq : q ≤ ⌈w * x⌉₊ - 1) :
    V298.ktilde x w n ≤ max (V298.ktilde x w p) (V298.ktilde x w q) := by
  have hL := Nat.ceil_pos.mpr hx
  have hne : (V282.blk x w).Nonempty := ⟨p, (mem_blk_iff x w p).mpr ⟨hp, by omega⟩⟩
  have hconv := ktildeLogProfile_strictConvexOn_Iio (w := w) hx hne
  have hpq' : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpn.trans hnq
  have hpn' : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
  have hnq' : (n : ℝ) ≤ (q : ℝ) := by exact_mod_cast hnq
  have hmp := log_mem_Iio_of_lt_ceil hx hw (by omega : 0 < p) (by omega : p < ⌈w * x⌉₊)
  have hmq := log_mem_Iio_of_lt_ceil hx hw (by omega : 0 < q) (by omega : q < ⌈w * x⌉₊)
  have key : ktildeLogProfile x w (Real.log (n : ℝ)) ≤
      max (ktildeLogProfile x w (Real.log (p : ℝ))) (ktildeLogProfile x w (Real.log (q : ℝ))) := by
    apply hconv.convexOn.le_on_segment hmp hmq
    rw [segment_eq_Icc (Real.log_le_log (node_pos hx hp) hpq')]
    exact ⟨Real.log_le_log (node_pos hx hp) hpn',
      Real.log_le_log (node_pos hx (hp.trans hpn)) hnq'⟩
  rw [ktilde_eq_ktildeLogProfile_log x w (by omega : 0 < n),
    ktilde_eq_ktildeLogProfile_log x w (by omega : 0 < p),
    ktilde_eq_ktildeLogProfile_log x w (by omega : 0 < q)]
  exact key

theorem ktilde_lt_max {x w : ℝ} (hx : 0 < x) (hw : w ≤ 16) {p n q : ℕ}
    (hp : ⌈x⌉₊ ≤ p) (hpn : p < n) (hnq : n < q) (hq : q ≤ ⌈w * x⌉₊ - 1) :
    V298.ktilde x w n < max (V298.ktilde x w p) (V298.ktilde x w q) := by
  have hL := Nat.ceil_pos.mpr hx
  have hne : (V282.blk x w).Nonempty := ⟨p, (mem_blk_iff x w p).mpr ⟨hp, by omega⟩⟩
  have hconv := ktildeLogProfile_strictConvexOn_Iio (w := w) hx hne
  have hpq' : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpn.trans hnq
  have hpn' : (p : ℝ) < (n : ℝ) := by exact_mod_cast hpn
  have hnq' : (n : ℝ) < (q : ℝ) := by exact_mod_cast hnq
  have hmp := log_mem_Iio_of_lt_ceil hx hw (by omega : 0 < p) (by omega : p < ⌈w * x⌉₊)
  have hmq := log_mem_Iio_of_lt_ceil hx hw (by omega : 0 < q) (by omega : q < ⌈w * x⌉₊)
  have hlpq : Real.log (p : ℝ) < Real.log (q : ℝ) := Real.log_lt_log (node_pos hx hp) hpq'
  have key : ktildeLogProfile x w (Real.log (n : ℝ)) <
      max (ktildeLogProfile x w (Real.log (p : ℝ))) (ktildeLogProfile x w (Real.log (q : ℝ))) := by
    apply hconv.lt_on_openSegment hmp hmq hlpq.ne
    rw [openSegment_eq_Ioo hlpq]
    exact ⟨Real.log_lt_log (node_pos hx hp) hpn',
      Real.log_lt_log (node_pos hx (hp.trans hpn.le)) hnq'⟩
  rw [ktilde_eq_ktildeLogProfile_log x w (by omega : 0 < n),
    ktilde_eq_ktildeLogProfile_log x w (by omega : 0 < p),
    ktilde_eq_ktildeLogProfile_log x w (by omega : 0 < q)]
  exact key

/-! ### (T3) the three-zone sign partition -/

theorem ktilde_sign_zones {x w : ℝ} (hx : 0 < x) (hw : w ≤ 16)
    (hcard : 3 ≤ (V282.blk x w).card) :
    ∃ i j : ℕ,
      ⌈x⌉₊ ≤ i ∧ i + 1 < j ∧ j ≤ ⌈w * x⌉₊ - 1 ∧
      0 < V298.ktilde x w ⌈x⌉₊ ∧
      0 < V298.ktilde x w (⌈w * x⌉₊ - 1) ∧
      (∀ n ∈ Finset.Ico ⌈x⌉₊ i, 0 < V298.ktilde x w n) ∧
      (∀ n ∈ Finset.Icc ⌈x⌉₊ i, 0 ≤ V298.ktilde x w n) ∧
      (∀ n ∈ Finset.Ioo i j, V298.ktilde x w n < 0) ∧
      (∀ n ∈ Finset.Icc j (⌈w * x⌉₊ - 1), 0 ≤ V298.ktilde x w n) ∧
      (∀ n ∈ Finset.Ioc j (⌈w * x⌉₊ - 1), 0 < V298.ktilde x w n) := by
  obtain ⟨hKL, hKR, m, hm, hmneg⟩ := ktilde_endpoints_pos hx hw hcard
  obtain ⟨hLm, hmR⟩ := Finset.mem_Ioo.mp hm
  set S := (Finset.Icc ⌈x⌉₊ (⌈w * x⌉₊ - 1)).filter (fun n => V298.ktilde x w n < 0)
    with hS
  have hSne : S.Nonempty :=
    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hLm.le, hmR.le⟩, hmneg⟩⟩
  have hminS : S.min' hSne ∈ S := Finset.min'_mem S hSne
  have hmaxS : S.max' hSne ∈ S := Finset.max'_mem S hSne
  obtain ⟨hminI, hminneg0⟩ := Finset.mem_filter.mp hminS
  obtain ⟨hmaxI, hmaxneg0⟩ := Finset.mem_filter.mp hmaxS
  have hminneg : V298.ktilde x w (S.min' hSne) < 0 := hminneg0
  have hmaxneg : V298.ktilde x w (S.max' hSne) < 0 := hmaxneg0
  obtain ⟨hmin1, hmin2⟩ := Finset.mem_Icc.mp hminI
  obtain ⟨hmax1, hmax2⟩ := Finset.mem_Icc.mp hmaxI
  have hminmax : S.min' hSne ≤ S.max' hSne := Finset.min'_le S _ hmaxS
  have hminL : ⌈x⌉₊ < S.min' hSne := by
    rcases hmin1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hminneg
      linarith
  have hmaxR : S.max' hSne < ⌈w * x⌉₊ - 1 := by
    rcases hmax2.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h] at hmaxneg
      linarith
  have hnn_left : ∀ n, ⌈x⌉₊ ≤ n → n < S.min' hSne → 0 ≤ V298.ktilde x w n := by
    intro n h1 h2
    by_contra h
    push_neg at h
    have hle : S.min' hSne ≤ n :=
      Finset.min'_le S n (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, h⟩)
    omega
  have hnn_right : ∀ n, S.max' hSne < n → n ≤ ⌈w * x⌉₊ - 1 →
      0 ≤ V298.ktilde x w n := by
    intro n h1 h2
    by_contra h
    push_neg at h
    have hle : n ≤ S.max' hSne :=
      Finset.le_max' S n (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, h⟩)
    omega
  refine ⟨S.min' hSne - 1, S.max' hSne + 1, by omega, by omega, by omega, hKL, hKR,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
    have hn0 := hnn_left n h1 (by omega)
    have hi0 := hnn_left (S.min' hSne - 1) (by omega) (by omega)
    have hlt := ktilde_lt_max hx hw (p := n) (n := S.min' hSne - 1) (q := S.min' hSne)
      h1 h2 (by omega) hmin2
    rcases hn0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hmx : max (V298.ktilde x w n) (V298.ktilde x w (S.min' hSne)) ≤ 0 :=
        max_le (by linarith) hminneg.le
      linarith
  · intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    exact hnn_left n h1 (by omega)
  · intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hn
    have hle := ktilde_le_max hx hw (p := S.min' hSne) (n := n) (q := S.max' hSne)
      hmin1 (by omega) (by omega) hmax2
    exact lt_of_le_of_lt hle (max_lt hminneg hmaxneg)
  · intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    exact hnn_right n (by omega) h2
  · intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
    have hn0 := hnn_right n (by omega) h2
    have hj0 := hnn_right (S.max' hSne + 1) (by omega) (by omega)
    have hlt := ktilde_lt_max hx hw (p := S.max' hSne) (n := S.max' hSne + 1) (q := n)
      hmax1 (by omega) h1 h2
    rcases hn0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hmx : max (V298.ktilde x w (S.max' hSne)) (V298.ktilde x w n) ≤ 0 :=
        max_le hmaxneg.le (by linarith)
      linarith

theorem ktilde_sign_card_three {x w : ℝ} (hx : 0 < x) (hw : w ≤ 16)
    (hcard : (V282.blk x w).card = 3) :
    0 < V298.ktilde x w ⌈x⌉₊ ∧
      V298.ktilde x w (⌈x⌉₊ + 1) < 0 ∧
      0 < V298.ktilde x w (⌈x⌉₊ + 2) := by
  have hc := card_blk x w
  obtain ⟨i, j, h1, h2, h3, hKL, hKR, _, _, hmid, _, _⟩ :=
    ktilde_sign_zones hx hw (by omega : 3 ≤ (V282.blk x w).card)
  have hR : ⌈w * x⌉₊ - 1 = ⌈x⌉₊ + 2 := by omega
  rw [hR] at hKR
  exact ⟨hKL, hmid (⌈x⌉₊ + 1) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩), hKR⟩

end DesertTargetAudit.V312
