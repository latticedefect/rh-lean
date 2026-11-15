import SC1Endpoint

/-!
V306 Stage B (source candidate; discharges the Stage A positivity hypothesis `hK`;
closes no RH node: `SC1 sigma` remains an open arithmetic estimate).

Objects: the frozen Stage A module `SC1Endpoint` (definitions `m`, `N`, `dK`,
`Flip`, `SC1`, the conditional endpoints), the V298 projected kernel
`V298.ktilde x w n = V282.kW x w n - V298.b x w * V298.ell x w n` with
`V282.kW x w a = (∑_{n ∈ blk} n^(-1/2) - √a ∑_{n ∈ blk} 1/n) / a`, and the two exact
zero moments `V298.ktilde_sum_zero`, `V298.ktilde_log_moment`.

Contents.
* `halfMass`, `recipMass`, `F`: the continuous profile
  `F z = h e^{-z} - H e^{-z/2} - b (z - μ)` with `ktilde_eq_F_log : ktilde x w n = F x w (log n)`
  for every `n > 0` (no block hypothesis).
* `F_strictConvexOn`: `F x w` is strictly convex on `Iio (log (4 * x))` for every real
  `x ≥ 256`, `w ∈ {2, 4}`: `deriv^[2] F z = e^{-z/2} (h e^{-z/2} - H/4) > 0` because
  `√x · H ≤ h` (termwise `√x / n ≤ n^(-1/2)` on the block), `H > 0`, and `e^{z/2} < 2√x`.
* `two_moment_sign_lemma`: finite statement on an integer interval `Icc a c`, `a + 2 ≤ c`,
  with strictly increasing nodes `z` in a set `D`, a strictly convex `G` on `D` and the
  two zero moments `∑ G (z i) = 0`, `∑ G (z i) * z i = 0`: both endpoint samples are
  positive and some interior sample is negative. Proof: the moment about any centre `t`
  vanishes; a nonpositive endpoint would make the nonpositive samples a prefix (or
  suffix) by convexity of sublevel sets, and the moment about the midpoint between the
  last nonpositive node and the next node would be strictly signed.
* `ktilde_diff_single_sign`: for every real `x ≥ 256` and `w ∈ {2, 4}`,
  `0 < ktilde x w (m x)`, `0 < ktilde x w (N x w)` and `∃ k, Flip x w k`. The flip index
  is the least `n ∈ Ico m N` with nonnegative adjacent slope
  `slope n = (K (n+1) - K n) / (log (n+1) - log n)`; the slopes are strictly increasing
  by `StrictConvexOn.slope_strict_mono_adjacent`, and the endpoint signs with an
  interior negative sample force `slope m < 0` and some `slope n₂ > 0`. No step assumes
  anything about the magnitudes `|dK|`.
* `oneSidedProjectedTwoWidthBound_of_SC1`, `riemannHypothesis_of_SC1`: the Stage A
  endpoints with `hK` discharged; conditional on `SC1 sigma` alone.
-/

noncomputable section
open Finset

namespace DesertTargetAudit.V306

/-! ### The continuous profile -/

/-- `h = ∑_{n ∈ blk} n^(-1/2)`, literally the first sum inside `V282.kW`. -/
def halfMass (x w : ℝ) : ℝ := ∑ n ∈ V282.blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))

/-- `H = ∑_{n ∈ blk} 1/n`, literally the second sum inside `V282.kW`. -/
def recipMass (x w : ℝ) : ℝ := ∑ n ∈ V282.blk x w, (1 : ℝ) / n

/-- `F z = h e^{-z} - H e^{-z/2} - b (z - μ)`; `ktilde x w n = F x w (log n)`. -/
def F (x w : ℝ) (z : ℝ) : ℝ :=
  halfMass x w * Real.exp (-z) - recipMass x w * Real.exp (-z / 2) -
    V298.b x w * (z - V298.logMean x w)

/-- Adjacent divided difference of the kernel in `log n`. -/
def slope (x w : ℝ) (n : ℕ) : ℝ :=
  (V298.ktilde x w (n + 1) - V298.ktilde x w n) /
    (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))

theorem ktilde_eq_F_log (x w : ℝ) {n : ℕ} (hn : 0 < n) :
    V298.ktilde x w n = F x w (Real.log (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have h1 : Real.exp (-Real.log (n : ℝ)) = ((n : ℝ))⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hn0]
  have h2 : Real.exp (-Real.log (n : ℝ) / 2) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [neg_div, ← Real.log_sqrt hn0.le, Real.exp_neg, Real.exp_log hs0]
  simp only [F, V298.ktilde, V282.kW, V298.ell, halfMass, recipMass, h1, h2]
  rw [← Real.sqrt_div_self]
  ring

/-! ### Block bookkeeping for `x ≥ 256` -/

theorem m_add_two_le_N {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    m x + 2 ≤ N x w := by
  have hx0 : 0 < x := by linarith
  have hwx := wx_pos hx0 hw
  have hw2 : 2 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  have hm : (m x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  have h2x : 2 * x ≤ w * x := mul_le_mul_of_nonneg_right hw2 hx0.le
  have hlt : m x + 2 < ⌈w * x⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
  have := N_add_one hwx
  omega

theorem mem_Icc_props {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {n : ℕ}
    (hn : n ∈ Icc (m x) (N x w)) : x ≤ n ∧ (n : ℝ) < w * x := by
  have hx0 : 0 < x := by linarith
  exact (V282.mem_blk x w n).mp
    (mem_blk_of_le_le (wx_pos hx0 hw) (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)

theorem node_pos {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {n : ℕ}
    (hn : n ∈ Icc (m x) (N x w)) : (0 : ℝ) < n :=
  lt_of_lt_of_le (by linarith) (mem_Icc_props hx hw hn).1

theorem node_lt {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    ∀ i ∈ Icc (m x) (N x w), ∀ j ∈ Icc (m x) (N x w), i < j →
      Real.log (i : ℝ) < Real.log (j : ℝ) :=
  fun i hi _ _ hij => Real.log_lt_log (node_pos hx hw hi) (by exact_mod_cast hij)

theorem node_mem {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    ∀ i ∈ Icc (m x) (N x w), Real.log (i : ℝ) ∈ Set.Iio (Real.log (4 * x)) := by
  intro i hi
  have hx0 : 0 < x := by linarith
  have hw4 : w ≤ 4 := by rcases hw with rfl | rfl <;> norm_num
  have h4 : w * x ≤ 4 * x := mul_le_mul_of_nonneg_right hw4 hx0.le
  exact Real.log_lt_log (node_pos hx hw hi) (lt_of_lt_of_le (mem_Icc_props hx hw hi).2 h4)

theorem ktilde_eq_F_log_of_mem {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {i : ℕ}
    (hi : i ∈ Icc (m x) (N x w)) : V298.ktilde x w i = F x w (Real.log (i : ℝ)) :=
  ktilde_eq_F_log x w (by exact_mod_cast node_pos hx hw hi)

/-! ### Strict convexity of the profile -/

theorem recipMass_pos {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) : 0 < recipMass x w := by
  have hx0 : 0 < x := by linarith
  have hwx := wx_pos hx0 hw
  have hmN := m_add_two_le_N hx hw
  have hm : m x ∈ V282.blk x w := mem_blk_of_le_le hwx le_rfl (by omega)
  exact Finset.sum_pos (fun n hn => one_div_pos.mpr (V282.pos_of_mem_blk hx0 hn)) ⟨m x, hm⟩

theorem sqrt_mul_recipMass_le {x : ℝ} (w : ℝ) (hx : 256 ≤ x) :
    Real.sqrt x * recipMass x w ≤ halfMass x w := by
  have hx0 : 0 < x := by linarith
  unfold recipMass halfMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hxn : x ≤ n := ((V282.mem_blk x w n).mp hn).1
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hx0 hxn
  rw [Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_div_self, mul_one_div]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hxn) hn0.le

theorem F_hasDerivAt (x w z : ℝ) :
    HasDerivAt (F x w)
      (-(halfMass x w) * Real.exp (-z) + recipMass x w / 2 * Real.exp (-z / 2) - V298.b x w)
      z := by
  have h1 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (Real.exp (-z) * (-1)) z :=
    (hasDerivAt_neg' z).exp
  have h2 : HasDerivAt (fun z : ℝ => Real.exp (-z / 2)) (Real.exp (-z / 2) * (-1 / 2)) z :=
    ((hasDerivAt_neg' z).div_const 2).exp
  have h3 : HasDerivAt (fun z : ℝ => V298.b x w * (z - V298.logMean x w)) (V298.b x w * 1) z :=
    ((hasDerivAt_id' z).sub_const _).const_mul _
  have key := ((h1.const_mul (halfMass x w)).sub (h2.const_mul (recipMass x w))).sub h3
  refine key.congr_deriv ?_
  ring

theorem deriv_F (x w : ℝ) :
    deriv (F x w) = fun z =>
      -(halfMass x w) * Real.exp (-z) + recipMass x w / 2 * Real.exp (-z / 2) - V298.b x w :=
  funext fun z => (F_hasDerivAt x w z).deriv

theorem deriv2_F (x w z : ℝ) :
    deriv^[2] (F x w) z =
      Real.exp (-z / 2) * (halfMass x w * Real.exp (-z / 2) - recipMass x w / 4) := by
  have h1 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (Real.exp (-z) * (-1)) z :=
    (hasDerivAt_neg' z).exp
  have h2 : HasDerivAt (fun z : ℝ => Real.exp (-z / 2)) (Real.exp (-z / 2) * (-1 / 2)) z :=
    ((hasDerivAt_neg' z).div_const 2).exp
  have key := ((h1.const_mul (-(halfMass x w))).add
    (h2.const_mul (recipMass x w / 2))).sub_const (V298.b x w)
  have hd : deriv (fun z => -(halfMass x w) * Real.exp (-z) +
      recipMass x w / 2 * Real.exp (-z / 2) - V298.b x w) z =
      -(halfMass x w) * (Real.exp (-z) * (-1)) +
        recipMass x w / 2 * (Real.exp (-z / 2) * (-1 / 2)) := key.deriv
  have hexp : Real.exp (-z) = Real.exp (-z / 2) * Real.exp (-z / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  show deriv (deriv (F x w)) z = _
  rw [deriv_F, hd, hexp]
  ring

theorem deriv2_F_pos {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {z : ℝ}
    (hz : z < Real.log (4 * x)) : 0 < deriv^[2] (F x w) z := by
  have hx0 : 0 < x := by linarith
  have hH := recipMass_pos hx hw
  have hhH := sqrt_mul_recipMass_le w hx
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  rw [deriv2_F]
  set u := Real.exp (-z / 2) with hu
  set v := Real.exp (z / 2) with hv
  have hu0 : 0 < u := Real.exp_pos _
  have hv0 : 0 < v := Real.exp_pos _
  have huv : u * v = 1 := by
    rw [hu, hv, ← Real.exp_add]
    have : -z / 2 + z / 2 = 0 := by ring
    rw [this, Real.exp_zero]
  have hv2 : v * v < 4 * x := by
    rw [hv, ← Real.exp_add]
    have : z / 2 + z / 2 = z := by ring
    rw [this]
    calc Real.exp z < Real.exp (Real.log (4 * x)) := Real.exp_lt_exp.mpr hz
      _ = 4 * x := Real.exp_log (by linarith)
  have hv' : v < 2 * Real.sqrt x := by
    by_contra h
    push_neg at h
    have : (2 * Real.sqrt x) * (2 * Real.sqrt x) ≤ v * v :=
      mul_le_mul h h (by positivity) hv0.le
    nlinarith
  have hsu : 1 / 2 < Real.sqrt x * u := by
    have := mul_lt_mul_of_pos_left hv' hu0
    rw [huv] at this
    linarith
  have hhu : recipMass x w / 4 < halfMass x w * u := by
    calc recipMass x w / 4 < recipMass x w * (1 / 2) := by linarith
      _ ≤ recipMass x w * (Real.sqrt x * u) := mul_le_mul_of_nonneg_left hsu.le hH.le
      _ = (Real.sqrt x * recipMass x w) * u := by ring
      _ ≤ halfMass x w * u := mul_le_mul_of_nonneg_right hhH hu0.le
  exact mul_pos hu0 (by linarith)

/-- Strict convexity of the profile on the open half-line containing every node
`log n`, `n < w * x ≤ 4 * x`. -/
theorem F_strictConvexOn {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    StrictConvexOn ℝ (Set.Iio (Real.log (4 * x))) (F x w) := by
  apply strictConvexOn_of_deriv2_pos (convex_Iio _)
  · exact fun z _ => (F_hasDerivAt x w z).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Iio] at hz
    exact deriv2_F_pos hx hw hz

/-! ### The finite two-moment sign lemma -/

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

/-! ### Endpoint signs of the kernel -/

/-- Both endpoint kernel values are positive and some interior kernel value is negative,
for every real `x ≥ 256` and `w ∈ {2, 4}`. -/
theorem ktilde_endpoint_signs {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    0 < V298.ktilde x w (m x) ∧ 0 < V298.ktilde x w (N x w) ∧
      ∃ n ∈ Ioo (m x) (N x w), V298.ktilde x w n < 0 := by
  have hx0 : 0 < x := by linarith
  have hwx := wx_pos hx0 hw
  have hmN := m_add_two_le_N hx hw
  have hsum : ∀ g : ℕ → ℝ,
      ∑ i ∈ Icc (m x) (N x w), F x w (Real.log (i : ℝ)) * g i =
        ∑ i ∈ V282.blk x w, V298.ktilde x w i * g i := by
    intro g
    rw [blk_eq_Icc hwx]
    exact Finset.sum_congr rfl (fun i hi => by rw [ktilde_eq_F_log_of_mem hx hw hi])
  have h0 : ∑ i ∈ Icc (m x) (N x w), F x w (Real.log (i : ℝ)) = 0 := by
    have := hsum (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    exact V298.ktilde_sum_zero w hx0
  have h1 : ∑ i ∈ Icc (m x) (N x w), F x w (Real.log (i : ℝ)) * Real.log (i : ℝ) = 0 := by
    rw [hsum (fun i => Real.log (i : ℝ))]
    exact V298.ktilde_log_moment hx hw
  obtain ⟨hA, hC, n, hn, hneg⟩ := two_moment_sign_lemma hmN (node_lt hx hw) (node_mem hx hw)
    (F_strictConvexOn hx hw) h0 h1
  have hm : m x ∈ Icc (m x) (N x w) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hN : N x w ∈ Icc (m x) (N x w) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hnI : n ∈ Icc (m x) (N x w) := by
    obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hn
    exact Finset.mem_Icc.mpr ⟨h1.le, h2.le⟩
  rw [← ktilde_eq_F_log_of_mem hx hw hm] at hA
  rw [← ktilde_eq_F_log_of_mem hx hw hN] at hC
  rw [← ktilde_eq_F_log_of_mem hx hw hnI] at hneg
  exact ⟨hA, hC, n, hn, hneg⟩

/-! ### Adjacent slopes and the flip index -/

theorem log_succ_sub_pos {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {n : ℕ}
    (hn : n ∈ Icc (m x) (N x w)) :
    0 < Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
  have h : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have := Real.log_lt_log (node_pos hx hw hn) h
  linarith

theorem ktilde_succ_sub {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {n : ℕ}
    (hn : n ∈ Icc (m x) (N x w)) :
    V298.ktilde x w (n + 1) - V298.ktilde x w n =
      slope x w n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
  unfold slope
  rw [div_mul_cancel₀ _ (log_succ_sub_pos hx hw hn).ne']

theorem dK_eq_slope {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {n : ℕ}
    (hn : n ∈ Icc (m x) (N x w)) :
    dK x w n = -(slope x w n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))) := by
  rw [dK, ← ktilde_succ_sub hx hw hn]
  ring

theorem dK_pos_of_slope_neg {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {n : ℕ}
    (hn : n ∈ Icc (m x) (N x w)) (hs : slope x w n < 0) : 0 < dK x w n := by
  rw [dK_eq_slope hx hw hn]
  have := mul_pos (neg_pos.mpr hs) (log_succ_sub_pos hx hw hn)
  linarith

theorem dK_nonpos_of_slope_nonneg {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {n : ℕ}
    (hn : n ∈ Icc (m x) (N x w)) (hs : 0 ≤ slope x w n) : dK x w n ≤ 0 := by
  rw [dK_eq_slope hx hw hn]
  have := mul_nonneg hs (log_succ_sub_pos hx hw hn).le
  linarith

theorem dK_neg_of_slope_pos {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {n : ℕ}
    (hn : n ∈ Icc (m x) (N x w)) (hs : 0 < slope x w n) : dK x w n < 0 := by
  rw [dK_eq_slope hx hw hn]
  have := mul_pos hs (log_succ_sub_pos hx hw hn)
  linarith

/-- Three consecutive nodes: the adjacent slopes strictly increase (three-chord lemma for
the strictly convex profile). -/
theorem slope_lt_succ {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {n : ℕ}
    (hn : m x ≤ n) (hn2 : n + 1 + 1 ≤ N x w) : slope x w n < slope x w (n + 1) := by
  have h0 : n ∈ Icc (m x) (N x w) := Finset.mem_Icc.mpr ⟨hn, by omega⟩
  have h1 : n + 1 ∈ Icc (m x) (N x w) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h2 : n + 1 + 1 ∈ Icc (m x) (N x w) := Finset.mem_Icc.mpr ⟨by omega, hn2⟩
  have key := (F_strictConvexOn hx hw).slope_strict_mono_adjacent (node_mem hx hw _ h0)
    (node_mem hx hw _ h2) (node_lt hx hw _ h0 _ h1 (by omega)) (node_lt hx hw _ h1 _ h2 (by omega))
  unfold slope
  rw [ktilde_eq_F_log_of_mem hx hw h0, ktilde_eq_F_log_of_mem hx hw h1,
    ktilde_eq_F_log_of_mem hx hw h2]
  exact key

/-- Strict monotonicity of the adjacent slopes on `Ico m N`. -/
theorem slope_lt {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {n n' : ℕ}
    (hn : m x ≤ n) (hnn' : n < n') (hn' : n' < N x w) : slope x w n < slope x w n' := by
  induction n' with
  | zero => omega
  | succ k ih =>
    by_cases h : n < k
    · exact (ih h (by omega)).trans (slope_lt_succ hx hw (by omega) (by omega))
    · have hnk : n = k := by omega
      subst hnk
      exact slope_lt_succ hx hw hn (by omega)

theorem ktilde_le_of_slopes_nonneg {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {p q : ℕ}
    (hp : m x ≤ p) (hq : q ≤ N x w) (hs : ∀ n ∈ Ico p q, 0 ≤ slope x w n) :
    ∀ d, p + d ≤ q → V298.ktilde x w p ≤ V298.ktilde x w (p + d) := by
  intro d
  induction d with
  | zero =>
    intro _
    simp
  | succ d ih =>
    intro hd
    have hk : p + d ∈ Icc (m x) (N x w) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1 := ih (by omega)
    have h2 := ktilde_succ_sub hx hw hk
    have h3 := mul_nonneg (hs (p + d) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      (log_succ_sub_pos hx hw hk).le
    show V298.ktilde x w p ≤ V298.ktilde x w (p + d + 1)
    linarith

theorem ktilde_le_of_slopes_nonpos {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {p q : ℕ}
    (hp : m x ≤ p) (hq : q ≤ N x w) (hs : ∀ n ∈ Ico p q, slope x w n ≤ 0) :
    ∀ d, p + d ≤ q → V298.ktilde x w (p + d) ≤ V298.ktilde x w p := by
  intro d
  induction d with
  | zero =>
    intro _
    simp
  | succ d ih =>
    intro hd
    have hk : p + d ∈ Icc (m x) (N x w) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1 := ih (by omega)
    have h2 := ktilde_succ_sub hx hw hk
    have h3 := mul_nonpos_of_nonpos_of_nonneg (hs (p + d) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      (log_succ_sub_pos hx hw hk).le
    show V298.ktilde x w (p + d + 1) ≤ V298.ktilde x w p
    linarith

theorem exists_slope_neg {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {n₀ : ℕ}
    (hn₀ : n₀ ∈ Ioo (m x) (N x w)) (hneg : V298.ktilde x w n₀ < 0)
    (hKm : 0 < V298.ktilde x w (m x)) : ∃ n ∈ Ico (m x) n₀, slope x w n < 0 := by
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hn₀
  have := ktilde_le_of_slopes_nonneg hx hw le_rfl h2.le h (n₀ - m x) (by omega)
  have hd : m x + (n₀ - m x) = n₀ := by omega
  rw [hd] at this
  linarith

theorem exists_slope_pos {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {n₀ : ℕ}
    (hn₀ : n₀ ∈ Ioo (m x) (N x w)) (hneg : V298.ktilde x w n₀ < 0)
    (hKN : 0 < V298.ktilde x w (N x w)) : ∃ n ∈ Ico n₀ (N x w), 0 < slope x w n := by
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hn₀
  have := ktilde_le_of_slopes_nonpos hx hw h1.le le_rfl h (N x w - n₀) (by omega)
  have hd : n₀ + (N x w - n₀) = N x w := by omega
  rw [hd] at this
  linarith

/-- The flip index exists: the least `n ∈ Ico m N` with `0 ≤ slope n`. A two-point
minimum tie `dK k = 0` is allowed by `Flip`. -/
theorem exists_flip {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    (hKm : 0 < V298.ktilde x w (m x)) (hKN : 0 < V298.ktilde x w (N x w)) {n₀ : ℕ}
    (hn₀ : n₀ ∈ Ioo (m x) (N x w)) (hneg : V298.ktilde x w n₀ < 0) : ∃ k, Flip x w k := by
  obtain ⟨hm₀, h₀N⟩ := Finset.mem_Ioo.mp hn₀
  obtain ⟨n₁, hn₁, hs₁⟩ := exists_slope_neg hx hw hn₀ hneg hKm
  obtain ⟨n₂, hn₂, hs₂⟩ := exists_slope_pos hx hw hn₀ hneg hKN
  obtain ⟨hmn₁, hn₁₀⟩ := Finset.mem_Ico.mp hn₁
  obtain ⟨hn₀₂, hn₂N⟩ := Finset.mem_Ico.mp hn₂
  have hsm : slope x w (m x) < 0 := by
    rcases hmn₁.lt_or_eq with h | h
    · exact (slope_lt hx hw le_rfl h (by omega)).trans hs₁
    · rw [h]
      exact hs₁
  set T := (Ico (m x) (N x w)).filter (fun n => 0 ≤ slope x w n) with hT
  have hTne : T.Nonempty :=
    ⟨n₂, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hn₂N⟩, hs₂.le⟩⟩
  refine ⟨T.min' hTne, ?_⟩
  have hkT := Finset.min'_mem T hTne
  obtain ⟨hkI, hsk⟩ := Finset.mem_filter.mp hkT
  obtain ⟨hmk, hkN⟩ := Finset.mem_Ico.mp hkI
  have hmk' : m x < T.min' hTne := by
    rcases hmk.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hsk
      linarith
  unfold Flip
  refine ⟨hmk', hkN, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hmn, hnk⟩ := Finset.mem_Ico.mp hn
    have hnI : n ∈ Icc (m x) (N x w) := Finset.mem_Icc.mpr ⟨hmn, by omega⟩
    apply dK_pos_of_slope_neg hx hw hnI
    by_contra hs
    push_neg at hs
    have hle : T.min' hTne ≤ n :=
      Finset.min'_le T n (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hmn, by omega⟩, hs⟩)
    omega
  · exact dK_nonpos_of_slope_nonneg hx hw (Finset.mem_Icc.mpr ⟨hmk, hkN.le⟩) hsk
  · intro n hn
    obtain ⟨hkn, hnN⟩ := Finset.mem_Ioo.mp hn
    have hnI : n ∈ Icc (m x) (N x w) := Finset.mem_Icc.mpr ⟨by omega, hnN.le⟩
    apply dK_neg_of_slope_pos hx hw hnI
    exact lt_of_le_of_lt hsk (slope_lt hx hw hmk hkn hnN)

/-! ### Stage B endpoints -/

/-- Stage B: for every real `x ≥ 256` and `w ∈ {2, 4}`, both endpoint kernel values are
positive and a flip index exists. -/
theorem ktilde_diff_single_sign {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    0 < V298.ktilde x w (m x) ∧ 0 < V298.ktilde x w (N x w) ∧ ∃ k, Flip x w k := by
  obtain ⟨hKm, hKN, n₀, hn₀, hneg⟩ := ktilde_endpoint_signs hx hw
  exact ⟨hKm, hKN, exists_flip hx hw hKm hKN hn₀ hneg⟩

/-- The flip index is unique (existence from Stage B, uniqueness from Stage A). -/
theorem existsUnique_flip {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    ∃! k, Flip x w k := by
  obtain ⟨k, hk⟩ := (ktilde_diff_single_sign hx hw).2.2
  exact ⟨k, hk, fun k' hk' => Flip_unique hk' hk⟩

/-- The exact shape of the Stage A hypothesis `hK`. -/
theorem ktilde_endpoints_pos : ∀ x : ℝ, 256 ≤ x → ∀ w : ℝ, (w = 2 ∨ w = 4) →
    0 < V298.ktilde x w (m x) ∧ 0 < V298.ktilde x w (N x w) :=
  fun _ hx _ hw => ⟨(ktilde_diff_single_sign hx hw).1, (ktilde_diff_single_sign hx hw).2.1⟩

/-- `SC1 sigma` alone implies the V305 premise with constant `5 * M0 * C`. -/
theorem oneSidedProjectedTwoWidthBound_of_SC1 {sigma : ℝ} (h : SC1 sigma) :
    V305.OneSidedProjectedTwoWidthBound sigma :=
  oneSidedProjectedTwoWidthBound_of_SC1_of_flip h ktilde_endpoints_pos

/-- Conditional RH endpoint: `SC1 sigma` (an OPEN arithmetic estimate) implies mathlib's
`RiemannHypothesis`. Nothing here asserts `SC1 sigma`. -/
theorem riemannHypothesis_of_SC1 {sigma : ℝ} (h : SC1 sigma) : RiemannHypothesis :=
  riemannHypothesis_of_SC1_of_flip h ktilde_endpoints_pos

end DesertTargetAudit.V306
