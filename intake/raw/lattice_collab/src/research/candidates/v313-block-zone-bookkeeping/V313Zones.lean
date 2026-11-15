import V313OctaveWindows
import V312SignZones

/-! Hyperbola zones and the exact harmonic-memory reader. No signed estimate. -/
noncomputable section
open Finset ArithmeticFunction
open scoped BigOperators

namespace DesertTargetAudit.V313

def zone (L B a c : ℕ) : Finset ℕ :=
  (Finset.Icc 2 ((B - 1) / 2)).filter (fun d => winLo L d = a ∧ winHi B d = c)
def zoneLo (L B a c : ℕ) : ℕ :=
  max 2 (max ((L + a - 1) / a) ((B - 1) / (c + 1) + 1))
def zoneHi (L B a c : ℕ) : ℕ :=
  if a ≤ 2 then (B - 1) / c else min ((L - 1) / (a - 1)) ((B - 1) / c)
def windowPairs (B : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 2 ((B - 1) / 2)) ×ˢ (Finset.Icc 2 ((B - 1) / 2))).filter
    (fun p => p.1 ≤ p.2)
def activeDivisors (L B : ℕ) : Finset ℕ :=
  (Finset.Icc 2 ((B - 1) / 2)).filter (fun d => winLo L d ≤ winHi B d)

theorem winLo_antitoneOn (L : ℕ) {d1 d2 : ℕ} (hd1 : 1 ≤ d1) (hd : d1 ≤ d2) :
    winLo L d2 ≤ winLo L d1 := by
  rw [winLo_eq_max_ceil L (by omega : 1 ≤ d2), winLo_eq_max_ceil L hd1]
  apply max_le_max_left
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg L)
    (by exact_mod_cast hd1) (by exact_mod_cast hd)

theorem winHi_antitoneOn (B : ℕ) {d1 d2 : ℕ} (hd1 : 1 ≤ d1) (hd : d1 ≤ d2) :
    winHi B d2 ≤ winHi B d1 := Nat.div_le_div_left hd (by omega)

theorem mem_zone_iff (L B : ℕ) {a c d : ℕ} (ha : 2 ≤ a) (hac : a ≤ c) :
    d ∈ zone L B a c ↔ 2 ≤ d ∧ winLo L d = a ∧ winHi B d = c := by
  simp only [zone, mem_filter, mem_Icc]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨hd, hlo, hhi⟩
    have hc : 2 ≤ (B - 1) / d := by change 2 ≤ winHi B d; omega
    have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hc
    refine ⟨⟨hd, ?_⟩, hlo, hhi⟩
    omega

theorem winLo_eq_iff (L : ℕ) {d a : ℕ} (hd : 1 ≤ d) (ha : 2 ≤ a) :
    winLo L d = a ↔ L ≤ d * a ∧ (a = 2 ∨ d * (a - 1) < L) := by
  have hle := ceilDiv_le_iff (L := L) (d := d) (j := a) hd
  have hpred := ceilDiv_le_iff (L := L) (d := d) (j := a - 1) hd
  unfold winLo
  omega

theorem zone_eq_Icc (L B : ℕ) {a c : ℕ} (ha : 2 ≤ a) (hac : a ≤ c) :
    zone L B a c = Finset.Icc (zoneLo L B a c) (zoneHi L B a c) := by
  ext d
  rw [mem_zone_iff L B ha hac]
  by_cases hd : 2 ≤ d
  · have hd1 : 1 ≤ d := by omega
    rw [winLo_eq_iff L hd1 ha]
    have hc : 0 < c := by omega
    have ha1 : 0 < a - 1 := by omega
    have hcdiv : winHi B d = c ↔ d * c ≤ B - 1 ∧ B - 1 < d * (c + 1) := by
      unfold winHi
      rw [Nat.div_eq_iff (by omega : 0 < d)]
      simp only [Nat.mul_comm c d]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hcdiv]
    simp only [mem_Icc, zoneLo, zoneHi, max_le_iff,
      ceilDiv_le_iff (by omega : 1 ≤ a)]
    have hlow : (B - 1) / (c + 1) + 1 ≤ d ↔ B - 1 < d * (c + 1) := by
      rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul (by omega : 0 < c + 1)]
    rw [hlow]
    by_cases ha2 : a ≤ 2
    · simp only [if_pos ha2, Nat.le_div_iff_mul_le hc]
      have : a = 2 := by omega
      simp only [this, true_or, and_true]
      simp [Nat.mul_comm, hd, and_assoc, and_comm]
    · simp only [if_neg ha2, le_min_iff, Nat.le_div_iff_mul_le ha1,
        Nat.le_div_iff_mul_le hc]
      have hpos : 0 < d * (a - 1) := Nat.mul_pos (by omega) ha1
      have hcomm : a * d = d * a := Nat.mul_comm _ _
      omega
  · simp only [mem_Icc, zoneLo, max_le_iff]
    tauto

theorem zone_pairwiseDisjoint (L B : ℕ) :
    (windowPairs B : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => zone L B p.1 p.2) := by
  intro p _ q _ hpq
  apply Finset.disjoint_left.mpr
  intro d hdp hdq
  have hp := (Finset.mem_filter.mp hdp).2
  have hq := (Finset.mem_filter.mp hdq).2
  apply hpq
  exact Prod.ext (hp.1.symm.trans hq.1) (hp.2.symm.trans hq.2)

theorem biUnion_zone_eq_activeDivisors (L B : ℕ) :
    (windowPairs B).biUnion (fun p => zone L B p.1 p.2) = activeDivisors L B := by
  ext d
  simp only [mem_biUnion, activeDivisors, mem_filter]
  constructor
  · rintro ⟨p, hp, hd⟩
    have hz := Finset.mem_filter.mp hd
    exact ⟨hz.1, by simpa only [hz.2.1, hz.2.2] using (Finset.mem_filter.mp hp).2⟩
  · rintro ⟨hd, hac⟩
    have hd2 := (Finset.mem_Icc.mp hd).1
    have ha : 2 ≤ winLo L d := le_max_left _ _
    have hc : winHi B d ≤ (B - 1) / 2 := Nat.div_le_div_left hd2 (by omega)
    refine ⟨(winLo L d, winHi B d), ?_, ?_⟩
    · simp only [windowPairs, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨ha, hac.trans hc⟩, ⟨ha.trans hac, hc⟩⟩, hac⟩
    · exact Finset.mem_filter.mpr ⟨hd, rfl, rfl⟩

theorem activeDivisors_eq_Icc_of_two_mul_sub_one_le {L B : ℕ} (hB : 2 * L - 1 ≤ B) :
    activeDivisors L B = Finset.Icc 2 ((B - 1) / 2) := by
  apply Finset.filter_eq_self.mpr
  intro d hd
  obtain ⟨hd2, hdB⟩ := Finset.mem_Icc.mp hd
  have htwo : 2 ≤ (B - 1) / d := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
    omega
  unfold winLo winHi
  rw [max_le_iff, ceilDiv_le_iff (by omega : 1 ≤ d)]
  refine ⟨htwo, ?_⟩
  have hrem := Nat.mod_lt (B - 1) (by omega : 0 < d)
  have hdecomp := Nat.mod_add_div (B - 1) d
  have hBpos : 1 ≤ B := by omega
  have hbound : 2 * L ≤ B + 1 := by omega
  have hq : d ≤ d * ((B - 1) / d) := Nat.le_mul_of_pos_right d (by omega)
  by_contra h
  omega

theorem activeDivisors_blk_eq_Icc {x w : ℝ} (hx : 0 < x) (hw : 2 ≤ w) :
    activeDivisors ⌈x⌉₊ ⌈w * x⌉₊ = Finset.Icc 2 ((⌈w * x⌉₊ - 1) / 2) := by
  apply activeDivisors_eq_Icc_of_two_mul_sub_one_le
  have hx1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.mpr hx
  have hpred : ((⌈x⌉₊ - 1 : ℕ) : ℝ) < x := Nat.lt_ceil.mp (by omega)
  have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hx1]; norm_num
  have hxw : 2 * x ≤ w * x := mul_le_mul_of_nonneg_right hw hx.le
  have ht : (((2 * ⌈x⌉₊ - 2 : ℕ)) : ℝ) < w * x := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num; rw [hcast] at hpred; linarith
  have := Nat.lt_ceil.mpr ht
  omega

theorem activeDivisors_noncontiguous_witness :
    17 ≤ 2 * 14 - 3 ∧ 5 ∈ activeDivisors 14 17 ∧ 6 ∉ activeDivisors 14 17 ∧
      7 ∈ activeDivisors 14 17 ∧ winHi 17 6 < winLo 14 6 ∧
      winLo 14 7 ≤ winHi 17 7 ∧ winHi 17 9 < winLo 14 9 := by
  norm_num [activeDivisors, winHi, winLo]

def zetaGtOne : ArithmeticFunction ℝ := V295.zetaAF - 1
def harmonicG (x w : ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ (Finset.Ico 2 ⌈w * x⌉₊).filter (fun j => d * j ∈ V282.blk x w),
    V298.ktilde x w (d * j)

theorem zetaGtOne_one : zetaGtOne 1 = 0 := by simp [zetaGtOne, V307.af_sub_apply]

theorem zetaGtOne_apply {j : ℕ} (hj : 2 ≤ j) : zetaGtOne j = 1 := by
  simp [zetaGtOne, V307.af_sub_apply, V295.zetaAF_apply (by omega : j ≠ 0),
    show j ≠ 1 by omega]

theorem harmonicG_eq_column {x : ℝ} (w : ℝ) (_hx : 0 < x) (d : ℕ) :
    harmonicG x w d = V308.column x w zetaGtOne d := by
  have heq : (Finset.Ico 2 ⌈w * x⌉₊).filter (fun j => d * j ∈ V282.blk x w) =
      ((Finset.Icc 1 (V308.blockTop x w)).filter (fun j => d * j ∈ V282.blk x w)).filter
        (fun j => 2 ≤ j) := by
    ext j
    simp only [mem_filter, mem_Ico, mem_Icc, V308.blockTop]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨by omega, by omega⟩, h3⟩, h1⟩
    · rintro ⟨⟨⟨_, h2⟩, h3⟩, h1⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  unfold harmonicG V308.column
  rw [heq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  have hj1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
  by_cases hj2 : 2 ≤ j
  · rw [if_pos hj2, zetaGtOne_apply hj2, one_mul]
  · have : j = 1 := by omega
    rw [if_neg hj2, this, zetaGtOne_one, zero_mul]

theorem harmonicG_eq_sum_window (x w : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    harmonicG x w d =
      ∑ j ∈ harmonicWindow ⌈x⌉₊ ⌈w * x⌉₊ d, V298.ktilde x w (d * j) := by
  unfold harmonicG V282.blk
  rw [filter_Ico_harmonic_eq_window ⌈x⌉₊ ⌈w * x⌉₊ hd]

theorem harmonicG_eq_zero_of_gt_half (x w : ℝ) {d : ℕ}
    (hd : (⌈w * x⌉₊ - 1) / 2 < d) : harmonicG x w d = 0 := by
  unfold harmonicG
  apply Finset.sum_eq_zero
  intro j hj
  have h := Finset.mem_filter.mp hj
  have hj2 := (Finset.mem_Ico.mp h.1).1
  have hlt := (Finset.mem_Ico.mp h.2).2
  have hprod := Nat.mul_le_mul_left d hj2
  omega

theorem ktilde_log_moment_of_pos {x : ℝ} (w : ℝ) (hx : 0 < x) :
    ∑ n ∈ V282.blk x w, V298.ktilde x w n * Real.log (n : ℝ) = 0 := by
  by_cases hv : V298.variance x w = 0
  · have hc : (V282.blk x w).card ≤ 2 := by
      by_contra h
      have := V312.variance_pos_of_two_le_card (w := w) hx (by omega)
      linarith
    apply Finset.sum_eq_zero
    intro n hn
    rw [V312.ktilde_eq_zero_of_card_le_two hx hc hn, zero_mul]
  · exact V298.ktilde_log_moment_of_ne hv

theorem vonMangoldt_mul_zetaGtOne_apply (n : ℕ) :
    (ArithmeticFunction.vonMangoldt * zetaGtOne) n =
      Real.log n - ArithmeticFunction.vonMangoldt n := by
  rw [zetaGtOne, mul_sub, mul_one]
  change (ArithmeticFunction.vonMangoldt * ArithmeticFunction.zeta -
    ArithmeticFunction.vonMangoldt) n = _
  rw [ArithmeticFunction.vonMangoldt_mul_zeta, V307.af_sub_apply]
  rfl

theorem Dtilde_f_eq_neg_sum_harmonicG_Icc {x : ℝ} (w : ℝ) (hx : 0 < x) :
    V298.Dtilde x w V282.f =
      - ∑ d ∈ Finset.Icc 2 ((⌈w * x⌉₊ - 1) / 2),
          (ArithmeticFunction.vonMangoldt d : ℝ) * harmonicG x w d := by
  have hconv := V308.Dtilde_mul_eq_columns (w := w) hx ArithmeticFunction.vonMangoldt zetaGtOne
  have hlhs : V298.Dtilde x w (fun n => (ArithmeticFunction.vonMangoldt * zetaGtOne) n) =
      - V298.Dtilde x w V282.f := by
    simp only [V298.Dtilde, vonMangoldt_mul_zetaGtOne_apply, mul_sub, Finset.sum_sub_distrib]
    rw [ktilde_log_moment_of_pos w hx, zero_sub]
    rw [← V298.Dtilde, ← V298.Dtilde_f_eq_vonMangoldt w hx]
    rfl
  rw [hlhs] at hconv
  have hsplit := V308.sum_Icc_one_split
    (fun d => (ArithmeticFunction.vonMangoldt d : ℝ) * V308.column x w zetaGtOne d)
    (N := V308.blockTop x w) (Q := (⌈w * x⌉₊ - 1) / 2)
    (fun d hd => by dsimp; rw [V308.column_eq_zero_of_gt_top zetaGtOne hd, mul_zero])
    (fun d _ hd => by dsimp; rw [V308.column_eq_zero_of_gt_half zetaGtOne_one hd, mul_zero])
  simp only [ArithmeticFunction.vonMangoldt_apply_one, zero_mul, zero_add] at hsplit
  rw [hsplit] at hconv
  have heq : (∑ d ∈ Finset.Icc 2 ((⌈w * x⌉₊ - 1) / 2),
      ArithmeticFunction.vonMangoldt d * harmonicG x w d) =
      ∑ d ∈ Finset.Icc 2 ((⌈w * x⌉₊ - 1) / 2),
      ArithmeticFunction.vonMangoldt d * V308.column x w zetaGtOne d := by
    apply Finset.sum_congr rfl
    intro d _
    rw [harmonicG_eq_column w hx d]
  rw [heq]
  linarith

theorem Dtilde_f_eq_neg_sum_harmonicG_Ico {x : ℝ} (w : ℝ) (hx : 0 < x) :
    V298.Dtilde x w V282.f =
      - ∑ d ∈ Finset.Ico 2 ⌈w * x⌉₊,
          (ArithmeticFunction.vonMangoldt d : ℝ) * harmonicG x w d := by
  rw [Dtilde_f_eq_neg_sum_harmonicG_Icc w hx]
  congr 1
  apply Finset.sum_subset
  · intro d hd
    simp only [mem_Icc, mem_Ico] at hd ⊢
    omega
  · intro d hd hnot
    simp only [mem_Icc, mem_Ico] at hd hnot
    rw [harmonicG_eq_zero_of_gt_half x w (by omega), mul_zero]

def harmonicSum (m : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / j
def halfHarmonicSum (m : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / Real.sqrt j
def logFactSum (m : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 m, Real.log (j : ℝ)
def divisorBasis (d : ℕ) : Fin 4 → ℝ
  | 0 => (1 : ℝ) / d
  | 1 => (d : ℝ) ^ (-(1 / 2 : ℝ))
  | 2 => Real.log (d : ℝ)
  | 3 => 1
def zoneCoeff (x w : ℝ) (a c : ℕ) : Fin 4 → ℝ
  | 0 => V307.halfMass x w * (harmonicSum c - harmonicSum (a - 1))
  | 1 => -V307.invMass x w * (halfHarmonicSum c - halfHarmonicSum (a - 1))
  | 2 => -V298.b x w * ((c - a + 1 : ℕ) : ℝ)
  | 3 => V298.b x w * ((c - a + 1 : ℕ) : ℝ) * V298.logMean x w -
           V298.b x w * Real.log ((Nat.factorial c : ℝ) / (Nat.factorial (a - 1) : ℝ))
def dot4 (v u : Fin 4 → ℝ) : ℝ := ∑ i : Fin 4, v i * u i
def zoneMoments (u : ℕ → ℝ) (L B a c : ℕ) : Fin 4 → ℝ :=
  fun i => ∑ d ∈ zone L B a c, u d * divisorBasis d i
def control (x w : ℝ) : ℝ :=
  - ∑ d ∈ Finset.Icc 2 ((⌈w * x⌉₊ - 1) / 2), harmonicG x w d

theorem sum_Icc_eq_prefix_sub (g : ℕ → ℝ) {a c : ℕ} (ha : 1 ≤ a) (hac : a ≤ c) :
    ∑ j ∈ Icc a c, g j = (∑ j ∈ Icc 1 c, g j) - ∑ j ∈ Icc 1 (a - 1), g j := by
  have h1 (m : ℕ) : Icc 1 m = Ioc 0 m := by ext j; simp only [mem_Icc, mem_Ioc]; omega
  have h2 : Icc a c = Ioc (a - 1) c := by ext j; simp only [mem_Icc, mem_Ioc]; omega
  rw [h1, h1, h2]
  have h := Finset.sum_Ioc_consecutive g (Nat.zero_le (a - 1)) (by omega : a - 1 ≤ c)
  linarith

theorem logFactSum_eq_log_factorial (m : ℕ) : logFactSum m = Real.log (Nat.factorial m : ℝ) := by
  induction m with
  | zero => simp [logFactSum]
  | succ m ih =>
    rw [logFactSum, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    change logFactSum m + Real.log (m + 1 : ℕ) = _
    rw [ih, Nat.factorial_succ, Nat.cast_mul, Real.log_mul]
    · ring
    · exact_mod_cast (by omega : m + 1 ≠ 0)
    · exact_mod_cast Nat.factorial_ne_zero m

theorem logFactSum_sub_eq_log_factorial_div {a c : ℕ} (_ha : 1 ≤ a) (_hac : a ≤ c) :
    logFactSum c - logFactSum (a - 1) =
      Real.log ((Nat.factorial c : ℝ) / (Nat.factorial (a - 1) : ℝ)) := by
  rw [logFactSum_eq_log_factorial, logFactSum_eq_log_factorial, Real.log_div]
  · exact_mod_cast Nat.factorial_ne_zero c
  · exact_mod_cast Nat.factorial_ne_zero (a - 1)

theorem ktilde_mul_split (x w : ℝ) {d j : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) :
    V298.ktilde x w (d * j) =
      (V307.halfMass x w / d) * (1 / (j : ℝ)) -
        (V307.invMass x w / Real.sqrt d) * (1 / Real.sqrt j) -
        V298.b x w * (Real.log j + (Real.log d - V298.logMean x w)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hp : (0 : ℝ) < (d * j : ℕ) := by exact_mod_cast Nat.mul_pos hd hj
  have h := V307.term_split (V307.halfMass x w) (V307.invMass x w)
    (V298.b x w) (V298.logMean x w) 1 (d * j : ℕ) hp
  rw [V307.ktilde_eq, V307.kW_eq_mass]
  rw [mul_one] at h
  rw [h, Nat.cast_mul, Real.sqrt_mul hd0.le, Real.log_mul hd0.ne' hj0.ne']
  ring

theorem harmonicG_eq_quotient (x w : ℝ) {d : ℕ} (hd : 1 ≤ d)
    (hac : winLo ⌈x⌉₊ d ≤ winHi ⌈w * x⌉₊ d) :
    harmonicG x w d =
      (V307.halfMass x w / d) *
          (harmonicSum (winHi ⌈w * x⌉₊ d) - harmonicSum (winLo ⌈x⌉₊ d - 1)) -
        (V307.invMass x w / Real.sqrt d) *
          (halfHarmonicSum (winHi ⌈w * x⌉₊ d) - halfHarmonicSum (winLo ⌈x⌉₊ d - 1)) -
        V298.b x w *
          ((logFactSum (winHi ⌈w * x⌉₊ d) - logFactSum (winLo ⌈x⌉₊ d - 1)) +
            ((winHi ⌈w * x⌉₊ d - winLo ⌈x⌉₊ d + 1 : ℕ) : ℝ) *
              (Real.log (d : ℝ) - V298.logMean x w)) := by
  have ha : 1 ≤ winLo ⌈x⌉₊ d := le_trans (by omega : 1 ≤ 2) (le_max_left _ _)
  rw [harmonicG_eq_sum_window x w hd]
  unfold harmonicWindow harmonicSum halfHarmonicSum logFactSum
  rw [← sum_Icc_eq_prefix_sub _ ha hac, ← sum_Icc_eq_prefix_sub _ ha hac,
    ← sum_Icc_eq_prefix_sub _ ha hac]
  have hsum : (∑ j ∈ Icc (winLo ⌈x⌉₊ d) (winHi ⌈w * x⌉₊ d), V298.ktilde x w (d * j)) =
      ∑ j ∈ Icc (winLo ⌈x⌉₊ d) (winHi ⌈w * x⌉₊ d),
        ((V307.halfMass x w / d) * (1 / (j : ℝ)) -
        (V307.invMass x w / Real.sqrt d) * (1 / Real.sqrt j) -
        V298.b x w * (Real.log j + (Real.log d - V298.logMean x w))) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact ktilde_mul_split x w hd (ha.trans (Finset.mem_Icc.mp hj).1)
  rw [hsum]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  have hcard : winHi ⌈w * x⌉₊ d + 1 - winLo ⌈x⌉₊ d =
      winHi ⌈w * x⌉₊ d - winLo ⌈x⌉₊ d + 1 := by omega
  rw [hcard]
  ring

theorem harmonicG_eq_dot_zoneCoeff (x w : ℝ) {d a c : ℕ} (hd : 2 ≤ d)
    (hz : d ∈ zone ⌈x⌉₊ ⌈w * x⌉₊ a c) (ha : 2 ≤ a) (hac : a ≤ c) :
    harmonicG x w d = dot4 (zoneCoeff x w a c) (divisorBasis d) := by
  obtain ⟨_, hlo, hhi⟩ := (mem_zone_iff _ _ ha hac).mp hz
  have hq := harmonicG_eq_quotient x w (by omega : 1 ≤ d) (by simpa [hlo, hhi] using hac)
  rw [hlo, hhi, logFactSum_sub_eq_log_factorial_div (by omega : 1 ≤ a) hac] at hq
  rw [hq]
  simp only [dot4, Fin.sum_univ_four, zoneCoeff, divisorBasis]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs : Real.sqrt (d : ℝ) * Real.sqrt d = d := Real.mul_self_sqrt hd0.le
  have hs0 : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd0).ne'
  have hpow : (d : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt d := by
    rw [V282.rpow_neg_half hd0]
    field_simp
    nlinarith
  rw [hpow]
  ring

theorem dot4_zoneMoments (x w : ℝ) (u : ℕ → ℝ) (L B a c : ℕ) :
    dot4 (zoneCoeff x w a c) (zoneMoments u L B a c) =
      ∑ d ∈ zone L B a c, u d * dot4 (zoneCoeff x w a c) (divisorBasis d) := by
  unfold dot4 zoneMoments
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem neg_sum_weight_harmonicG_eq_zones (x w : ℝ) (u : ℕ → ℝ) :
    - ∑ d ∈ Finset.Icc 2 ((⌈w * x⌉₊ - 1) / 2), u d * harmonicG x w d =
      - ∑ p ∈ windowPairs ⌈w * x⌉₊,
          dot4 (zoneCoeff x w p.1 p.2) (zoneMoments u ⌈x⌉₊ ⌈w * x⌉₊ p.1 p.2) := by
  congr 1
  have hactive : (∑ d ∈ activeDivisors ⌈x⌉₊ ⌈w * x⌉₊, u d * harmonicG x w d) =
      ∑ d ∈ Icc 2 ((⌈w * x⌉₊ - 1) / 2), u d * harmonicG x w d := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnot
    have hd2 := (Finset.mem_Icc.mp hd).1
    have hlo : winHi ⌈w * x⌉₊ d < winLo ⌈x⌉₊ d := by
      simp only [mem_filter, hd, true_and] at hnot
      omega
    rw [harmonicG_eq_sum_window x w (by omega : 1 ≤ d), harmonicWindow,
      Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero]
  rw [← hactive, ← biUnion_zone_eq_activeDivisors,
    Finset.sum_biUnion (zone_pairwiseDisjoint ⌈x⌉₊ ⌈w * x⌉₊)]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have ha := (Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).1).1
  rw [dot4_zoneMoments]
  apply Finset.sum_congr rfl
  intro d hd
  rw [harmonicG_eq_dot_zoneCoeff x w (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1 hd ha hp'.2]

theorem Dtilde_f_eq_neg_sum_zoneMoments {x : ℝ} (w : ℝ) (hx : 0 < x) :
    V298.Dtilde x w V282.f =
      - ∑ p ∈ windowPairs ⌈w * x⌉₊,
          dot4 (zoneCoeff x w p.1 p.2)
            (zoneMoments (fun d => (ArithmeticFunction.vonMangoldt d : ℝ))
              ⌈x⌉₊ ⌈w * x⌉₊ p.1 p.2) := by
  rw [Dtilde_f_eq_neg_sum_harmonicG_Icc w hx, neg_sum_weight_harmonicG_eq_zones]

theorem Dtilde_f_sub_mul_control_eq_neg_zones {x : ℝ} (w α : ℝ) (hx : 0 < x) :
    V298.Dtilde x w V282.f - α * control x w =
      - ∑ p ∈ windowPairs ⌈w * x⌉₊,
          dot4 (zoneCoeff x w p.1 p.2)
            (zoneMoments (fun d => (ArithmeticFunction.vonMangoldt d : ℝ) - α)
              ⌈x⌉₊ ⌈w * x⌉₊ p.1 p.2) := by
  rw [← neg_sum_weight_harmonicG_eq_zones, Dtilde_f_eq_neg_sum_harmonicG_Icc w hx, control]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem zetaGtOne_mul_self_apply {n : ℕ} (hn : 2 ≤ n) :
    (zetaGtOne * zetaGtOne) n = (n.divisors.card : ℝ) - 2 := by
  have haf : zetaGtOne * zetaGtOne =
      V295.zetaAF * V295.zetaAF - V295.zetaAF - V295.zetaAF + 1 := by
    unfold zetaGtOne
    ring
  have hsum : (V295.zetaAF * V295.zetaAF) n = (n.divisors.card : ℝ) := by
    rw [V295.zetaAF, ArithmeticFunction.coe_zeta_mul_apply]
    have hterm : ∀ j ∈ n.divisors, (ArithmeticFunction.zeta : ArithmeticFunction ℝ) j = 1 := by
      intro j hj
      exact V295.zetaAF_apply (Nat.pos_of_mem_divisors hj).ne'
    simp only [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [haf, ArithmeticFunction.add_apply, V307.af_sub_apply, V307.af_sub_apply, hsum]
  simp [V295.zetaAF_apply (by omega : n ≠ 0), show n ≠ 1 by omega]
  ring

theorem control_eq_neg_Dtilde_tau_sub_two {x : ℝ} (w : ℝ) (hx : 1 < x) :
    control x w = - V298.Dtilde x w (fun n => ((n.divisors.card : ℝ) - 2)) := by
  have hx0 : 0 < x := by linarith
  have hconv := V308.Dtilde_mul_eq_columns (w := w) hx0 zetaGtOne zetaGtOne
  have hlhs : V298.Dtilde x w (fun n => (zetaGtOne * zetaGtOne) n) =
      V298.Dtilde x w (fun n => (n.divisors.card : ℝ) - 2) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hL : 2 ≤ ⌈x⌉₊ := Nat.add_one_le_ceil_iff.mpr (by simpa using hx)
    dsimp only
    rw [zetaGtOne_mul_self_apply (hL.trans (Finset.mem_Ico.mp hn).1)]
  rw [hlhs] at hconv
  have hsplit := V308.sum_Icc_one_split
    (fun d => zetaGtOne d * V308.column x w zetaGtOne d)
    (N := V308.blockTop x w) (Q := (⌈w * x⌉₊ - 1) / 2)
    (fun d hd => by dsimp; rw [V308.column_eq_zero_of_gt_top zetaGtOne hd, mul_zero])
    (fun d _ hd => by dsimp; rw [V308.column_eq_zero_of_gt_half zetaGtOne_one hd, mul_zero])
  simp only [zetaGtOne_one, zero_mul, zero_add] at hsplit
  rw [hsplit] at hconv
  unfold control
  rw [hconv]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  rw [zetaGtOne_apply (Finset.mem_Icc.mp hd).1, one_mul, harmonicG_eq_column w hx0 d]

end DesertTargetAudit.V313
