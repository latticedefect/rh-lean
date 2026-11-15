import V313OctaveWindows

import V313Zones

import V313DyadicZones



noncomputable section

open Finset ArithmeticFunction

open scoped BigOperators

namespace DesertTargetAudit.V313

example : ∀ (y : ℝ) {k : ℕ} (_hk : 1 ≤ k),
    ⌈(⌈(k : ℝ) * y⌉₊ : ℝ) / (k : ℝ)⌉₊ = ⌈y⌉₊ := @ceil_div_natCast_eq

example : ∀ (L : ℕ) {d : ℕ} (_hd : 1 ≤ d),
    ⌈(L : ℝ) / (d : ℝ)⌉₊ = (L + d - 1) / d := @ceil_natCast_div_eq

example : ∀ (y : ℝ) {k : ℕ} (_hk : 1 ≤ k),
    (⌈(k : ℝ) * y⌉₊ + k - 1) / k = ⌈y⌉₊ := @ceil_nat_div_eq

example : ∀ (x w : ℝ) {k : ℕ} (_hk : 1 ≤ k),
    V298.progression ((k : ℝ) * x) w k = V282.blk x w := @progression_mul_eq_blk

example : ∀ (x w : ℝ) {k m : ℕ} (_hk : 1 ≤ k),
    k * m ∈ V282.blk ((k : ℝ) * x) w ↔ m ∈ V282.blk x w := @mem_blk_mul_iff

example : ∀ {x : ℝ} (w : ℝ) (_hx : 0 < x) {k : ℕ} (_hk : 1 ≤ k),
    (V282.blk ((k : ℝ) * x) w).filter (fun n => k ∣ n) =
      (V282.blk x w).image (fun m => k * m) := @blk_mul_filter_dvd_eq_image

example : ∀ {x : ℝ} (w : ℝ) (_hx : 0 < x) {k : ℕ} (_hk : 1 ≤ k)
    (g : ℕ → ℝ),
    ∑ n ∈ (V282.blk ((k : ℝ) * x) w).filter (fun n => k ∣ n), g n =
      ∑ m ∈ V282.blk x w, g (k * m) := @sum_blk_mul_filter_dvd

example : ∀ (x : ℝ),
    Disjoint (V282.blk x 2) (V282.blk (2 * x) 2) := @blk_two_disjoint_blk_two_mul

example : ∀ {x : ℝ} (_hx : 0 ≤ x),
    V282.blk x 4 = V282.blk x 2 ∪ V282.blk (2 * x) 2 := @blk_four_eq_union

example : ∀ {x : ℝ} (_hx : 0 < x),
    V282.blk x 4 =
      (V282.blk x 2).disjUnion (V282.blk (2 * x) 2) (blk_two_disjoint_blk_two_mul x) := @blk_four_eq_disjUnion

example : ∀ {x : ℝ} (_hx : 0 < x) (g : ℕ → ℝ),
    ∑ n ∈ V282.blk x 4, g n =
      (∑ n ∈ V282.blk x 2, g n) + ∑ n ∈ V282.blk (2 * x) 2, g n := @sum_blk_four

example : ∀ {x : ℝ} (_hx : 0 < x),
    (V282.blk (2 * x) 2).filter (fun n => 2 ∣ n) =
      (V282.blk x 2).image (fun d => 2 * d) := @blk_two_mul_filter_even_eq_image

example : ∀ (L : ℕ) {d : ℕ} (_hd : 1 ≤ d),
    winLo L d = max 2 ⌈(L : ℝ) / (d : ℝ)⌉₊ := @winLo_eq_max_ceil

example : ∀ (L B : ℕ) {d : ℕ} (_hd : 1 ≤ d),
    (Finset.Ico 2 B).filter (fun j => d * j ∈ Finset.Ico L B) =
      Finset.Icc (max 2 ((L + d - 1) / d)) ((B - 1) / d) := @filter_Ico_harmonic_eq_Icc

example : ∀ (L B : ℕ) {d : ℕ} (_hd : 1 ≤ d),
    (Finset.Ico 2 B).filter (fun j => d * j ∈ Finset.Ico L B) =
      harmonicWindow L B d := @filter_Ico_harmonic_eq_window

example : ∀ (L B : ℕ) {d : ℕ} (_hd : 1 ≤ d) (g : ℕ → ℝ),
    ∑ j ∈ (Finset.Ico 2 B).filter (fun j => d * j ∈ Finset.Ico L B), g (d * j) =
      ∑ j ∈ Finset.Icc (max 2 ((L + d - 1) / d)) ((B - 1) / d), g (d * j) := @sum_harmonic_Ico_eq_Icc_nat

example : ∀ (L B : ℕ) {d : ℕ} (_hd : 1 ≤ d) (g : ℕ → ℝ),
    ∑ j ∈ (Finset.Ico 2 B).filter (fun j => d * j ∈ Finset.Ico L B), g (d * j) =
      ∑ j ∈ Finset.Icc (max 2 ⌈(L : ℝ) / (d : ℝ)⌉₊) ((B - 1) / d), g (d * j) := @sum_harmonic_Ico_eq_Icc_ceil

example : ∀ (L B : ℕ) {d : ℕ} (_hd : 1 ≤ d) (g : ℕ → ℝ),
    ∑ n ∈ (Finset.Ico L B).filter (fun n => d ∣ n ∧ 2 * d ≤ n), g n =
      ∑ j ∈ harmonicWindow L B d, g (d * j) := @sum_Ico_filter_dvd_two_mul_le

example : ∀ (x w : ℝ) {d : ℕ} (_hd : 1 ≤ d) (g : ℕ → ℝ),
    ∑ j ∈ (Finset.Ico 2 ⌈w * x⌉₊).filter (fun j => d * j ∈ V282.blk x w), g (d * j) =
      ∑ j ∈ Finset.Icc (max 2 ⌈(⌈x⌉₊ : ℝ) / (d : ℝ)⌉₊) ((⌈w * x⌉₊ - 1) / d), g (d * j) := @sum_blk_harmonic_eq_Icc

example : ∀ (L : ℕ) {d1 d2 : ℕ} (_hd1 : 1 ≤ d1) (_hd : d1 ≤ d2),
    winLo L d2 ≤ winLo L d1 := @winLo_antitoneOn

example : ∀ (B : ℕ) {d1 d2 : ℕ} (_hd1 : 1 ≤ d1) (_hd : d1 ≤ d2),
    winHi B d2 ≤ winHi B d1 := @winHi_antitoneOn

example : ∀ (L B : ℕ) {a c d : ℕ} (_ha : 2 ≤ a) (_hac : a ≤ c),
    d ∈ zone L B a c ↔ 2 ≤ d ∧ winLo L d = a ∧ winHi B d = c := @mem_zone_iff

example : ∀ (L B : ℕ) {a c : ℕ} (_ha : 2 ≤ a) (_hac : a ≤ c),
    zone L B a c = Finset.Icc (zoneLo L B a c) (zoneHi L B a c) := @zone_eq_Icc

example : ∀ (L B : ℕ),
    (windowPairs B : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => zone L B p.1 p.2) := @zone_pairwiseDisjoint

example : ∀ (L B : ℕ),
    (windowPairs B).biUnion (fun p => zone L B p.1 p.2) = activeDivisors L B := @biUnion_zone_eq_activeDivisors

example : ∀ {L B : ℕ} (_hB : 2 * L - 1 ≤ B),
    activeDivisors L B = Finset.Icc 2 ((B - 1) / 2) := @activeDivisors_eq_Icc_of_two_mul_sub_one_le

example : ∀ {x w : ℝ} (_hx : 0 < x) (_hw : 2 ≤ w),
    activeDivisors ⌈x⌉₊ ⌈w * x⌉₊ = Finset.Icc 2 ((⌈w * x⌉₊ - 1) / 2) := @activeDivisors_blk_eq_Icc

example : 17 ≤ 2 * 14 - 3 ∧
      5 ∈ activeDivisors 14 17 ∧
      6 ∉ activeDivisors 14 17 ∧
      7 ∈ activeDivisors 14 17 ∧
      winHi 17 6 < winLo 14 6 ∧
      winLo 14 7 ≤ winHi 17 7 ∧
      winHi 17 9 < winLo 14 9 := activeDivisors_noncontiguous_witness

example : ∀ {x : ℝ} (w : ℝ) (_hx : 0 < x) (d : ℕ),
    harmonicG x w d = V308.column x w zetaGtOne d := @harmonicG_eq_column

example : ∀ (x w : ℝ) {d : ℕ} (_hd : 1 ≤ d),
    harmonicG x w d =
      ∑ j ∈ harmonicWindow ⌈x⌉₊ ⌈w * x⌉₊ d, V298.ktilde x w (d * j) := @harmonicG_eq_sum_window

example : ∀ (x w : ℝ) {d : ℕ}
    (_hd : (⌈w * x⌉₊ - 1) / 2 < d),
    harmonicG x w d = 0 := @harmonicG_eq_zero_of_gt_half

example : ∀ {x : ℝ} (w : ℝ) (_hx : 0 < x),
    ∑ n ∈ V282.blk x w, V298.ktilde x w n * Real.log (n : ℝ) = 0 := @ktilde_log_moment_of_pos

example : ∀ {x : ℝ} (w : ℝ) (_hx : 0 < x),
    V298.Dtilde x w V282.f =
      - ∑ d ∈ Finset.Icc 2 ((⌈w * x⌉₊ - 1) / 2),
          (ArithmeticFunction.vonMangoldt d : ℝ) * harmonicG x w d := @Dtilde_f_eq_neg_sum_harmonicG_Icc

example : ∀ {x : ℝ} (w : ℝ) (_hx : 0 < x),
    V298.Dtilde x w V282.f =
      - ∑ d ∈ Finset.Ico 2 ⌈w * x⌉₊,
          (ArithmeticFunction.vonMangoldt d : ℝ) * harmonicG x w d := @Dtilde_f_eq_neg_sum_harmonicG_Ico

example : ∀ {a c : ℕ} (_ha : 1 ≤ a) (_hac : a ≤ c),
    logFactSum c - logFactSum (a - 1) =
      Real.log ((Nat.factorial c : ℝ) / (Nat.factorial (a - 1) : ℝ)) := @logFactSum_sub_eq_log_factorial_div

example : ∀ (x w : ℝ) {d : ℕ} (_hd : 1 ≤ d)
    (_hac : winLo ⌈x⌉₊ d ≤ winHi ⌈w * x⌉₊ d),
    harmonicG x w d =
      (V307.halfMass x w / d) *
          (harmonicSum (winHi ⌈w * x⌉₊ d) - harmonicSum (winLo ⌈x⌉₊ d - 1)) -
        (V307.invMass x w / Real.sqrt d) *
          (halfHarmonicSum (winHi ⌈w * x⌉₊ d) - halfHarmonicSum (winLo ⌈x⌉₊ d - 1)) -
        V298.b x w *
          ((logFactSum (winHi ⌈w * x⌉₊ d) - logFactSum (winLo ⌈x⌉₊ d - 1)) +
            ((winHi ⌈w * x⌉₊ d - winLo ⌈x⌉₊ d + 1 : ℕ) : ℝ) *
              (Real.log (d : ℝ) - V298.logMean x w)) := @harmonicG_eq_quotient

example : ∀ (x w : ℝ) {d a c : ℕ} (_hd : 2 ≤ d)
    (_hz : d ∈ zone ⌈x⌉₊ ⌈w * x⌉₊ a c) (_ha : 2 ≤ a) (_hac : a ≤ c),
    harmonicG x w d = dot4 (zoneCoeff x w a c) (divisorBasis d) := @harmonicG_eq_dot_zoneCoeff

example : ∀ (x w : ℝ) (u : ℕ → ℝ),
    - ∑ d ∈ Finset.Icc 2 ((⌈w * x⌉₊ - 1) / 2), u d * harmonicG x w d =
      - ∑ p ∈ windowPairs ⌈w * x⌉₊,
          dot4 (zoneCoeff x w p.1 p.2) (zoneMoments u ⌈x⌉₊ ⌈w * x⌉₊ p.1 p.2) := @neg_sum_weight_harmonicG_eq_zones

example : ∀ {x : ℝ} (w : ℝ) (_hx : 0 < x),
    V298.Dtilde x w V282.f =
      - ∑ p ∈ windowPairs ⌈w * x⌉₊,
          dot4 (zoneCoeff x w p.1 p.2)
            (zoneMoments (fun d => (ArithmeticFunction.vonMangoldt d : ℝ))
              ⌈x⌉₊ ⌈w * x⌉₊ p.1 p.2) := @Dtilde_f_eq_neg_sum_zoneMoments

example : ∀ {x : ℝ} (w α : ℝ) (_hx : 0 < x),
    V298.Dtilde x w V282.f - α * control x w =
      - ∑ p ∈ windowPairs ⌈w * x⌉₊,
          dot4 (zoneCoeff x w p.1 p.2)
            (zoneMoments (fun d => (ArithmeticFunction.vonMangoldt d : ℝ) - α)
              ⌈x⌉₊ ⌈w * x⌉₊ p.1 p.2) := @Dtilde_f_sub_mul_control_eq_neg_zones

example : ∀ {x : ℝ} (w : ℝ) (_hx : 1 < x),
    control x w =
      - V298.Dtilde x w (fun n => ((n.divisors.card : ℝ) - 2)) := @control_eq_neg_Dtilde_tau_sub_two

example : ∀ {x : ℝ} (_hx : 0 < x),
    (⌈2 * x⌉₊ - 1) / 2 < ⌈x⌉₊ := @ceil_two_mul_sub_one_div_two_lt_ceil

example : ∀ {x : ℝ} (_hx : 0 < x) {d : ℕ}
    (_hd : d ∈ V282.blk x 2),
    harmonicWindow ⌈x⌉₊ ⌈2 * x⌉₊ d = ∅ := @harmonicWindow_eq_empty_of_mem_blk_two

example : ∀ {x : ℝ} (_hx : 0 < x) {d : ℕ}
    (_hd : d ∈ V282.blk x 2),
    harmonicG x 2 d = 0 := @harmonicG_two_eq_zero_of_mem_blk

example : ∀ (x : ℝ),
    (⌈4 * x⌉₊ - 1) / 4 = ⌈x⌉₊ - 1 := @ceil_four_mul_sub_one_div_four

example : ∀ (x : ℝ),
    (⌈4 * x⌉₊ - 1) / 2 = ⌈2 * x⌉₊ - 1 := @ceil_four_mul_sub_one_div_two

example : ∀ {x : ℝ} {d : ℕ} (_hd1 : 1 ≤ d) (_hd : d < ⌈x⌉₊),
    4 ≤ winHi ⌈4 * x⌉₊ d := @winHi_ge_four_of_lt_ceil

example : ∀ {x w : ℝ} (_hx : 0 < x) {d : ℕ}
    (_hd : d ∈ V282.blk x w),
    winLo ⌈x⌉₊ d = 2 := @winLo_eq_two_of_mem_blk

example : ∀ {x : ℝ} (_hx : 0 < x) {d : ℕ}
    (_hd : d ∈ V282.blk x 4),
    winHi ⌈4 * x⌉₊ d ≤ 3 := @winHi_le_three_of_mem_blk_four

example : ∀ {x : ℝ} (_hx : 1 < x),
    zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 3 =
      Finset.Icc ⌈x⌉₊ ((⌈4 * x⌉₊ - 1) / 3) := @zone_four_two_three_eq_Icc

example : ∀ {x : ℝ} (_hx : 1 < x),
    zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 2 =
      Finset.Icc (max ⌈x⌉₊ ((⌈4 * x⌉₊ - 1) / 3 + 1)) (⌈2 * x⌉₊ - 1) := @zone_four_two_two_eq_Icc

example : ∀ {x : ℝ} (_hx : 1 < x) {d : ℕ}
    (_hd : d ∈ zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 3),
    harmonicG x 4 d = V298.ktilde x 4 (2 * d) + V298.ktilde x 4 (3 * d) := @harmonicG_of_mem_zone_four_two_three

example : ∀ {x : ℝ} (_hx : 1 < x) {d : ℕ}
    (_hd : d ∈ zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 2),
    harmonicG x 4 d = V298.ktilde x 4 (2 * d) := @harmonicG_of_mem_zone_four_two_two

example : ∀ {x : ℝ} (_hx : 1 < x),
    (zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 3).Nonempty ↔ 3 * ⌈x⌉₊ < ⌈4 * x⌉₊ := @zone_four_two_three_nonempty_iff

example : ∀ {x : ℝ} (_hx : 1 < x),
    (zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 2).Nonempty := @zone_four_two_two_nonempty

example : ∀ (x : ℝ),
    Disjoint (zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 3) (zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 2) := @zone_four_disjoint

example : ∀ {x : ℝ} (_hx : 1 < x),
    zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 3 ∪ zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 2 = V282.blk x 2 := @zone_four_union_eq_blk_two

example : ∀ {x : ℝ} (_hx : 0 < x) {d : ℕ}
    (_hd : d ∈ V282.blk x 4),
    (harmonicWindow ⌈x⌉₊ ⌈4 * x⌉₊ d).Nonempty ↔ d ∈ V282.blk x 2 := @blk_four_active_inblock_iff

example : ∀ {x : ℝ} (_hx : 0 < x) {d : ℕ}
    (_hd : d ∈ V282.blk (2 * x) 2),
    harmonicWindow ⌈x⌉₊ ⌈4 * x⌉₊ d = ∅ := @harmonicWindow_eq_empty_of_mem_blk_upper

example : ∀ {x : ℝ} (_hx : 0 < x) {d : ℕ}
    (_hd : d ∈ V282.blk (2 * x) 2),
    harmonicG x 4 d = 0 := @harmonicG_four_eq_zero_of_mem_blk_upper

example : ∀ {x : ℝ} (_hx : 1 < x),
    V282.blk x 4 =
      zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 3 ∪ zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 2 ∪ V282.blk (2 * x) 2 ∧
      Disjoint (zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 3) (zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 2) ∧
      Disjoint (zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 3) (V282.blk (2 * x) 2) ∧
      Disjoint (zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 2) (V282.blk (2 * x) 2) := @blk_four_inblock_partition



end DesertTargetAudit.V313



#check DesertTargetAudit.V313.ceil_div_natCast_eq

#check DesertTargetAudit.V313.ceil_natCast_div_eq

#check DesertTargetAudit.V313.ceil_nat_div_eq

#check DesertTargetAudit.V313.progression_mul_eq_blk

#check DesertTargetAudit.V313.mem_blk_mul_iff

#check DesertTargetAudit.V313.blk_mul_filter_dvd_eq_image

#check DesertTargetAudit.V313.sum_blk_mul_filter_dvd

#check DesertTargetAudit.V313.blk_two_disjoint_blk_two_mul

#check DesertTargetAudit.V313.blk_four_eq_union

#check DesertTargetAudit.V313.blk_four_eq_disjUnion

#check DesertTargetAudit.V313.sum_blk_four

#check DesertTargetAudit.V313.blk_two_mul_filter_even_eq_image

#print DesertTargetAudit.V313.winLo

#print DesertTargetAudit.V313.winHi

#print DesertTargetAudit.V313.harmonicWindow

#check DesertTargetAudit.V313.ceilDiv_le_iff

#check DesertTargetAudit.V313.winLo_eq_max_ceil

#check DesertTargetAudit.V313.mem_harmonicWindow_iff

#check DesertTargetAudit.V313.filter_Ico_harmonic_eq_Icc

#check DesertTargetAudit.V313.filter_Ico_harmonic_eq_window

#check DesertTargetAudit.V313.sum_harmonic_Ico_eq_Icc_nat

#check DesertTargetAudit.V313.sum_harmonic_Ico_eq_Icc_ceil

#check DesertTargetAudit.V313.sum_Ico_filter_dvd_two_mul_le

#check DesertTargetAudit.V313.sum_blk_harmonic_eq_Icc

#print DesertTargetAudit.V313.zone

#print DesertTargetAudit.V313.zoneLo

#print DesertTargetAudit.V313.zoneHi

#print DesertTargetAudit.V313.windowPairs

#print DesertTargetAudit.V313.activeDivisors

#check DesertTargetAudit.V313.winLo_antitoneOn

#check DesertTargetAudit.V313.winHi_antitoneOn

#check DesertTargetAudit.V313.mem_zone_iff

#check DesertTargetAudit.V313.winLo_eq_iff

#check DesertTargetAudit.V313.zone_eq_Icc

#check DesertTargetAudit.V313.zone_pairwiseDisjoint

#check DesertTargetAudit.V313.biUnion_zone_eq_activeDivisors

#check DesertTargetAudit.V313.activeDivisors_eq_Icc_of_two_mul_sub_one_le

#check DesertTargetAudit.V313.activeDivisors_blk_eq_Icc

#check DesertTargetAudit.V313.activeDivisors_noncontiguous_witness

#print DesertTargetAudit.V313.zetaGtOne

#print DesertTargetAudit.V313.harmonicG

#check DesertTargetAudit.V313.zetaGtOne_one

#check DesertTargetAudit.V313.zetaGtOne_apply

#check DesertTargetAudit.V313.harmonicG_eq_column

#check DesertTargetAudit.V313.harmonicG_eq_sum_window

#check DesertTargetAudit.V313.harmonicG_eq_zero_of_gt_half

#check DesertTargetAudit.V313.ktilde_log_moment_of_pos

#check DesertTargetAudit.V313.vonMangoldt_mul_zetaGtOne_apply

#check DesertTargetAudit.V313.Dtilde_f_eq_neg_sum_harmonicG_Icc

#check DesertTargetAudit.V313.Dtilde_f_eq_neg_sum_harmonicG_Ico

#print DesertTargetAudit.V313.harmonicSum

#print DesertTargetAudit.V313.halfHarmonicSum

#print DesertTargetAudit.V313.logFactSum

#print DesertTargetAudit.V313.divisorBasis

#print DesertTargetAudit.V313.zoneCoeff

#print DesertTargetAudit.V313.dot4

#print DesertTargetAudit.V313.zoneMoments

#print DesertTargetAudit.V313.control

#check DesertTargetAudit.V313.sum_Icc_eq_prefix_sub

#check DesertTargetAudit.V313.logFactSum_eq_log_factorial

#check DesertTargetAudit.V313.logFactSum_sub_eq_log_factorial_div

#check DesertTargetAudit.V313.ktilde_mul_split

#check DesertTargetAudit.V313.harmonicG_eq_quotient

#check DesertTargetAudit.V313.harmonicG_eq_dot_zoneCoeff

#check DesertTargetAudit.V313.dot4_zoneMoments

#check DesertTargetAudit.V313.neg_sum_weight_harmonicG_eq_zones

#check DesertTargetAudit.V313.Dtilde_f_eq_neg_sum_zoneMoments

#check DesertTargetAudit.V313.Dtilde_f_sub_mul_control_eq_neg_zones

#check DesertTargetAudit.V313.zetaGtOne_mul_self_apply

#check DesertTargetAudit.V313.control_eq_neg_Dtilde_tau_sub_two

#check DesertTargetAudit.V313.ceil_two_mul_sub_one_div_two_lt_ceil

#check DesertTargetAudit.V313.harmonicWindow_eq_empty_of_mem_blk_two

#check DesertTargetAudit.V313.harmonicG_two_eq_zero_of_mem_blk

#check DesertTargetAudit.V313.ceil_four_mul_sub_one_div_four

#check DesertTargetAudit.V313.ceil_four_mul_sub_one_div_two

#check DesertTargetAudit.V313.winHi_ge_four_of_lt_ceil

#check DesertTargetAudit.V313.winLo_eq_two_of_mem_blk

#check DesertTargetAudit.V313.winHi_le_three_of_mem_blk_four

#check DesertTargetAudit.V313.zone_four_two_three_eq_Icc

#check DesertTargetAudit.V313.zone_four_two_two_eq_Icc

#check DesertTargetAudit.V313.harmonicG_of_mem_zone_four_two_three

#check DesertTargetAudit.V313.harmonicG_of_mem_zone_four_two_two

#check DesertTargetAudit.V313.zone_four_two_three_nonempty_iff

#check DesertTargetAudit.V313.zone_four_two_two_nonempty

#check DesertTargetAudit.V313.zone_four_disjoint

#check DesertTargetAudit.V313.zone_four_union_eq_blk_two

#check DesertTargetAudit.V313.blk_four_active_inblock_iff

#check DesertTargetAudit.V313.harmonicWindow_eq_empty_of_mem_blk_upper

#check DesertTargetAudit.V313.harmonicG_four_eq_zero_of_mem_blk_upper

#check DesertTargetAudit.V313.blk_four_inblock_partition



#print DesertTargetAudit.V282.f
#print DesertTargetAudit.V282.blk
#print DesertTargetAudit.V282.kW
#print DesertTargetAudit.V298.logMean
#print DesertTargetAudit.V298.ell
#print DesertTargetAudit.V298.variance
#print DesertTargetAudit.V298.b
#print DesertTargetAudit.V298.ktilde
#print DesertTargetAudit.V298.Dtilde
#print DesertTargetAudit.V307.halfMass
#print DesertTargetAudit.V307.invMass
#print DesertTargetAudit.V308.blockTop
#print DesertTargetAudit.V308.column

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name :=
    #[`V313OctaveWindows, `V313Zones, `V313DyadicZones]
  let isOwned := fun (n : Lean.Name) => ownedModules.contains (modOf n)
  let mut names : Array Lean.Name := #[]
  let mut used : Lean.NameSet := {}
  for (name, ci) in env.constants.toList do
    if isOwned name then
      names := names.push name
      for u in ci.getUsedConstantsAsSet.toList do
        if !isOwned u then
          used := used.insert u
  for modName in ownedModules do
    let count := (names.filter fun n => modOf n == modName).size
    Lean.logInfo m!"V313_MODULE module={modName} count={count}"
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V313_OWNED declaration={name} module={modOf name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V313_DIRECT declaration={u} module={modOf u}"

