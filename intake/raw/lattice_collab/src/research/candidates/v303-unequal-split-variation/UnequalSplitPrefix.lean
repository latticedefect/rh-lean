import UnequalSplitDefinitions

/-! Prefix-row support lemmas, `rho` bounds, and `RepBounded` cone combinators (V303 M1). -/

noncomputable section

open Finset

namespace DesertTargetAudit.UnequalSplit

/-! ### `splitPairs` and `rho` helpers -/

@[simp]
theorem mem_splitPairs {L : ℕ} {p : ℕ × ℕ} :
    p ∈ splitPairs L ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ L := by
  simp only [splitPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

theorem mk_mem_splitPairs {L a b : ℕ} :
    (a, b) ∈ splitPairs L ↔ 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ L :=
  mem_splitPairs

theorem splitPairs_mono {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    splitPairs L₁ ⊆ splitPairs L₂ := by
  intro p hp
  rw [mem_splitPairs] at hp ⊢
  omega

theorem rho_nonneg (a b : ℕ) : 0 ≤ rho a b := by
  unfold rho
  exact le_min (Real.sqrt_nonneg _) (Nat.cast_nonneg _)

theorem one_le_rho {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ rho a b := by
  unfold rho
  refine le_min ?_ ?_
  · have hab : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ a + b)
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hab
  · have hm : 1 ≤ min a b := le_min ha hb
    exact_mod_cast hm

theorem rho_symm (a b : ℕ) : rho a b = rho b a := by
  unfold rho
  rw [add_comm a b, min_comm a b]

theorem rho_le_sqrt (a b : ℕ) : rho a b ≤ Real.sqrt ((a + b : ℕ) : ℝ) :=
  min_le_left _ _

theorem rho_le_sqrt_of_add_le {a b L : ℕ} (h : a + b ≤ L) :
    rho a b ≤ Real.sqrt (L : ℝ) :=
  (rho_le_sqrt a b).trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr h))

theorem rho_le_min (a b : ℕ) : rho a b ≤ ((min a b : ℕ) : ℝ) :=
  min_le_right _ _

theorem rho_le_left (a b : ℕ) : rho a b ≤ (a : ℝ) :=
  (rho_le_min a b).trans (Nat.cast_le.mpr (min_le_left a b))

theorem rho_le_right (a b : ℕ) : rho a b ≤ (b : ℝ) :=
  (rho_le_min a b).trans (Nat.cast_le.mpr (min_le_right a b))

/-! ### `prefixInd` and `prefixRow` support helpers -/

theorem prefixInd_eq_one {j n : ℕ} (hn1 : 1 ≤ n) (hnj : n ≤ j) :
    prefixInd j n = 1 :=
  if_pos ⟨hn1, hnj⟩

@[simp]
theorem prefixInd_zero_right (j : ℕ) : prefixInd j 0 = 0 := by
  unfold prefixInd
  apply if_neg
  omega

@[simp]
theorem prefixInd_zero_left (n : ℕ) : prefixInd 0 n = 0 := by
  unfold prefixInd
  apply if_neg
  omega

theorem prefixInd_of_gt {j n : ℕ} (h : j < n) : prefixInd j n = 0 := by
  unfold prefixInd
  apply if_neg
  omega

theorem prefixInd_nonneg (j n : ℕ) : 0 ≤ prefixInd j n := by
  unfold prefixInd
  split_ifs <;> norm_num

theorem prefixInd_le_one (j n : ℕ) : prefixInd j n ≤ 1 := by
  unfold prefixInd
  split_ifs <;> norm_num

theorem prefixInd_sub_prefixInd {a b : ℕ} (hab : a ≤ b) (n : ℕ) :
    prefixInd b n - prefixInd a n = if a < n ∧ n ≤ b then 1 else 0 := by
  unfold prefixInd
  split_ifs <;> first | omega | norm_num

theorem prefixRow_symm (a b n : ℕ) : prefixRow a b n = prefixRow b a n := by
  unfold prefixRow
  rw [add_comm a b]
  ring

@[simp]
theorem prefixRow_zero_right (a b : ℕ) : prefixRow a b 0 = 0 := by
  simp [prefixRow]

@[simp]
theorem prefixRow_zero_left (b n : ℕ) : prefixRow 0 b n = 0 := by
  simp [prefixRow]

@[simp]
theorem prefixRow_zero_mid (a n : ℕ) : prefixRow a 0 n = 0 := by
  simp [prefixRow]

theorem prefixRow_of_gt {a b n : ℕ} (h : a + b < n) : prefixRow a b n = 0 := by
  unfold prefixRow
  rw [prefixInd_of_gt h, prefixInd_of_gt (by omega : a < n),
    prefixInd_of_gt (by omega : b < n)]
  ring

theorem prefixRow_eq_zero_of_mem_splitPairs {L a b n : ℕ}
    (hp : (a, b) ∈ splitPairs L) (hn : n = 0 ∨ L < n) :
    prefixRow a b n = 0 := by
  rcases hn with rfl | hn
  · exact prefixRow_zero_right a b
  · rw [mk_mem_splitPairs] at hp
    exact prefixRow_of_gt (by omega)

theorem prefixRow_pred_one {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    prefixRow (m - 1) 1 n =
      (if n = m then 1 else 0) - (if n = 1 then 1 else 0) := by
  have hm1 : m - 1 + 1 = m := by omega
  unfold prefixRow prefixInd
  rw [hm1]
  split_ifs <;> first | omega | norm_num

theorem abs_prefixRow_le_one (a b n : ℕ) : |prefixRow a b n| ≤ 1 := by
  unfold prefixRow prefixInd
  split_ifs <;> first | omega | norm_num

/-! ### `RepBounded` cone combinators -/

theorem RepBounded.nonneg {L : ℕ} {B : ℝ} {g : ℕ → ℝ}
    (h : RepBounded L B g) : 0 ≤ B := by
  rcases h with ⟨c, _, _, hB⟩
  exact (Finset.sum_nonneg fun p _ =>
    mul_nonneg (rho_nonneg p.1 p.2) (abs_nonneg (c p))).trans hB

theorem RepBounded.apply_zero {L : ℕ} {B : ℝ} {g : ℕ → ℝ}
    (h : RepBounded L B g) : g 0 = 0 := by
  rcases h with ⟨c, _, hg, _⟩
  rw [← hg 0]
  simp

theorem RepBounded.apply_of_gt {L : ℕ} {B : ℝ} {g : ℕ → ℝ}
    (h : RepBounded L B g) {n : ℕ} (hn : L < n) : g n = 0 := by
  rcases h with ⟨c, _, hg, _⟩
  rw [← hg n]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [mem_splitPairs] at hp
  rw [prefixRow_of_gt (by omega : p.1 + p.2 < n), mul_zero]

theorem RepBounded.zero_zero (L : ℕ) : RepBounded L 0 (fun _ => 0) :=
  ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp, by simp⟩

theorem RepBounded.congr {L : ℕ} {B : ℝ} {g₁ g₂ : ℕ → ℝ}
    (h : RepBounded L B g₁) (hfg : ∀ n : ℕ, g₁ n = g₂ n) :
    RepBounded L B g₂ := by
  rcases h with ⟨c, hc_supp, hc_rep, hc_bound⟩
  exact ⟨c, hc_supp, fun n => (hc_rep n).trans (hfg n), hc_bound⟩

theorem RepBounded.mono_bound {L : ℕ} {B₁ B₂ : ℝ} {g : ℕ → ℝ}
    (h : RepBounded L B₁ g) (hB : B₁ ≤ B₂) :
    RepBounded L B₂ g := by
  rcases h with ⟨c, hc_supp, hc_rep, hc_bound⟩
  exact ⟨c, hc_supp, hc_rep, hc_bound.trans hB⟩

theorem RepBounded.zero (L : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    RepBounded L B (fun _ => 0) :=
  (RepBounded.zero_zero L).mono_bound hB

theorem RepBounded.mono_L {L₁ L₂ : ℕ} {B : ℝ} {g : ℕ → ℝ}
    (hL : L₁ ≤ L₂) (h : RepBounded L₁ B g) :
    RepBounded L₂ B g := by
  rcases h with ⟨c, hc_supp, hc_rep, hc_bound⟩
  have hsub : splitPairs L₁ ⊆ splitPairs L₂ := splitPairs_mono hL
  refine ⟨c, fun p hp => hc_supp p (fun hp₁ => hp (hsub hp₁)), ?_, ?_⟩
  · intro n
    have hsum : ∑ p ∈ splitPairs L₂, c p * prefixRow p.1 p.2 n =
        ∑ p ∈ splitPairs L₁, c p * prefixRow p.1 p.2 n :=
      (Finset.sum_subset hsub fun p _ hp₁ => by rw [hc_supp p hp₁, zero_mul]).symm
    exact hsum.trans (hc_rep n)
  · have hsum : ∑ p ∈ splitPairs L₂, rho p.1 p.2 * |c p| =
        ∑ p ∈ splitPairs L₁, rho p.1 p.2 * |c p| :=
      (Finset.sum_subset hsub fun p _ hp₁ => by rw [hc_supp p hp₁, abs_zero, mul_zero]).symm
    exact (le_of_eq hsum).trans hc_bound

theorem RepBounded.single {L a b : ℕ} (hp : (a, b) ∈ splitPairs L) :
    RepBounded L (rho a b) (prefixRow a b) := by
  refine ⟨fun p => if p = (a, b) then 1 else 0, ?_, ?_, ?_⟩
  · intro p hp_not
    change (if p = (a, b) then (1 : ℝ) else 0) = 0
    by_cases h : p = (a, b)
    · rw [h] at hp_not
      exact False.elim (hp_not hp)
    · exact if_neg h
  · intro n
    change ∑ p ∈ splitPairs L, (if p = (a, b) then (1 : ℝ) else 0) * prefixRow p.1 p.2 n =
        prefixRow a b n
    rw [Finset.sum_eq_single (a, b)
      (fun p _ hne => by rw [if_neg hne, zero_mul])
      (fun hnot => False.elim (hnot hp))]
    change (if (a, b) = (a, b) then (1 : ℝ) else 0) * prefixRow a b n = prefixRow a b n
    rw [if_pos rfl, one_mul]
  · apply le_of_eq
    change ∑ p ∈ splitPairs L, rho p.1 p.2 * |if p = (a, b) then (1 : ℝ) else 0| = rho a b
    rw [Finset.sum_eq_single (a, b)
      (fun p _ hne => by rw [if_neg hne, abs_zero, mul_zero])
      (fun hnot => False.elim (hnot hp))]
    change rho a b * |if (a, b) = (a, b) then (1 : ℝ) else 0| = rho a b
    rw [if_pos rfl, abs_one, mul_one]

theorem RepBounded.single_le {L a b : ℕ} {B : ℝ}
    (hp : (a, b) ∈ splitPairs L) (hB : rho a b ≤ B) :
    RepBounded L B (prefixRow a b) :=
  (RepBounded.single hp).mono_bound hB

theorem RepBounded.smul {L : ℕ} {B : ℝ} {g : ℕ → ℝ}
    (α : ℝ) (h : RepBounded L B g) :
    RepBounded L (|α| * B) (fun n => α * g n) := by
  rcases h with ⟨c, hc_supp, hc_rep, hc_bound⟩
  refine ⟨fun p => α * c p, ?_, ?_, ?_⟩
  · intro p hp
    change α * c p = 0
    rw [hc_supp p hp, mul_zero]
  · intro n
    calc ∑ p ∈ splitPairs L, (α * c p) * prefixRow p.1 p.2 n
        = ∑ p ∈ splitPairs L, α * (c p * prefixRow p.1 p.2 n) :=
          Finset.sum_congr rfl fun p _ => mul_assoc α (c p) _
      _ = α * ∑ p ∈ splitPairs L, c p * prefixRow p.1 p.2 n := by
          rw [← Finset.mul_sum]
      _ = α * g n := by rw [hc_rep n]
  · calc ∑ p ∈ splitPairs L, rho p.1 p.2 * |α * c p|
        = ∑ p ∈ splitPairs L, |α| * (rho p.1 p.2 * |c p|) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [abs_mul]
          ring
      _ = |α| * ∑ p ∈ splitPairs L, rho p.1 p.2 * |c p| := by
          rw [← Finset.mul_sum]
      _ ≤ |α| * B :=
          mul_le_mul_of_nonneg_left hc_bound (abs_nonneg α)

theorem RepBounded.neg {L : ℕ} {B : ℝ} {g : ℕ → ℝ}
    (h : RepBounded L B g) :
    RepBounded L B (fun n => -g n) :=
  ((RepBounded.smul (-1 : ℝ) h).mono_bound
    (le_of_eq (by rw [abs_neg, abs_one, one_mul]))).congr (fun n => by ring)

theorem RepBounded.add {L : ℕ} {B₁ B₂ : ℝ} {g₁ g₂ : ℕ → ℝ}
    (h₁ : RepBounded L B₁ g₁) (h₂ : RepBounded L B₂ g₂) :
    RepBounded L (B₁ + B₂) (fun n => g₁ n + g₂ n) := by
  rcases h₁ with ⟨c₁, hc₁_supp, hc₁_rep, hc₁_bound⟩
  rcases h₂ with ⟨c₂, hc₂_supp, hc₂_rep, hc₂_bound⟩
  refine ⟨fun p => c₁ p + c₂ p, ?_, ?_, ?_⟩
  · intro p hp
    change c₁ p + c₂ p = 0
    rw [hc₁_supp p hp, hc₂_supp p hp, add_zero]
  · intro n
    calc ∑ p ∈ splitPairs L, (c₁ p + c₂ p) * prefixRow p.1 p.2 n
        = ∑ p ∈ splitPairs L,
            (c₁ p * prefixRow p.1 p.2 n + c₂ p * prefixRow p.1 p.2 n) :=
          Finset.sum_congr rfl fun p _ => add_mul (c₁ p) (c₂ p) _
      _ = (∑ p ∈ splitPairs L, c₁ p * prefixRow p.1 p.2 n) +
            (∑ p ∈ splitPairs L, c₂ p * prefixRow p.1 p.2 n) := by
          rw [Finset.sum_add_distrib]
      _ = g₁ n + g₂ n := by rw [hc₁_rep n, hc₂_rep n]
  · calc ∑ p ∈ splitPairs L, rho p.1 p.2 * |c₁ p + c₂ p|
        ≤ ∑ p ∈ splitPairs L, (rho p.1 p.2 * |c₁ p| + rho p.1 p.2 * |c₂ p|) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left
            (abs_add_le (c₁ p) (c₂ p)) (rho_nonneg p.1 p.2)
      _ = (∑ p ∈ splitPairs L, rho p.1 p.2 * |c₁ p|) +
            (∑ p ∈ splitPairs L, rho p.1 p.2 * |c₂ p|) := by
          rw [Finset.sum_add_distrib]
      _ ≤ B₁ + B₂ := add_le_add hc₁_bound hc₂_bound

theorem RepBounded.sub {L : ℕ} {B₁ B₂ : ℝ} {g₁ g₂ : ℕ → ℝ}
    (h₁ : RepBounded L B₁ g₁) (h₂ : RepBounded L B₂ g₂) :
    RepBounded L (B₁ + B₂) (fun n => g₁ n - g₂ n) :=
  (h₁.add h₂.neg).congr (fun n => by ring)

theorem RepBounded.finset_sum {ι : Type*} (s : Finset ι) {L : ℕ}
    (B : ι → ℝ) (g : ι → ℕ → ℝ)
    (hg : ∀ i ∈ s, RepBounded L (B i) (g i)) :
    RepBounded L (∑ i ∈ s, B i) (fun n => ∑ i ∈ s, g i n) := by
  letI := Classical.decEq ι
  revert hg
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty]
    have hg0 : ∀ n : ℕ, (0 : ℝ) = ∑ i ∈ (∅ : Finset ι), g i n :=
      fun n => by rw [Finset.sum_empty]
    exact (RepBounded.zero_zero L).congr hg0
  · intro a t hat ih hg
    have ha_rep : RepBounded L (B a) (g a) :=
      hg a (Finset.mem_insert_self a t)
    have ht_rep : RepBounded L (∑ i ∈ t, B i) (fun n => ∑ i ∈ t, g i n) :=
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hB_eq : B a + ∑ i ∈ t, B i = ∑ i ∈ insert a t, B i := by
      rw [Finset.sum_insert hat]
    have hg_eq : ∀ n : ℕ, g a n + ∑ i ∈ t, g i n = ∑ i ∈ insert a t, g i n :=
      fun n => by rw [Finset.sum_insert hat]
    exact ((ha_rep.add ht_rep).mono_bound (le_of_eq hB_eq)).congr hg_eq

theorem RepBounded.finset_sum_le {ι : Type*} (s : Finset ι) {L : ℕ}
    (B : ι → ℝ) {B' : ℝ} (g : ι → ℕ → ℝ)
    (hg : ∀ i ∈ s, RepBounded L (B i) (g i))
    (hB : ∑ i ∈ s, B i ≤ B') :
    RepBounded L B' (fun n => ∑ i ∈ s, g i n) :=
  (RepBounded.finset_sum s B g hg).mono_bound hB

end DesertTargetAudit.UnequalSplit
