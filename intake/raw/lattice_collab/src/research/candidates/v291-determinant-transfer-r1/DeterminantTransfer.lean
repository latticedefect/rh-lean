import EndpointBounds
import WindowLPFindings

/-!
# V291 prime and full determinant transfer: development candidate

These proof bodies use the frozen V282 objects and accepted V288 and V291
E/D suppliers. The owned development build and module-based axiom audit are
recorded alongside this source. Independent intended-object review and final
acceptance remain separate release gates.

P is a relative prime-objective estimate. F additionally assumes the literal
width-four endpoint budget hJU. Neither theorem supplies an absolute signed
estimate of the actual determinant. Every nonprime coordinate is retained.
-/

open Finset

namespace DesertTargetAudit.V291

open DesertTargetAudit.V287

noncomputable def primeObjective (x w : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (V282.blk x w).filter Nat.Prime, V282.kW x w p * g p

/-- The complete complementary part, including every proper prime power. -/
noncomputable def compositeObjective (x w : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ (V282.blk x w).filter (fun n => ¬ Nat.Prime n),
    V282.kW x w n * g n

theorem block_subset_four {x w : ℝ} (_hx : 0 ≤ x) (hw : w = 2 ∨ w = 4) :
    blk x w ⊆ blk x 4 := by
  intro n hn
  obtain ⟨hlo, hhi⟩ := (mem_blk x w n).1 hn
  refine (mem_blk x 4 n).2 ⟨hlo, ?_⟩
  rcases hw with rfl | rfl
  · linarith
  · exact hhi

theorem four_block_mem_box {x : ℝ} (hx : 128 ≤ x) {n : ℕ}
    (hn : n ∈ blk x 4) : 1 ≤ n ∧ n ≤ windowN x := by
  obtain ⟨hlo, hhi⟩ := (mem_blk x 4 n).1 hn
  exact ⟨by exact_mod_cast (show (1 : ℝ) ≤ n by linarith),
    windowN_bound_of_lt hhi⟩

/-- Literal ceiling-block count, via the already proved multiples count at 1. -/
theorem block_card_le_seven_halves {x w : ℝ} (hx : 128 ≤ x)
    (hw : w = 2 ∨ w = 4) : ((V282.blk x w).card : ℝ) ≤ (7 / 2 : ℝ) * x := by
  have hx0 : 0 ≤ x := by linarith
  have hw1 : 1 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  have hc : ((V282.blk x w).card : ℝ) ≤ (w - 1) * x + 1 := by
    have h := V282.card_dvd_le (p := 1) hx0 hw1 (by norm_num)
    simpa only [Nat.one_dvd, Finset.filter_true, Nat.cast_one, div_one] using h
  rcases hw with rfl | rfl <;> nlinarith

/-- The original rpow kernel, with the actual half-open ceiling endpoints. -/
theorem kW_abs_le {x w : ℝ} (hx : 128 ≤ x) (hw : w = 2 ∨ w = 4)
    {a : ℕ} (ha : a ∈ V282.blk x w) :
    |V282.kW x w a| ≤ 7 / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hsxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have ha' := (V282.mem_blk x w a).1 ha
  have ha0 : (0 : ℝ) < a := hx0.trans_le ha'.1
  have ha4 := (mem_blk x 4 a).1 (block_subset_four hx0.le hw ha)
  have hcard := block_card_le_seven_halves hx hw
  have hrec : ∀ n ∈ V282.blk x w, (1 : ℝ) / n ≤ 1 / x := by
    intro n hn
    exact one_div_le_one_div_of_le hx0 ((V282.mem_blk x w n).1 hn).1
  have hpow : ∀ n ∈ V282.blk x w,
      (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / Real.sqrt x := by
    intro n hn
    have hnlo := ((V282.mem_blk x w n).1 hn).1
    have hn0 : (0 : ℝ) < n := hx0.trans_le hnlo
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
    rw [V282.rpow_neg_half hn0]
    have hid : Real.sqrt (n : ℝ) / n = 1 / Real.sqrt (n : ℝ) := by
      field_simp [hn0.ne', hsn.ne']
      nlinarith [Real.mul_self_sqrt hn0.le]
    rw [hid]
    exact one_div_le_one_div_of_le hsx (Real.sqrt_le_sqrt hnlo)
  have hH0 : 0 ≤ ∑ n ∈ V282.blk x w, (1 : ℝ) / n := by
    exact Finset.sum_nonneg fun n _ => div_nonneg (by norm_num) (Nat.cast_nonneg n)
  have hh0 : 0 ≤ ∑ n ∈ V282.blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    exact Finset.sum_nonneg fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hH : (∑ n ∈ V282.blk x w, (1 : ℝ) / n) ≤ 7 / 2 := by
    calc
      _ ≤ ∑ n ∈ V282.blk x w, (1 : ℝ) / x := Finset.sum_le_sum hrec
      _ = ((V282.blk x w).card : ℝ) / x := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ 7 / 2 := (div_le_iff₀ hx0).2 hcard
  have hh : (∑ n ∈ V282.blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      (7 / 2 : ℝ) * Real.sqrt x := by
    calc
      _ ≤ ∑ n ∈ V282.blk x w, (1 : ℝ) / Real.sqrt x := Finset.sum_le_sum hpow
      _ = ((V282.blk x w).card : ℝ) / Real.sqrt x := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (7 / 2 : ℝ) * Real.sqrt x := by
        apply (div_le_iff₀ hsx).2
        nlinarith [hsxx]
  have hsa : Real.sqrt (a : ℝ) ≤ 2 * Real.sqrt x := by
    calc
      _ ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt ha4.2.le
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hprod : Real.sqrt (a : ℝ) * (∑ n ∈ V282.blk x w, (1 : ℝ) / n) ≤
      7 * Real.sqrt x := by
    calc
      _ ≤ (2 * Real.sqrt x) * (7 / 2) :=
        mul_le_mul hsa hH hH0 (by positivity)
      _ = _ := by ring
  have hprod0 := mul_nonneg (Real.sqrt_nonneg (a : ℝ)) hH0
  have hnum : |(∑ n ∈ V282.blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) -
      Real.sqrt a * (∑ n ∈ V282.blk x w, (1 : ℝ) / n)| ≤ 7 * Real.sqrt x := by
    apply abs_le.2
    constructor <;> nlinarith [Real.sqrt_nonneg x]
  rw [V282.kW, abs_div, abs_of_pos ha0]
  calc
    _ ≤ (7 * Real.sqrt x) / a := div_le_div_of_nonneg_right hnum ha0.le
    _ ≤ (7 * Real.sqrt x) / x :=
      div_le_div_of_nonneg_left (by positivity) hx0 ha'.1
    _ = 7 / Real.sqrt x := by
      field_simp [hx0.ne', hsx.ne']
      nlinarith [hsxx]

theorem lowerPrimes_subset_prime_block {x w : ℝ} (hx : 0 ≤ x)
    (hw : w = 2 ∨ w = 4) : lowerPrimes x ⊆ (V282.blk x w).filter Nat.Prime := by
  intro p hp
  obtain ⟨hpB, hpP⟩ := Finset.mem_filter.1 hp
  refine Finset.mem_filter.2 ⟨?_, hpP⟩
  rcases hw with rfl | rfl
  · exact hpB
  · exact block_subset_four hx (Or.inl rfl) hpB

/-- Upper primes use their own W rows; the exact natural Y endpoint is retained. -/
theorem upper_prime_pinned {x : ℝ} (hx : 128 ≤ x) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n)
    (hW : ∀ m, (windowN x + 1) / 2 ≤ m → m ≤ windowN x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m)
    {p : ℕ} (hp : p ∈ blk (2 * x) 2) (hpP : Nat.Prime p) :
    g p = Real.log p := by
  have hrow := upper_block_mem_row hx hp
  have hN := two_le_windowN hx
  exact V282.window_primes_pinned (windowN x) ((windowN x + 1) / 2) g
    (by omega) hg0 hgB hW p hpP hrow.1 hrow.2

/-- The prime distance is supported only on A, without changing the kernel. -/
theorem primeObjective_sub_eq_lower {x w : ℝ} (hx : 128 ≤ x)
    (hw : w = 2 ∨ w = 4) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n)
    (hW : ∀ m, (windowN x + 1) / 2 ≤ m → m ≤ windowN x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m) :
    primeObjective x w g - primeObjective x w ArithmeticFunction.vonMangoldt =
      ∑ p ∈ lowerPrimes x, V282.kW x w p * (g p - Real.log p) := by
  classical
  unfold primeObjective
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ p ∈ (V282.blk x w).filter Nat.Prime,
        V282.kW x w p * (g p - Real.log p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2]
      ring
    _ = _ := by
      symm
      apply Finset.sum_subset (lowerPrimes_subset_prime_block (by linarith) hw)
      intro p hp hpA
      have hp' := Finset.mem_filter.1 hp
      have hpU := (mem_blk x 4 p).1 (block_subset_four (by linarith) hw hp'.1)
      have hplo : 2 * x ≤ (p : ℝ) := by
        by_contra h
        have hp2 : (p : ℝ) < 2 * x := lt_of_not_ge h
        exact hpA (Finset.mem_filter.2 ⟨(mem_blk x 2 p).2 ⟨hpU.1, hp2⟩, hp'.2⟩)
      have hpUpper : p ∈ blk (2 * x) 2 :=
        (mem_blk (2 * x) 2 p).2 ⟨hplo, by linarith [hpU.2]⟩
      rw [upper_prime_pinned hx g hg0 hgB hW hpUpper hp'.2, sub_self, mul_zero]

theorem primeObjective_distance_le_deficit {x w : ℝ} (hx : 128 ≤ x)
    (hw : w = 2 ∨ w = 4) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n)
    (hW : ∀ m, (windowN x + 1) / 2 ≤ m → m ≤ windowN x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m) :
    |primeObjective x w g - primeObjective x w ArithmeticFunction.vonMangoldt| ≤
      (7 / Real.sqrt x) * primeDeficit x g := by
  rw [primeObjective_sub_eq_lower hx hw g hg0 hgB hW]
  calc
    _ ≤ ∑ p ∈ lowerPrimes x, |V282.kW x w p * (g p - Real.log p)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ lowerPrimes x, (7 / Real.sqrt x) * (Real.log p - g p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpI := (Finset.mem_filter.1
        (lowerPrimes_subset_prime_block (by linarith) hw hp)).1
      have hpBox := four_block_mem_box hx (block_subset_four (by linarith) hw hpI)
      have hgp := hgB p hpBox.1 hpBox.2
      rw [abs_mul, abs_of_nonpos (sub_nonpos.2 hgp)]
      have hk := mul_le_mul_of_nonneg_right (kW_abs_le hx hw hpI) (sub_nonneg.2 hgp)
      nlinarith
    _ = _ := by rw [primeDeficit, Finset.mul_sum]

/-- Drop D's common offset only after proving its nonnegativity from the box. -/
theorem primeDeficit_le_localization {x : ℝ} (hx : 128 ≤ x) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n)
    (hW : ∀ m, (windowN x + 1) / 2 ≤ m → m ≤ windowN x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m)
    (hJ : V288.endpointMass g (2 * x) 2 ≤ V288.localizationR (2 * x) 2) :
    primeDeficit x g ≤ 1024 * (1 - 1 / Real.sqrt 2) *
      ((Real.log (4 * x)) ^ 2 + 3 * Real.log (4 * x)) := by
  have h2 : g 2 ≤ Real.log 2 := by
    simpa only [Nat.cast_ofNat] using hgB 2 (by norm_num) (two_le_windowN hx)
  have hoff : 0 ≤ ((lowerPrimes x).card : ℝ) * (Real.log 2 - g 2) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 h2)
  exact (le_add_of_nonneg_right hoff).trans (joint_deficit_le_localization hx g hg0 hgB hW hJ)

/-- P: the reviewed relative prime-objective bound, at widths 2 and 4. -/
theorem primeObjective_distance {x w : ℝ} (hx : 128 ≤ x)
    (hw : w = 2 ∨ w = 4) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n)
    (hW : ∀ m, (windowN x + 1) / 2 ≤ m → m ≤ windowN x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m)
    (hJ : V288.endpointMass g (2 * x) 2 ≤ V288.localizationR (2 * x) 2) :
    |primeObjective x w g - primeObjective x w ArithmeticFunction.vonMangoldt| ≤
      7168 * (1 - 1 / Real.sqrt 2) *
        ((Real.log (4 * x)) ^ 2 + 3 * Real.log (4 * x)) / Real.sqrt x := by
  calc
    _ ≤ (7 / Real.sqrt x) * primeDeficit x g :=
      primeObjective_distance_le_deficit hx hw g hg0 hgB hW
    _ ≤ (7 / Real.sqrt x) * (1024 * (1 - 1 / Real.sqrt 2) *
        ((Real.log (4 * x)) ^ 2 + 3 * Real.log (4 * x))) :=
      mul_le_mul_of_nonneg_left (primeDeficit_le_localization hx g hg0 hgB hW hJ)
        (by positivity)
    _ = _ := by ring

/-- E bounds the total complete composite mass, before any endpoint budget. -/
theorem composite_mass_le_endpointMass {x : ℝ} (hx : 128 ≤ x) (h : ℕ → ℝ)
    (hh : ∀ n ∈ blk x 4, 0 ≤ h n) :
    (∑ n ∈ (blk x 4).filter (fun n => ¬ Nat.Prime n), h n) ≤
      (1024 * x) * V288.endpointMass h x 4 := by
  have hK : 0 < 1024 * x := by linarith
  rw [endpointMass_eq_sum_endpointCoeff]
  calc
    _ ≤ ∑ n ∈ (blk x 4).filter (fun n => ¬ Nat.Prime n),
        (1024 * x) * (endpointCoeff x 4 n * h n) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn' := Finset.mem_filter.1 hn
      have hgn := hh n hn'.1
      have hE := endpointCoeff_composite_four hx hn'.1 hn'.2
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE hgn) hK.le
      calc
        h n = (1024 * x) * ((1 / (1024 * x)) * h n) := by
          field_simp [hK.ne']
        _ ≤ _ := hm
    _ = (1024 * x) * ∑ n ∈ (blk x 4).filter (fun n => ¬ Nat.Prime n),
        endpointCoeff x 4 n * h n := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun n hn _ => mul_nonneg (endpointCoeff_nonneg _ _ _) (hh n hn))

theorem composite_mass_le_localization {x : ℝ} (hx : 128 ≤ x) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
    (hJU : V288.endpointMass g x 4 ≤ V288.localizationR x 4) :
    (∑ n ∈ (blk x 4).filter (fun n => ¬ Nat.Prime n), g n) ≤
      (1024 * x) * V288.localizationR x 4 := by
  calc
    _ ≤ (1024 * x) * V288.endpointMass g x 4 :=
      composite_mass_le_endpointMass hx g (fun n hn =>
        hg0 n (four_block_mem_box hx hn).1 (four_block_mem_box hx hn).2)
    _ ≤ _ := mul_le_mul_of_nonneg_left hJU (by linarith)

/-- Actual Lambda uses the frozen V288 theorem, not a new feasibility premise. -/
theorem composite_vonMangoldt_mass_le_localization {x : ℝ} (hx : 128 ≤ x) :
    (∑ n ∈ (blk x 4).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n) ≤
      (1024 * x) * V288.localizationR x 4 := by
  calc
    _ ≤ (1024 * x) * V288.endpointMass ArithmeticFunction.vonMangoldt x 4 :=
      composite_mass_le_endpointMass hx ArithmeticFunction.vonMangoldt
        (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (V288.endpointMass_vonMangoldt_le x 4 (by linarith) (by norm_num)) (by linarith)

/-- The exact width-four price; no asymptotic estimate is substituted. -/
theorem localizationR_four_scaled {x : ℝ} (hx : 0 < x) :
    Real.sqrt x * V288.localizationR x 4 =
      3 * (Real.log (4 * x)) ^ 2 + 7 * Real.log (4 * x) := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  unfold V288.localizationR
  rw [show Real.sqrt (4 : ℝ) = 2 by norm_num]
  field_simp [hsx.ne']
  ring

/-- Complete composite transfer. Its extra J_U premise remains explicit. -/
theorem compositeObjective_distance {x w : ℝ} (hx : 128 ≤ x)
    (hw : w = 2 ∨ w = 4) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
    (hJU : V288.endpointMass g x 4 ≤ V288.localizationR x 4) :
    |compositeObjective x w g - compositeObjective x w ArithmeticFunction.vonMangoldt| ≤
      14336 * (3 * (Real.log (4 * x)) ^ 2 + 7 * Real.log (4 * x)) := by
  have hx0 : 0 < x := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hK : 0 ≤ 7 / Real.sqrt x := by positivity
  have hgU : ∀ n ∈ blk x 4, 0 ≤ g n := fun n hn =>
    hg0 n (four_block_mem_box hx hn).1 (four_block_mem_box hx hn).2
  have hsub : (V282.blk x w).filter (fun n => ¬ Nat.Prime n) ⊆
      (blk x 4).filter (fun n => ¬ Nat.Prime n) := by
    intro n hn
    have hn' := Finset.mem_filter.1 hn
    exact Finset.mem_filter.2 ⟨block_subset_four hx0.le hw hn'.1, hn'.2⟩
  have hsum : (∑ n ∈ (V282.blk x w).filter (fun n => ¬ Nat.Prime n),
      (g n + ArithmeticFunction.vonMangoldt n)) ≤
      (1024 * x) * V288.localizationR x 4 + (1024 * x) * V288.localizationR x 4 := by
    calc
      _ ≤ ∑ n ∈ (blk x 4).filter (fun n => ¬ Nat.Prime n),
          (g n + ArithmeticFunction.vonMangoldt n) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ =>
          add_nonneg (hgU n (Finset.mem_filter.1 hn).1) ArithmeticFunction.vonMangoldt_nonneg)
      _ = (∑ n ∈ (blk x 4).filter (fun n => ¬ Nat.Prime n), g n) +
          ∑ n ∈ (blk x 4).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n :=
        Finset.sum_add_distrib
      _ ≤ _ := add_le_add (composite_mass_le_localization hx g hg0 hJU)
        (composite_vonMangoldt_mass_le_localization hx)
  have halgebra : (7 / Real.sqrt x) *
      ((1024 * x) * V288.localizationR x 4 + (1024 * x) * V288.localizationR x 4) =
      14336 * (3 * (Real.log (4 * x)) ^ 2 + 7 * Real.log (4 * x)) := by
    have hcancel : x / Real.sqrt x = Real.sqrt x := by
      apply (div_eq_iff hsx.ne').2
      exact (Real.mul_self_sqrt hx0.le).symm
    calc
      _ = 14336 * ((x / Real.sqrt x) * V288.localizationR x 4) := by ring
      _ = 14336 * (Real.sqrt x * V288.localizationR x 4) := by rw [hcancel]
      _ = _ := by rw [localizationR_four_scaled hx0]
  unfold compositeObjective
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ (V282.blk x w).filter (fun n => ¬ Nat.Prime n),
        |V282.kW x w n * g n - V282.kW x w n * ArithmeticFunction.vonMangoldt n| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ (V282.blk x w).filter (fun n => ¬ Nat.Prime n),
        (7 / Real.sqrt x) * (g n + ArithmeticFunction.vonMangoldt n) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hnI := (Finset.mem_filter.1 hn).1
      have hgn := hgU n (block_subset_four hx0.le hw hnI)
      have hln : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have hdiff : |g n - ArithmeticFunction.vonMangoldt n| ≤
          g n + ArithmeticFunction.vonMangoldt n := by
        apply abs_le.2
        constructor <;> linarith
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (kW_abs_le hx hw hnI) hdiff (abs_nonneg _) hK
    _ = (7 / Real.sqrt x) * ∑ n ∈ (V282.blk x w).filter (fun n => ¬ Nat.Prime n),
        (g n + ArithmeticFunction.vonMangoldt n) := by rw [Finset.mul_sum]
    _ ≤ (7 / Real.sqrt x) *
        ((1024 * x) * V288.localizationR x 4 + (1024 * x) * V288.localizationR x 4) :=
      mul_le_mul_of_nonneg_left hsum hK
    _ = _ := halgebra

/-- The full finite prime/nonprime partition, without dropping any coordinate. -/
theorem deltaW_eq_prime_add_composite (x w : ℝ) (g : ℕ → ℝ) :
    V282.deltaW x w g = primeObjective x w g + compositeObjective x w g := by
  classical
  unfold V282.deltaW primeObjective compositeObjective
  exact (Finset.sum_filter_add_sum_filter_not (V282.blk x w) Nat.Prime
    (fun n => V282.kW x w n * g n)).symm

/-- F: exact full determinant distance with the additional J_U hypothesis. -/
theorem full_determinant_distance {x w : ℝ} (hx : 128 ≤ x)
    (hw : w = 2 ∨ w = 4) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n)
    (hW : ∀ m, (windowN x + 1) / 2 ≤ m → m ≤ windowN x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m)
    (hJ : V288.endpointMass g (2 * x) 2 ≤ V288.localizationR (2 * x) 2)
    (hJU : V288.endpointMass g x 4 ≤ V288.localizationR x 4) :
    |V282.deltaW x w g - V282.detBlk x w| ≤
      7168 * (1 - 1 / Real.sqrt 2) *
        ((Real.log (4 * x)) ^ 2 + 3 * Real.log (4 * x)) / Real.sqrt x +
      14336 * (3 * (Real.log (4 * x)) ^ 2 + 7 * Real.log (4 * x)) := by
  rw [V282.detBlk_eq_deltaW x w (by linarith),
    deltaW_eq_prime_add_composite, deltaW_eq_prime_add_composite]
  have hid : primeObjective x w g + compositeObjective x w g -
      (primeObjective x w ArithmeticFunction.vonMangoldt +
        compositeObjective x w ArithmeticFunction.vonMangoldt) =
      (primeObjective x w g - primeObjective x w ArithmeticFunction.vonMangoldt) +
        (compositeObjective x w g - compositeObjective x w ArithmeticFunction.vonMangoldt) := by ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add
    (primeObjective_distance hx hw g hg0 hgB hW hJ)
    (compositeObjective_distance hx hw g hg0 hJU))

end DesertTargetAudit.V291
