import SemiprimePricing

/-!
# V294 symmetric semiprime deficit pricing

An arbitrary finite set of primes inside the original finite box. All ordered
prime partners and square loops are retained. The factor two pays for the two
possible orientations of a product. No density or cascade supplier is assumed.
-/

open Finset

namespace DesertTargetAudit.V294

open DesertTargetAudit.V287 DesertTargetAudit.V291

noncomputable def symmetricDeficit (x : ℝ) (P : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P, (((partners x p).card : ℝ) * deficit g p +
    ∑ r ∈ partners x p, deficit g r) / (p : ℝ)

theorem symmetricDeficit_eq_pair_sum (x : ℝ) (P : Finset ℕ) (g : ℕ → ℝ) :
    symmetricDeficit x P g = ∑ e ∈ P.sigma (partners x),
      (deficit g e.1 + deficit g e.2) / (e.1 : ℝ) := by
  rw [Finset.sum_sigma]
  unfold symmetricDeficit
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

/-- Unique factorization here needs only prime divisibility and cancellation. -/
theorem prime_product_eq_or_swap {p r q s : ℕ}
    (hp : Nat.Prime p) (_hr : Nat.Prime r) (hq : Nat.Prime q) (hs : Nat.Prime s)
    (heq : p * r = q * s) : (p = q ∧ r = s) ∨ (p = s ∧ r = q) := by
  have hd : p ∣ q * s := by rw [← heq]; exact dvd_mul_right p r
  rcases hp.dvd_mul.1 hd with hdq | hds
  · have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).1 hdq
    refine Or.inl ⟨hpq, ?_⟩
    rw [← hpq] at heq
    exact Nat.eq_of_mul_eq_mul_left hp.pos heq
  · have hps := (Nat.prime_dvd_prime_iff_eq hp hs).1 hds
    refine Or.inr ⟨hps, ?_⟩
    rw [← hps, mul_comm q p] at heq
    exact Nat.eq_of_mul_eq_mul_left hp.pos heq

/-- Every product fibre has at most two ordered pairs, including square loops. -/
theorem symmetric_product_fiber_card_le_two (x : ℝ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≤ windowN x) (n : ℕ) :
    ((P.sigma (partners x)).filter (fun e => e.1 * e.2 = n)).card ≤ 2 := by
  classical
  let F := (P.sigma (partners x)).filter (fun e => e.1 * e.2 = n)
  change F.card ≤ 2
  by_cases hF : F = ∅
  · simp [hF]
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hF
    have ha' := Finset.mem_filter.1 ha
    obtain ⟨hap, har⟩ := Finset.mem_sigma.1 ha'.1
    have hasub : F ⊆ {a, (⟨a.2, a.1⟩ : Sigma (fun _ : ℕ => ℕ))} := by
      intro b hb
      have hb' := Finset.mem_filter.1 hb
      obtain ⟨hbp, hbr⟩ := Finset.mem_sigma.1 hb'.1
      have heq : b.1 * b.2 = a.1 * a.2 := hb'.2.trans ha'.2.symm
      rcases prime_product_eq_or_swap (hP b.1 hbp).1
        (Finset.mem_filter.1 hbr).2.1 (hP a.1 hap).1
        (Finset.mem_filter.1 har).2.1 heq with h | h
      · have he : b = a := by cases a; cases b; simp_all
        simp [he]
      · have he : b = (⟨a.2, a.1⟩ : Sigma (fun _ : ℕ => ℕ)) := by
          cases a; cases b; simp_all
        simp [he]
    exact (Finset.card_le_card hasub).trans Finset.card_le_two

section BoxRows

variable {x : ℝ} (hx : 256 ≤ x) (g : ℕ → ℝ)
  (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
  (hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n)
  (hW : ∀ m, (windowN x + 1) / 2 ≤ m → m ≤ windowN x →
    ∑ d ∈ Nat.divisors m, g d = Real.log m)

include hx hg0 hgB hW

/-- The literal four-divisor identity for any two distinct prime partners. -/
theorem distinct_prime_row {p r : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hne : p ≠ r) (hpr : p * r ∈ blk (2 * x) 2) :
    g (p * r) = deficit g p + deficit g r := by
  have hp2 := hp.two_le
  have hr2 := hr.two_le
  have hrow := upper_block_mem_row (by linarith : 128 ≤ x) hpr
  have hw := hW (p * r) hrow.1 hrow.2
  have h1 := box_one_eq_zero (by linarith : 128 ≤ x) g hg0 hgB
  have hd : (∑ d ∈ Nat.divisors (p * r), g d) = g 1 + g p + g r + g (p * r) := by
    rw [divisors_prime_mul hp hr]
    simp [show 1 ≠ p by omega, show 1 ≠ r by omega,
      show 1 ≠ p * r by nlinarith, hne,
      show p ≠ p * r by nlinarith, show r ≠ p * r by nlinarith, add_assoc]
  have hlog : Real.log ((p * r : ℕ) : ℝ) = Real.log p + Real.log r := by
    push_cast
    exact Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hr.ne_zero)
  rw [hd, h1, hlog] at hw
  unfold deficit
  linarith

/-- A square loop has three divisors, so its row is a different exact identity. -/
theorem prime_square_row {p : ℕ} (hp : Nat.Prime p)
    (hpp : p * p ∈ blk (2 * x) 2) :
    g (p * p) = Real.log p + deficit g p := by
  have hp2 := hp.two_le
  have hrow := upper_block_mem_row (by linarith : 128 ≤ x) hpp
  have hw := hW (p * p) hrow.1 hrow.2
  have h1 := box_one_eq_zero (by linarith : 128 ≤ x) g hg0 hgB
  have hd : (∑ d ∈ Nat.divisors (p * p), g d) = g 1 + g p + g (p * p) := by
    rw [divisors_prime_mul hp hp]
    simp [show 1 ≠ p by omega, show 1 ≠ p * p by nlinarith,
      show p ≠ p * p by nlinarith, add_assoc]
  have hlog : Real.log ((p * p : ℕ) : ℝ) = Real.log p + Real.log p := by
    push_cast
    exact Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hp.ne_zero)
  rw [hd, h1, hlog] at hw
  unfold deficit
  linarith

/-- The box at the loop vertex makes twice its deficit affordable by the row. -/
theorem prime_pair_deficit_le_row {p r : ℕ} (hp : Nat.Prime p)
    (hpN : p ≤ windowN x) (hr : r ∈ partners x p) :
    deficit g p + deficit g r ≤ g (p * r) := by
  have hrP := (Finset.mem_filter.1 hr).2.1
  have hpr := (Finset.mem_filter.1 hr).2.2
  by_cases heq : p = r
  · subst r
    have hs := prime_square_row hx g hg0 hgB hW hp hpr
    have hgp := hg0 p (by have hp2 := hp.two_le; omega) hpN
    unfold deficit at hs ⊢
    linarith
  · exact (distinct_prime_row hx g hg0 hgB hW hp hrP heq hpr).ge

end BoxRows

/-- Accepted E controls every ordered pair; no order or nonsquare condition. -/
theorem endpointCoeff_prime_pair {x : ℝ} (hx : 256 ≤ x) {p r : ℕ}
    (hp : Nat.Prime p) (hr : r ∈ partners x p) :
    1 / (512 * (p : ℝ) * Real.sqrt x) ≤ endpointCoeff (2 * x) 2 (p * r) := by
  have hrP := (Finset.mem_filter.1 hr).2.1
  have he := endpointCoeff_composite_lower (by linarith : 128 ≤ 2 * x)
    (Finset.mem_filter.1 hr).2.2 (prime_mul_not_prime hp hrP)
  have heq : 256 * Real.sqrt 2 * ((p * r).minFac : ℝ) * Real.sqrt (2 * x) =
      512 * ((p * r).minFac : ℝ) * Real.sqrt x := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ = 256 * (Real.sqrt 2 * Real.sqrt 2) * ((p * r).minFac : ℝ) * Real.sqrt x := by ring
      _ = _ := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [heq] at he
  have hmin : ((p * r).minFac : ℝ) ≤ p := by
    exact_mod_cast Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p r)
  have hm0 : (0 : ℝ) < (p * r).minFac := by exact_mod_cast Nat.minFac_pos (p * r)
  have hx0 : 0 < x := by linarith
  calc
    _ ≤ 1 / (512 * ((p * r).minFac : ℝ) * Real.sqrt x) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin (by norm_num))
        (Real.sqrt_nonneg _)
    _ ≤ _ := he

/-- SG1: all orientations and loops fit twice the original graph's mass price. -/
theorem symmetricDeficit_le_endpointMass {x : ℝ} (hx : 256 ≤ x)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≤ windowN x) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n)
    (hW : ∀ m, (windowN x + 1) / 2 ≤ m → m ≤ windowN x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m) :
    symmetricDeficit x P g ≤ 1024 * Real.sqrt x * V288.endpointMass g (2 * x) 2 := by
  classical
  have hx0 : 0 < x := by linarith
  have hK : 0 < 512 * Real.sqrt x := by positivity
  have hgn : ∀ n ∈ blk (2 * x) 2, 0 ≤ g n := by
    intro n hn
    have hlo := ((mem_blk (2 * x) 2 n).1 hn).1
    have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
    exact hg0 n hn1 (upper_block_mem_row (by linarith : 128 ≤ x) hn).2
  let S := P.sigma (partners x)
  let C := fun n => endpointCoeff (2 * x) 2 n * g n
  have hC : ∀ n ∈ blk (2 * x) 2, 0 ≤ C n := by
    intro n hn
    exact mul_nonneg (endpointCoeff_nonneg _ _ _) (hgn n hn)
  have hmaps : ∀ e ∈ S, e.1 * e.2 ∈ blk (2 * x) 2 := by
    intro e he
    exact (Finset.mem_filter.1 (Finset.mem_sigma.1 he).2).2.2
  have hpoint : ∀ e ∈ S, (deficit g e.1 + deficit g e.2) / (e.1 : ℝ) ≤
      (512 * Real.sqrt x) * C (e.1 * e.2) := by
    intro e he
    obtain ⟨hp, hr⟩ := Finset.mem_sigma.1 he
    have hpP := (hP e.1 hp).1
    have hp0 : (0 : ℝ) < e.1 := by exact_mod_cast hpP.pos
    have hd := prime_pair_deficit_le_row hx g hg0 hgB hW hpP (hP e.1 hp).2 hr
    have hg := hgn (e.1 * e.2) (hmaps e he)
    have hE := endpointCoeff_prime_pair hx hpP hr
    calc
      _ ≤ g (e.1 * e.2) / (e.1 : ℝ) := div_le_div_of_nonneg_right hd hp0.le
      _ = (512 * Real.sqrt x) * ((1 / (512 * (e.1 : ℝ) * Real.sqrt x)) * g (e.1 * e.2)) := by
        field_simp [hp0.ne', (Real.sqrt_pos.2 hx0).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE hg) hK.le
  have hfib : (∑ e ∈ S, C (e.1 * e.2)) ≤ 2 * ∑ n ∈ blk (2 * x) 2, C n := by
    rw [← Finset.sum_fiberwise_of_maps_to' hmaps C, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (((S.filter (fun e => e.1 * e.2 = n)).card : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast symmetric_product_fiber_card_le_two x P hP n
    exact mul_le_mul_of_nonneg_right hc (hC n hn)
  rw [symmetricDeficit_eq_pair_sum]
  calc
    _ ≤ ∑ e ∈ S, (512 * Real.sqrt x) * C (e.1 * e.2) := Finset.sum_le_sum hpoint
    _ = (512 * Real.sqrt x) * ∑ e ∈ S, C (e.1 * e.2) := by rw [Finset.mul_sum]
    _ ≤ (512 * Real.sqrt x) * (2 * ∑ n ∈ blk (2 * x) 2, C n) :=
      mul_le_mul_of_nonneg_left hfib hK.le
    _ = 1024 * Real.sqrt x * ∑ n ∈ blk (2 * x) 2, endpointCoeff (2 * x) 2 n * g n := by
      dsimp only [C]
      ring
    _ = _ := by rw [endpointMass_eq_sum_endpointCoeff]

/-- SG2 uses exactly the same endpoint budget, with a factor two. -/
theorem symmetricDeficit_le_graphBudget {x : ℝ} (hx : 256 ≤ x)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≤ windowN x) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n)
    (hW : ∀ m, (windowN x + 1) / 2 ≤ m → m ≤ windowN x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m)
    (hJB : V288.endpointMass g (2 * x) 2 ≤ V288.localizationR (2 * x) 2) :
    symmetricDeficit x P g ≤ 2 * graphBudget x := by
  calc
    _ ≤ 1024 * Real.sqrt x * V288.endpointMass g (2 * x) 2 :=
      symmetricDeficit_le_endpointMass hx P hP g hg0 hgB hW
    _ ≤ 1024 * Real.sqrt x * V288.localizationR (2 * x) 2 :=
      mul_le_mul_of_nonneg_left hJB (by positivity)
    _ = _ := by
      rw [localizationR_two_scaled (by linarith : 0 < x)]
      unfold graphBudget
      ring

/-- SL keeps arbitrary signed coefficients and permits zero-degree vertices. -/
theorem signed_symmetric_pricing {x : ℝ} (hx : 256 ≤ x)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≤ windowN x) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n)
    (hW : ∀ m, (windowN x + 1) / 2 ≤ m → m ≤ windowN x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m)
    (hJB : V288.endpointMass g (2 * x) 2 ≤ V288.localizationR (2 * x) 2)
    (u : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hPrice : ∀ p ∈ P,
      (p : ℝ) * max (-u p) 0 ≤ M * ((partners x p).card : ℝ)) :
    (∑ p ∈ P, u p * g p) ≤
      (∑ p ∈ P, u p * Real.log p) + 2 * M * graphBudget x := by
  have hd0 : ∀ p ∈ P, 0 ≤ deficit g p := by
    intro p hp
    have hb := hP p hp
    exact sub_nonneg.2 (hgB p (by have hp2 := hb.1.two_le; omega) hb.2)
  have hpartner0 : ∀ p, 0 ≤ ∑ r ∈ partners x p, deficit g r := by
    intro p
    apply Finset.sum_nonneg
    intro r hr
    have hb := Finset.mem_Icc.1 (Finset.mem_filter.1 hr).1
    exact sub_nonneg.2 (hgB r (by omega) hb.2)
  have hpoint : ∀ p ∈ P, -u p * deficit g p ≤ M *
      ((((partners x p).card : ℝ) * deficit g p +
        ∑ r ∈ partners x p, deficit g r) / (p : ℝ)) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).1.pos
    have hprice : max (-u p) 0 ≤ M * ((partners x p).card : ℝ) / (p : ℝ) := by
      apply (le_div_iff₀ hp0).2
      simpa [mul_comm] using hPrice p hp
    calc
      _ ≤ max (-u p) 0 * deficit g p := mul_le_mul_of_nonneg_right (le_max_left _ _) (hd0 p hp)
      _ ≤ (M * ((partners x p).card : ℝ) / (p : ℝ)) * deficit g p :=
        mul_le_mul_of_nonneg_right hprice (hd0 p hp)
      _ = M * (((partners x p).card : ℝ) * deficit g p / (p : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right (hpartner0 p)) hp0.le) hM
  calc
    _ = (∑ p ∈ P, u p * Real.log p) + ∑ p ∈ P, -u p * deficit g p := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      unfold deficit
      ring
    _ ≤ (∑ p ∈ P, u p * Real.log p) + M * symmetricDeficit x P g := by
      apply add_le_add_right
      unfold symmetricDeficit
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hpoint
    _ ≤ (∑ p ∈ P, u p * Real.log p) + M * (2 * graphBudget x) :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (symmetricDeficit_le_graphBudget hx P hP g hg0 hgB hW hJB) hM) _
    _ = _ := by ring

end DesertTargetAudit.V294
