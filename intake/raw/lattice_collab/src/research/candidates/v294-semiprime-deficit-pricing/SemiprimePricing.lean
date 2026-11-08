import EndpointBounds

/-!
# V294 finite semiprime deficit graph and signed low-prime pricing

The graph uses the original V287 block, V288 endpoint mass and V291 natural
window. All estimates are conditional on the literal finite box and W rows.
The signed pricing hypothesis does not supply an affordable M or a bound on
the signed logarithmic main sum. No density, cascade or RH assertion occurs.
-/

open Finset

namespace DesertTargetAudit.V294

open DesertTargetAudit.V287 DesertTargetAudit.V291

noncomputable def smallPrimes (x : ℝ) : Finset ℕ :=
  (Finset.Icc 2 (Nat.floor (Real.sqrt x))).filter Nat.Prime

noncomputable def partners (x : ℝ) (q : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (windowN x)).filter
    (fun r => Nat.Prime r ∧ q * r ∈ blk (2 * x) 2)

noncomputable def deficit (g : ℕ → ℝ) (p : ℕ) : ℝ := Real.log p - g p

noncomputable def graphDeficit (x : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ q ∈ smallPrimes x,
    (((partners x q).card : ℝ) * deficit g q +
      ∑ r ∈ partners x q, deficit g r) / (q : ℝ)

noncomputable def graphBudget (x : ℝ) : ℝ :=
  512 * (1 - 1 / Real.sqrt 2) *
    ((Real.log (4 * x)) ^ 2 + 3 * Real.log (4 * x))

theorem smallPrime_bounds {x : ℝ} {q : ℕ} (hq : q ∈ smallPrimes x) :
    Nat.Prime q ∧ 2 ≤ q ∧ (q : ℝ) ≤ Real.sqrt x := by
  obtain ⟨hqI, hqP⟩ := Finset.mem_filter.1 hq
  obtain ⟨hq2, hqf⟩ := Finset.mem_Icc.1 hqI
  refine ⟨hqP, hq2, ?_⟩
  exact (by exact_mod_cast hqf : (q : ℝ) ≤ Nat.floor (Real.sqrt x)).trans
    (Nat.floor_le (Real.sqrt_nonneg _))

theorem smallPrime_window {x : ℝ} (hx : 256 ≤ x) {q : ℕ}
    (hq : q ∈ smallPrimes x) : 1 ≤ q ∧ q ≤ windowN x := by
  have hb := smallPrime_bounds hq
  have hs := Real.sq_sqrt (show 0 ≤ x by linarith)
  have hs0 := Real.sqrt_nonneg x
  have hsx : Real.sqrt x < 4 * x := by nlinarith
  exact ⟨by omega, windowN_bound_of_lt (hb.2.2.trans_lt hsx)⟩

/-- The artificial finite search cap omits no actual prime partner. -/
theorem mem_partners_iff {x : ℝ} (_hx : 256 ≤ x) {q r : ℕ} (hq : 2 ≤ q) :
    r ∈ partners x q ↔ Nat.Prime r ∧ q * r ∈ blk (2 * x) 2 := by
  constructor
  · intro hr
    exact (Finset.mem_filter.1 hr).2
  · rintro ⟨hr, hqr⟩
    have hhi := ((mem_blk (2 * x) 2 (q * r)).1 hqr).2
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have hle : (r : ℝ) ≤ (q * r : ℕ) := by
      push_cast
      nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have hrN := windowN_bound_of_lt (show (r : ℝ) < 4 * x by linarith)
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hr.two_le, hrN⟩, hr, hqr⟩

/-- Exact real interval, including its lower endpoint and excluding its upper. -/
theorem mem_partners_real_iff {x : ℝ} (hx : 256 ≤ x) {q r : ℕ} (hq : 2 ≤ q) :
    r ∈ partners x q ↔ Nat.Prime r ∧
      2 * x / (q : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < 4 * x / (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [mem_partners_iff hx hq, mem_blk]
  push_cast
  rw [div_le_iff₀ hq0, lt_div_iff₀ hq0]
  constructor <;> rintro ⟨hp, hlo, hhi⟩ <;> refine ⟨hp, ?_, ?_⟩ <;> nlinarith

theorem partner_gt_small {x : ℝ} (hx : 256 ≤ x) {q r : ℕ}
    (hq : q ∈ smallPrimes x) (hr : r ∈ partners x q) : q < r := by
  have hb := smallPrime_bounds hq
  have hqr := ((Finset.mem_filter.1 hr).2).2
  have hlo := ((mem_blk (2 * x) 2 (q * r)).1 hqr).1
  have hs := Real.sq_sqrt (show 0 ≤ x by linarith)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hsq : (q : ℝ) ^ 2 ≤ x := by nlinarith [sq_nonneg (Real.sqrt x - q)]
  by_contra h
  have hrq : (r : ℝ) ≤ q := by exact_mod_cast (le_of_not_gt h)
  have hprod := mul_le_mul_of_nonneg_left hrq hq0
  push_cast at hlo
  nlinarith

/-- The original Nat.divisors set of a product of two primes. -/
theorem divisors_prime_mul {q r : ℕ} (hq : Nat.Prime q) (hr : Nat.Prime r) :
    Nat.divisors (q * r) = {1, q, r, q * r} := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  have hn0 : q * r ≠ 0 := mul_ne_zero hq.ne_zero hr.ne_zero
  constructor
  · rintro ⟨hd, _⟩
    by_cases hqd : q ∣ d
    · obtain ⟨a, rfl⟩ := hqd
      have har : a ∣ r := (Nat.mul_dvd_mul_iff_left hq.pos).1 hd
      rcases hr.eq_one_or_self_of_dvd a har with ha | ha
      · exact Or.inr (Or.inl (by simp [ha]))
      · exact Or.inr (Or.inr (Or.inr (by rw [ha])))
    · obtain ⟨k, hk⟩ := hd
      have hqdk : q ∣ d * k := by rw [← hk]; exact dvd_mul_right q r
      rcases hq.dvd_mul.1 hqdk with hqd' | hqk
      · exact False.elim (hqd hqd')
      · obtain ⟨a, rfl⟩ := hqk
        have heq : q * r = q * (d * a) := by simpa [mul_left_comm, mul_assoc] using hk
        have hda : r = d * a := Nat.eq_of_mul_eq_mul_left hq.pos heq
        rcases hr.eq_one_or_self_of_dvd d ⟨a, hda⟩ with hd | hd
        · exact Or.inl hd
        · exact Or.inr (Or.inr (Or.inl hd))
  · intro hd
    refine ⟨?_, hn0⟩
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact dvd_refl _

theorem prime_mul_not_prime {q r : ℕ} (hq : Nat.Prime q) (hr : Nat.Prime r) :
    ¬ Nat.Prime (q * r) := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd q (dvd_mul_right q r) with h | h
  · exact hq.ne_one h
  · have hq2 := hq.two_le
    have hr2 := hr.two_le
    nlinarith

theorem minFac_prime_mul {q r : ℕ} (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hqr : q < r) : (q * r).minFac = q := by
  have hq2 := hq.two_le
  have hr2 := hr.two_le
  have hm := Nat.minFac_prime (show q * r ≠ 1 by nlinarith)
  have hub := Nat.minFac_le_of_dvd hq2 (dvd_mul_right q r)
  rcases hm.dvd_mul.1 (Nat.minFac_dvd (q * r)) with hdq | hdr
  · exact (Nat.prime_dvd_prime_iff_eq hm hq).1 hdq
  · have heq := (Nat.prime_dvd_prime_iff_eq hm hr).1 hdr
    omega

section BoxRows

variable {x : ℝ} (hx : 256 ≤ x) (g : ℕ → ℝ)
  (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
  (hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n)
  (hW : ∀ m, (windowN x + 1) / 2 ≤ m → m ≤ windowN x →
    ∑ d ∈ Nat.divisors m, g d = Real.log m)

include hx hg0 hgB hW

/-- A literal W row gives the deficit on each actual graph edge. -/
theorem semiprime_row {q r : ℕ} (hq : q ∈ smallPrimes x)
    (hr : r ∈ partners x q) : g (q * r) = deficit g q + deficit g r := by
  have hqP := (smallPrime_bounds hq).1
  have hrP := (Finset.mem_filter.1 hr).2.1
  have hqr := (Finset.mem_filter.1 hr).2.2
  have hlt := partner_gt_small hx hq hr
  have hq2 := hqP.two_le
  have hr2 := hrP.two_le
  have hrow := upper_block_mem_row (by linarith : 128 ≤ x) hqr
  have hw := hW (q * r) hrow.1 hrow.2
  have h1 := box_one_eq_zero (by linarith : 128 ≤ x) g hg0 hgB
  have hd : (∑ d ∈ Nat.divisors (q * r), g d) = g 1 + g q + g r + g (q * r) := by
    rw [divisors_prime_mul hqP hrP]
    simp [show 1 ≠ q by omega, show 1 ≠ r by omega,
      show 1 ≠ q * r by nlinarith, show q ≠ r by omega,
      show q ≠ q * r by nlinarith, show r ≠ q * r by nlinarith, add_assoc]
  have hlog : Real.log ((q * r : ℕ) : ℝ) = Real.log q + Real.log r := by
    push_cast
    exact Real.log_mul (by exact_mod_cast hqP.ne_zero) (by exact_mod_cast hrP.ne_zero)
  rw [hd, h1, hlog] at hw
  unfold deficit
  linarith

theorem graphDeficit_eq_semiprime_sum :
    graphDeficit x g = ∑ e ∈ (smallPrimes x).sigma (partners x),
      g (e.1 * e.2) / (e.1 : ℝ) := by
  rw [Finset.sum_sigma]
  unfold graphDeficit
  refine Finset.sum_congr rfl fun q hq => ?_
  calc
    _ = ∑ r ∈ partners x q, (deficit g q + deficit g r) / (q : ℝ) := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ = _ := Finset.sum_congr rfl fun r hr => by rw [semiprime_row hx g hg0 hgB hW hq hr]

end BoxRows

/-- E evaluated on each graph product, retaining its least factor exactly. -/
theorem endpointCoeff_semiprime {x : ℝ} (hx : 256 ≤ x) {q r : ℕ}
    (hq : q ∈ smallPrimes x) (hr : r ∈ partners x q) :
    1 / (512 * (q : ℝ) * Real.sqrt x) ≤ endpointCoeff (2 * x) 2 (q * r) := by
  have hqP := (smallPrime_bounds hq).1
  have hrP := (Finset.mem_filter.1 hr).2.1
  have he := endpointCoeff_composite_lower (by linarith : 128 ≤ 2 * x)
    (Finset.mem_filter.1 hr).2.2 (prime_mul_not_prime hqP hrP)
  have heq : 256 * Real.sqrt 2 * ((q * r).minFac : ℝ) * Real.sqrt (2 * x) =
      512 * (q : ℝ) * Real.sqrt x := by
    rw [minFac_prime_mul hqP hrP (partner_gt_small hx hq hr),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ = 256 * (Real.sqrt 2 * Real.sqrt 2) * (q : ℝ) * Real.sqrt x := by ring
      _ = _ := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rwa [heq] at he

/-- Each product is charged once because its least prime factor recovers q. -/
theorem semiprime_product_injective {x : ℝ} (hx : 256 ≤ x) :
    Set.InjOn (fun e : Sigma (fun _ : ℕ => ℕ) => e.1 * e.2)
      (↑((smallPrimes x).sigma (partners x)) : Set (Sigma (fun _ : ℕ => ℕ))) := by
  intro a ha b hb hab
  change a.1 * a.2 = b.1 * b.2 at hab
  obtain ⟨haq, har⟩ := Finset.mem_sigma.1 ha
  obtain ⟨hbq, hbr⟩ := Finset.mem_sigma.1 hb
  have ham := minFac_prime_mul (smallPrime_bounds haq).1
    (Finset.mem_filter.1 har).2.1 (partner_gt_small hx haq har)
  have hbm := minFac_prime_mul (smallPrime_bounds hbq).1
    (Finset.mem_filter.1 hbr).2.1 (partner_gt_small hx hbq hbr)
  have hq : a.1 = b.1 := by rw [← ham, ← hbm, hab]
  have hr : a.2 = b.2 := by
    have h := hab
    rw [← hq] at h
    exact Nat.eq_of_mul_eq_mul_left (smallPrime_bounds haq).1.pos h
  cases a
  cases b
  simp_all

/-- G1: the all-small-prime graph is bounded by the complete endpoint mass. -/
theorem graphDeficit_le_endpointMass {x : ℝ} (hx : 256 ≤ x) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n)
    (hW : ∀ m, (windowN x + 1) / 2 ≤ m → m ≤ windowN x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m) :
    graphDeficit x g ≤ 512 * Real.sqrt x * V288.endpointMass g (2 * x) 2 := by
  classical
  have hx0 : 0 < x := by linarith
  have hK : 0 < 512 * Real.sqrt x := by positivity
  have hgn : ∀ n ∈ blk (2 * x) 2, 0 ≤ g n := by
    intro n hn
    have hlo := ((mem_blk (2 * x) 2 n).1 hn).1
    have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
    exact hg0 n hn1 (upper_block_mem_row (by linarith : 128 ≤ x) hn).2
  let S := (smallPrimes x).sigma (partners x)
  let T := S.image (fun e => e.1 * e.2)
  have hsub : T ⊆ blk (2 * x) 2 := by
    intro n hn
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hn
    exact (Finset.mem_filter.1 (Finset.mem_sigma.1 he).2).2.2
  have hpoint : ∀ e ∈ S, g (e.1 * e.2) / (e.1 : ℝ) ≤
      (512 * Real.sqrt x) * (endpointCoeff (2 * x) 2 (e.1 * e.2) * g (e.1 * e.2)) := by
    intro e he
    obtain ⟨hq, hr⟩ := Finset.mem_sigma.1 he
    have hq0 : (0 : ℝ) < e.1 := by exact_mod_cast (smallPrime_bounds hq).1.pos
    have hg := hgn (e.1 * e.2) (Finset.mem_filter.1 hr).2.2
    have he := endpointCoeff_semiprime hx hq hr
    calc
      _ = (512 * Real.sqrt x) * ((1 / (512 * (e.1 : ℝ) * Real.sqrt x)) * g (e.1 * e.2)) := by
        field_simp [hq0.ne', (Real.sqrt_pos.2 hx0).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hg) hK.le
  rw [graphDeficit_eq_semiprime_sum hx g hg0 hgB hW]
  calc
    _ ≤ ∑ e ∈ S, (512 * Real.sqrt x) *
        (endpointCoeff (2 * x) 2 (e.1 * e.2) * g (e.1 * e.2)) := Finset.sum_le_sum hpoint
    _ = (512 * Real.sqrt x) * ∑ e ∈ S,
        endpointCoeff (2 * x) 2 (e.1 * e.2) * g (e.1 * e.2) := by rw [Finset.mul_sum]
    _ = (512 * Real.sqrt x) * ∑ n ∈ T, endpointCoeff (2 * x) 2 n * g n := by
      dsimp only [T]
      rw [Finset.sum_image (semiprime_product_injective hx)]
    _ ≤ (512 * Real.sqrt x) * ∑ n ∈ blk (2 * x) 2, endpointCoeff (2 * x) 2 n * g n := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun n hn _ => mul_nonneg (endpointCoeff_nonneg _ _ _) (hgn n hn))
    _ = _ := by rw [endpointMass_eq_sum_endpointCoeff]

/-- G2: the exact frozen localization budget, with no asymptotic replacement. -/
theorem graphDeficit_le_graphBudget {x : ℝ} (hx : 256 ≤ x) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n)
    (hW : ∀ m, (windowN x + 1) / 2 ≤ m → m ≤ windowN x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m)
    (hJB : V288.endpointMass g (2 * x) 2 ≤ V288.localizationR (2 * x) 2) :
    graphDeficit x g ≤ graphBudget x := by
  have hscale := localizationR_two_scaled (show 0 < x by linarith)
  calc
    _ ≤ 512 * Real.sqrt x * V288.endpointMass g (2 * x) 2 :=
      graphDeficit_le_endpointMass hx g hg0 hgB hW
    _ ≤ 512 * Real.sqrt x * V288.localizationR (2 * x) 2 :=
      mul_le_mul_of_nonneg_left hJB (by positivity)
    _ = graphBudget x := by unfold graphBudget; linarith

/-- L: arbitrary signed low-prime coefficients, including zero-degree vertices. -/
theorem signed_lowPrime_pricing {x : ℝ} (hx : 256 ≤ x) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n)
    (hW : ∀ m, (windowN x + 1) / 2 ≤ m → m ≤ windowN x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m)
    (hJB : V288.endpointMass g (2 * x) 2 ≤ V288.localizationR (2 * x) 2)
    (u : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hPrice : ∀ p ∈ smallPrimes x,
      (p : ℝ) * max (-u p) 0 ≤ M * ((partners x p).card : ℝ)) :
    (∑ p ∈ smallPrimes x, u p * g p) ≤
      (∑ p ∈ smallPrimes x, u p * Real.log p) + M * graphBudget x := by
  have hd0 : ∀ p ∈ smallPrimes x, 0 ≤ deficit g p := by
    intro p hp
    have hb := smallPrime_window hx hp
    exact sub_nonneg.2 (hgB p hb.1 hb.2)
  have hpartner0 : ∀ p, 0 ≤ ∑ r ∈ partners x p, deficit g r := by
    intro p
    apply Finset.sum_nonneg
    intro r hr
    have hb := Finset.mem_Icc.1 (Finset.mem_filter.1 hr).1
    exact sub_nonneg.2 (hgB r (by omega) hb.2)
  have hpoint : ∀ p ∈ smallPrimes x, -u p * deficit g p ≤ M *
      ((((partners x p).card : ℝ) * deficit g p +
        ∑ r ∈ partners x p, deficit g r) / (p : ℝ)) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (smallPrime_bounds hp).1.pos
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
    _ = (∑ p ∈ smallPrimes x, u p * Real.log p) + ∑ p ∈ smallPrimes x, -u p * deficit g p := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      unfold deficit
      ring
    _ ≤ (∑ p ∈ smallPrimes x, u p * Real.log p) + M * graphDeficit x g := by
      apply add_le_add_right
      unfold graphDeficit
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hpoint
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
      (graphDeficit_le_graphBudget hx g hg0 hgB hW hJB) hM) _

end DesertTargetAudit.V294
