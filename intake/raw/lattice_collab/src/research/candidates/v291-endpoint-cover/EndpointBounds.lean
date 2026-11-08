import EndpointCoeffDeficit

/-!
# V291 composite coefficient and joint-deficit bounds

Development proof source for intended endpoints E/D. Uses the source-matched
V288 endpoint mass and the literal remote half-open quarter. Independent
intended-object review and acceptance remain separate from development builds.
-/

open Finset

namespace DesertTargetAudit.V291

open DesertTargetAudit.V287

/-- The exact remote half-open interval; real endpoints are retained. -/
private noncomputable def remoteQuarter (x : ℝ) (n : ℕ) : Finset ℕ :=
  if (n : ℝ) ≤ 3 * x / 2 then
    Finset.Ico ⌈7 * x / 4⌉₊ ⌈2 * x⌉₊
  else Finset.Ico ⌈x⌉₊ ⌈5 * x / 4⌉₊

private theorem remoteQuarter_geometry {x : ℝ} (hx : 128 ≤ x) {n m : ℕ}
    (hm : m ∈ remoteQuarter x n) :
    m ∈ blk x 2 ∧ m ≠ n ∧ x / 4 ≤ |(m : ℝ) - n| := by
  by_cases hs : (n : ℝ) ≤ 3 * x / 2
  · have hm' : 7 * x / 4 ≤ (m : ℝ) ∧ (m : ℝ) < 2 * x := by
      simpa only [remoteQuarter, if_pos hs, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
        using hm
    have hsep : x / 4 ≤ (m : ℝ) - n := by linarith
    refine ⟨(mem_blk x 2 m).2 ⟨by linarith, hm'.2⟩, ?_, ?_⟩
    · intro hmn
      subst m
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ (m : ℝ) - n)]
      exact hsep
  · have hm' : x ≤ (m : ℝ) ∧ (m : ℝ) < 5 * x / 4 := by
      simpa only [remoteQuarter, if_neg hs, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
        using hm
    have hside : 3 * x / 2 < (n : ℝ) := lt_of_not_ge hs
    have hsep : x / 4 ≤ (n : ℝ) - m := by linarith
    refine ⟨(mem_blk x 2 m).2 ⟨hm'.1, by linarith⟩, ?_, ?_⟩
    · intro hmn
      subst m
      linarith
    · rw [abs_of_nonpos (by linarith : (m : ℝ) - n ≤ 0)]
      linarith

private theorem remoteQuarter_count {x : ℝ} (hx : 128 ≤ x) {n : ℕ}
    (hn : n ∈ blk x 2) (hnp : ¬ Nat.Prime n) :
    x / (8 * (n.minFac : ℝ)) ≤
      (((remoteQuarter x n).filter (fun m => n.minFac ∣ m)).card : ℝ) := by
  have hscale := (composite_minFac_scale hx hn hnp).2.2
  by_cases hs : (n : ℝ) ≤ 3 * x / 2
  · rw [remoteQuarter, if_pos hs]
    exact quarter_multiples_card_lower (by linarith) (by ring) (Nat.minFac_pos n) hscale
  · rw [remoteQuarter, if_neg hs]
    exact quarter_multiples_card_lower (by linarith) (by ring) (Nat.minFac_pos n) hscale

/-- Difference of squares transfers the actual separation to a square-root gap. -/
theorem remote_sqrt_gap_lower {x : ℝ} (hx : 128 ≤ x) {m n : ℕ}
    (hm : m ∈ blk x 2) (hn : n ∈ blk x 2)
    (hsep : x / 4 ≤ |(m : ℝ) - n|) :
    Real.sqrt x / (8 * Real.sqrt 2) ≤ |Real.sqrt m - Real.sqrt n| := by
  have hx0 : 0 < x := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hs2 : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hm2 := ((mem_blk x 2 m).1 hm).2
  have hn2 := ((mem_blk x 2 n).1 hn).2
  have hsm := Real.sq_sqrt (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hsn := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hsxx := Real.mul_self_sqrt hx0.le
  have hsum : Real.sqrt m + Real.sqrt n ≤ 2 * Real.sqrt 2 * Real.sqrt x := by
    have hmS := Real.sqrt_le_sqrt hm2.le
    have hnS := Real.sqrt_le_sqrt hn2.le
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hmS hnS
    linarith
  have hid : |(m : ℝ) - n| =
      |Real.sqrt m - Real.sqrt n| * (Real.sqrt m + Real.sqrt n) := by
    calc
      |(m : ℝ) - n| =
          |(Real.sqrt m - Real.sqrt n) * (Real.sqrt m + Real.sqrt n)| := by
        congr 1
        nlinarith
      _ = _ := by
        rw [abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hprod := mul_le_mul_of_nonneg_left hsum (abs_nonneg (Real.sqrt m - Real.sqrt n))
  rw [hid] at hsep
  have hL : x / 4 ≤ |Real.sqrt m - Real.sqrt n| *
      (2 * Real.sqrt 2 * Real.sqrt x) := hsep.trans hprod
  have hcancel : Real.sqrt x * Real.sqrt x ≤
      Real.sqrt x * (8 * Real.sqrt 2 * |Real.sqrt m - Real.sqrt n|) := by
    nlinarith [hsxx]
  have hlinear := le_of_mul_le_mul_left hcancel hsx
  apply (div_le_iff₀ (by positivity : 0 < 8 * Real.sqrt (2 : ℝ))).2
  nlinarith

/-- Every separated partner has the required uniform contribution. -/
theorem remote_weight_lower {x : ℝ} (hx : 128 ≤ x) {m n : ℕ}
    (hm : m ∈ blk x 2) (hn : n ∈ blk x 2)
    (hsep : x / 4 ≤ |(m : ℝ) - n|) :
    Real.sqrt x / (32 * Real.sqrt 2 * x ^ 2) ≤
      |Real.sqrt m - Real.sqrt n| / ((n : ℝ) * m) := by
  have hx0 : 0 < x := by linarith
  have hm' := (mem_blk x 2 m).1 hm
  have hn' := (mem_blk x 2 n).1 hn
  have hm0 : (0 : ℝ) < m := hx0.trans_le hm'.1
  have hn0 : (0 : ℝ) < n := hx0.trans_le hn'.1
  have hden : 0 < (n : ℝ) * m := mul_pos hn0 hm0
  have hdenup : (n : ℝ) * m ≤ 4 * x ^ 2 := by
    calc
      (n : ℝ) * m ≤ (2 * x) * (2 * x) :=
        mul_le_mul hn'.2.le hm'.2.le hm0.le (by positivity)
      _ = _ := by ring
  have hgap := remote_sqrt_gap_lower hx hm hn hsep
  have hs2ne : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  calc
    Real.sqrt x / (32 * Real.sqrt 2 * x ^ 2) =
        (Real.sqrt x / (8 * Real.sqrt 2)) / (4 * x ^ 2) := by
      field_simp [hx0.ne', hs2ne]; ring
    _ ≤ |Real.sqrt m - Real.sqrt n| / (4 * x ^ 2) :=
      div_le_div_of_nonneg_right hgap (by positivity)
    _ ≤ |Real.sqrt m - Real.sqrt n| / ((n : ℝ) * m) :=
      div_le_div_of_nonneg_left (abs_nonneg _) hden hdenup

private theorem quarter_bound_algebra (x s t p : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hp : 0 < p) (hsx : s * s = x) :
    1 / (256 * t * p * s) = (x / (8 * p)) * (s / (32 * t * x ^ 2)) := by
  rw [← hsx]
  field_simp [hs.ne', ht.ne', hp.ne']; ring

/-- E: every composite in the actual real block, including proper prime powers. -/
theorem endpointCoeff_composite_lower {x : ℝ} (hx : 128 ≤ x) {n : ℕ}
    (hn : n ∈ blk x 2) (hnp : ¬ Nat.Prime n) :
    1 / (256 * Real.sqrt 2 * (n.minFac : ℝ) * Real.sqrt x) ≤
      endpointCoeff x 2 n := by
  have hx0 : 0 < x := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hs2 : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hp0 : (0 : ℝ) < n.minFac := by exact_mod_cast Nat.minFac_pos n
  have hpf := (composite_minFac_scale hx hn hnp).1
  have hnR : (0 : ℝ) < n := hx0.trans_le ((mem_blk x 2 n).1 hn).1
  have hn0 : n ≠ 0 := by exact_mod_cast hnR.ne'
  let S := (remoteQuarter x n).filter (fun m => n.minFac ∣ m)
  have hsub : S ⊆ (blk x 2).filter (fun m => m ≠ n ∧ 1 < Nat.gcd m n) := by
    intro m hm
    have hm' := Finset.mem_filter.1 hm
    have hgeom := remoteQuarter_geometry hx hm'.1
    have hg0 : 0 < Nat.gcd m n := by
      apply Nat.pos_of_ne_zero
      intro hz
      have hz' := Nat.gcd_eq_zero_iff.1 hz
      exact hn0 hz'.2
    have hdg : n.minFac ∣ Nat.gcd m n :=
      Nat.dvd_gcd_iff.2 ⟨hm'.2, Nat.minFac_dvd n⟩
    have hle := Nat.le_of_dvd hg0 hdg
    exact Finset.mem_filter.2 ⟨hgeom.1, hgeom.2.1, by omega⟩
  have hterm : ∀ m ∈ S, Real.sqrt x / (32 * Real.sqrt 2 * x ^ 2) ≤
      |Real.sqrt m - Real.sqrt n| / ((n : ℝ) * m) := by
    intro m hm
    have hgeom := remoteQuarter_geometry hx (Finset.mem_filter.1 hm).1
    exact remote_weight_lower hx hgeom.1 hn hgeom.2.2
  have hcount : x / (8 * (n.minFac : ℝ)) ≤ (S.card : ℝ) :=
    remoteQuarter_count hx hn hnp
  rw [endpointCoeff, if_pos hn]
  calc
    1 / (256 * Real.sqrt 2 * (n.minFac : ℝ) * Real.sqrt x) =
        (x / (8 * (n.minFac : ℝ))) * (Real.sqrt x / (32 * Real.sqrt 2 * x ^ 2)) :=
      quarter_bound_algebra x (Real.sqrt x) (Real.sqrt 2) n.minFac hsx hs2 hp0
        (Real.mul_self_sqrt hx0.le)
    _ ≤ (S.card : ℝ) * (Real.sqrt x / (32 * Real.sqrt 2 * x ^ 2)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = ∑ m ∈ S, Real.sqrt x / (32 * Real.sqrt 2 * x ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ S, |Real.sqrt m - Real.sqrt n| / ((n : ℝ) * m) :=
      Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ (blk x 2).filter (fun m => m ≠ n ∧ 1 < Nat.gcd m n),
        |Real.sqrt m - Real.sqrt n| / ((n : ℝ) * m) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun m _ _ => div_nonneg (abs_nonneg _) (by positivity))

/-- E's coarser uniform form on a width-two block. -/
theorem endpointCoeff_composite_uniform {x : ℝ} (hx : 128 ≤ x) {n : ℕ}
    (hn : n ∈ blk x 2) (hnp : ¬ Nat.Prime n) :
    1 / (512 * x) ≤ endpointCoeff x 2 n := by
  have hx0 : 0 < x := by linarith
  have hp0 : (0 : ℝ) < n.minFac := by exact_mod_cast Nat.minFac_pos n
  have hsq := (composite_minFac_scale hx hn hnp).2.1
  have hn2 := ((mem_blk x 2 n).1 hn).2
  have hpbound : (n.minFac : ℝ) ≤ Real.sqrt 2 * Real.sqrt x := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hs := Real.sq_sqrt (show 0 ≤ 2 * x by positivity)
    have hs0 := Real.sqrt_nonneg (2 * x)
    by_contra h
    have hlt : Real.sqrt (2 * x) < (n.minFac : ℝ) := lt_of_not_ge h
    have hsumpos : 0 < (n.minFac : ℝ) + Real.sqrt (2 * x) := by positivity
    have hmul := mul_pos (sub_pos.2 hlt) hsumpos
    nlinarith
  have hden : 256 * Real.sqrt 2 * (n.minFac : ℝ) * Real.sqrt x ≤ 512 * x := by
    calc
      256 * Real.sqrt 2 * (n.minFac : ℝ) * Real.sqrt x ≤
          256 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt x) * Real.sqrt x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpbound (by positivity)) (Real.sqrt_nonneg _)
      _ = 256 * (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt x * Real.sqrt x) := by ring
      _ = 512 * x := by
        rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.mul_self_sqrt hx0.le]
        ring
  exact (one_div_le_one_div_of_le (by positivity) hden).trans
    (endpointCoeff_composite_lower hx hn hnp)

theorem endpointCoeff_mono_of_block_subset {x w y v : ℝ}
    (hsub : blk x w ⊆ blk y v) {n : ℕ} (hn : n ∈ blk x w) :
    endpointCoeff x w n ≤ endpointCoeff y v n := by
  rw [endpointCoeff, if_pos hn, endpointCoeff, if_pos (hsub hn)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    have hm' := Finset.mem_filter.1 hm
    exact Finset.mem_filter.2 ⟨hsub hm'.1, hm'.2⟩
  · intro m _ _
    exact div_nonneg (abs_nonneg _) (by positivity)

/-- E on the actual width-four block, using its two real half-blocks. -/
theorem endpointCoeff_composite_four {x : ℝ} (hx : 128 ≤ x) {n : ℕ}
    (hn : n ∈ blk x 4) (hnp : ¬ Nat.Prime n) :
    1 / (1024 * x) ≤ endpointCoeff x 4 n := by
  have hx0 : 0 < x := by linarith
  have hn' := (mem_blk x 4 n).1 hn
  by_cases hn2 : (n : ℝ) < 2 * x
  · have hnA : n ∈ blk x 2 := (mem_blk x 2 n).2 ⟨hn'.1, hn2⟩
    have hsub : blk x 2 ⊆ blk x 4 := by
      intro m hm
      obtain ⟨hmlo, hmhi⟩ := (mem_blk x 2 m).1 hm
      exact (mem_blk x 4 m).2 ⟨hmlo, by linarith⟩
    calc
      1 / (1024 * x) ≤ 1 / (512 * x) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      _ ≤ endpointCoeff x 2 n := endpointCoeff_composite_uniform hx hnA hnp
      _ ≤ endpointCoeff x 4 n := endpointCoeff_mono_of_block_subset hsub hnA
  · have hnB : n ∈ blk (2 * x) 2 :=
      (mem_blk (2 * x) 2 n).2 ⟨le_of_not_gt hn2, by linarith [hn'.2]⟩
    have hsub : blk (2 * x) 2 ⊆ blk x 4 := by
      intro m hm
      obtain ⟨hmlo, hmhi⟩ := (mem_blk (2 * x) 2 m).1 hm
      exact (mem_blk x 4 m).2 ⟨by linarith, by linarith⟩
    calc
      1 / (1024 * x) = 1 / (512 * (2 * x)) := by ring
      _ ≤ endpointCoeff (2 * x) 2 n :=
        endpointCoeff_composite_uniform (by linarith) hnB hnp
      _ ≤ endpointCoeff x 4 n := endpointCoeff_mono_of_block_subset hsub hnB

theorem twice_prime_not_prime {p : ℕ} (hp2 : 2 < p) : ¬ Nat.Prime (2 * p) := by
  intro h
  have hd := h.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 p)
  rcases hd with hd | hd <;> omega

/-- The least factor at 2p, derived from prime divisibility and the square bound. -/
theorem minFac_twice_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    (2 * p).minFac = 2 := by
  have hq := Nat.minFac_prime (show 2 * p ≠ 1 by omega)
  have hd := Nat.minFac_dvd (2 * p)
  rcases (hq.dvd_mul).1 hd with hq2 | hqp
  · exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hq2
  · have heq := (Nat.prime_dvd_prime_iff_eq hq hp).1 hqp
    have hsq : (2 * p).minFac ^ 2 ≤ 2 * p :=
      Nat.minFac_sq_le_self (by omega) (twice_prime_not_prime hp2)
    rw [heq] at hsq
    have hpR : (2 : ℝ) < p := by exact_mod_cast hp2
    have hsqR : (p : ℝ) ^ 2 ≤ 2 * p := by exact_mod_cast hsq
    have hmul := mul_pos (sub_pos.2 hpR) (show (0 : ℝ) < p by linarith)
    exfalso
    nlinarith

/-- E at the actual image 2p has exactly the 1024 sqrt(x) denominator. -/
theorem endpointCoeff_twice_lower_prime {x : ℝ} (hx : 128 ≤ x) {p : ℕ}
    (hp : p ∈ lowerPrimes x) :
    1 / (1024 * Real.sqrt x) ≤ endpointCoeff (2 * x) 2 (2 * p) := by
  have hpP : Nat.Prime p := (Finset.mem_filter.1 hp).2
  have hp2 := lower_prime_gt_two hx hp
  have hE := endpointCoeff_composite_lower (by linarith : 128 ≤ 2 * x)
    (twice_lower_mem_upper hp) (twice_prime_not_prime hp2)
  have heq : 256 * Real.sqrt 2 * ((2 * p).minFac : ℝ) * Real.sqrt (2 * x) =
      1024 * Real.sqrt x := by
    rw [minFac_twice_prime hpP hp2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num only [Nat.cast_ofNat]
    calc
      256 * Real.sqrt 2 * 2 * (Real.sqrt 2 * Real.sqrt x) =
          512 * (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt x := by ring
      _ = _ := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [heq] at hE
  exact hE

/-- D before hJ: the actual complete endpoint mass controls the joint deficit. -/
theorem joint_deficit_le_endpointMass {x : ℝ} (hx : 128 ≤ x) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n)
    (hW : ∀ m, (windowN x + 1) / 2 ≤ m → m ≤ windowN x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m) :
    primeDeficit x g + ((lowerPrimes x).card : ℝ) * (Real.log 2 - g 2) ≤
      1024 * Real.sqrt x * V288.endpointMass g (2 * x) 2 := by
  classical
  have hx0 : 0 < x := by linarith
  have hK : 0 < 1024 * Real.sqrt x := by positivity
  have hgn : ∀ n ∈ blk (2 * x) 2, 0 ≤ g n := by
    intro n hn
    have hlo := ((mem_blk (2 * x) 2 n).1 hn).1
    have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
    exact hg0 n hn1 (upper_block_mem_row hx hn).2
  let T := (lowerPrimes x).image (fun p => 2 * p)
  have hsub : T ⊆ blk (2 * x) 2 := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hn
    exact twice_lower_mem_upper hp
  have hinj : Set.InjOn (fun p : ℕ => 2 * p) (↑(lowerPrimes x) : Set ℕ) := by
    intro p hp q hq hpq
    change 2 * p = 2 * q at hpq
    omega
  have hpoint : ∀ p ∈ lowerPrimes x, g (2 * p) ≤
      (1024 * Real.sqrt x) * (endpointCoeff (2 * x) 2 (2 * p) * g (2 * p)) := by
    intro p hp
    have hg := hgn (2 * p) (twice_lower_mem_upper hp)
    have he := endpointCoeff_twice_lower_prime hx hp
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hg) hK.le
    calc
      g (2 * p) = (1024 * Real.sqrt x) *
          ((1 / (1024 * Real.sqrt x)) * g (2 * p)) := by
        field_simp [hK.ne']
      _ ≤ _ := hm
  rw [joint_deficit_eq_twice_sum hx g hg0 hgB hW]
  calc
    (∑ p ∈ lowerPrimes x, g (2 * p)) ≤
        ∑ p ∈ lowerPrimes x,
          (1024 * Real.sqrt x) * (endpointCoeff (2 * x) 2 (2 * p) * g (2 * p)) :=
      Finset.sum_le_sum hpoint
    _ = (1024 * Real.sqrt x) *
        ∑ p ∈ lowerPrimes x, endpointCoeff (2 * x) 2 (2 * p) * g (2 * p) := by
      rw [Finset.mul_sum]
    _ = (1024 * Real.sqrt x) * ∑ n ∈ T, endpointCoeff (2 * x) 2 n * g n := by
      dsimp only [T]
      rw [Finset.sum_image hinj]
    _ ≤ (1024 * Real.sqrt x) *
        ∑ n ∈ blk (2 * x) 2, endpointCoeff (2 * x) 2 n * g n := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun n hn _ => mul_nonneg (endpointCoeff_nonneg _ _ _) (hgn n hn))
    _ = _ := by rw [endpointMass_eq_sum_endpointCoeff]

/-- Exact algebra for the frozen V288 price at B; no asymptotic replacement. -/
theorem localizationR_two_scaled {x : ℝ} (hx : 0 < x) :
    (1024 * Real.sqrt x) * V288.localizationR (2 * x) 2 =
      1024 * (1 - 1 / Real.sqrt 2) *
        ((Real.log (4 * x)) ^ 2 + 3 * Real.log (4 * x)) := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hs2 : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  unfold V288.localizationR
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [show 2 * (2 * x) = 4 * x by ring,
    show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
  field_simp [hsx.ne', hs2.ne']; ring

/-- D with the exact box/W/J hypotheses and the original common offset. -/
theorem joint_deficit_le_localization {x : ℝ} (hx : 128 ≤ x) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n)
    (hW : ∀ m, (windowN x + 1) / 2 ≤ m → m ≤ windowN x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m)
    (hJ : V288.endpointMass g (2 * x) 2 ≤ V288.localizationR (2 * x) 2) :
    primeDeficit x g + ((lowerPrimes x).card : ℝ) * (Real.log 2 - g 2) ≤
      1024 * (1 - 1 / Real.sqrt 2) *
        ((Real.log (4 * x)) ^ 2 + 3 * Real.log (4 * x)) := by
  calc
    _ ≤ 1024 * Real.sqrt x * V288.endpointMass g (2 * x) 2 :=
      joint_deficit_le_endpointMass hx g hg0 hgB hW
    _ ≤ 1024 * Real.sqrt x * V288.localizationR (2 * x) 2 :=
      mul_le_mul_of_nonneg_left hJ (by positivity)
    _ = _ := localizationR_two_scaled (by linarith)

end DesertTargetAudit.V291
