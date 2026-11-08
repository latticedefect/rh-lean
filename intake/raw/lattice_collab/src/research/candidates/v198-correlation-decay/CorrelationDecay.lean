import UniformEscapeCost

noncomputable section

namespace DesertOctavian.V198

/-- An explicit positive cutoff balances the two already proved error terms.
No upper bound on the cutoff is needed because V197 holds for every ε > 0. -/
theorem correlation_cutoff_balance (s u : ℝ) (hs : 0 < s) (hu : 0 < u) :
    ∃ ε : ℝ, 0 < ε ∧
      (s * (2 * ε)) ^ (1 / 3840 : ℝ) =
        (2 : ℝ) ^ (1 / 3840 : ℝ) * (s ^ 2 / u) ^ (1 / 7681 : ℝ) ∧
      ∀ K : ℝ, (K / ε ^ 2) / u = K * (s ^ 2 / u) ^ (1 / 7681 : ℝ) := by
  let a : ℝ := (s ^ 2 / u) ^ (1 / 7681 : ℝ)
  have hx : 0 < s ^ 2 / u := by positivity
  have ha : 0 < a := Real.rpow_pos_of_pos hx _
  have hapow : a ^ 7681 = s ^ 2 / u := by
    simpa only [a, one_div] using
      Real.rpow_inv_natCast_pow hx.le (by decide : (7681 : ℕ) ≠ 0)
  have haroot : (a ^ 3840) ^ (1 / 3840 : ℝ) = a := by
    simpa only [one_div] using
      Real.pow_rpow_inv_natCast ha.le (by decide : (3840 : ℕ) ≠ 0)
  let ε : ℝ := a ^ 3840 / s
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hscale : s * (2 * ε) = 2 * a ^ 3840 := by
    dsimp [ε]
    field_simp
  have hbalance : ε ^ 2 * u * a = 1 := by
    calc
      ε ^ 2 * u * a = a ^ 7681 * u / s ^ 2 := by dsimp [ε]; ring
      _ = (s ^ 2 / u) * u / s ^ 2 := by rw [hapow]
      _ = 1 := by field_simp
  have hinv : 1 / (ε ^ 2 * u) = a := by
    apply (div_eq_iff (ne_of_gt (by positivity : 0 < ε ^ 2 * u))).mpr
    simpa only [mul_comm] using hbalance.symm
  refine ⟨ε, hε, ?_, ?_⟩
  · rw [hscale, Real.mul_rpow (by norm_num) (by positivity), haroot]
  · intro K
    calc
      (K / ε ^ 2) / u = K * (1 / (ε ^ 2 * u)) := by ring
      _ = K * a := by rw [hinv]

/-- One absolute constant bounds the unchanged original outer correlation for
every nonzero real height and every actual ordered whole-profile nonmatch.
Pointwise zero and stationary strata remain in the original sphere integral. -/
theorem actual_outerCorrelation_uniform_decay_nonzero :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m),
      ∀ (b : ShellIndex m) (i j : ShellIndex n),
      ¬ V158.outerProfileMatch n hn m hm b i j →
      ∀ t : ℝ, t ≠ 0 →
        ‖V177.outerCorrelation n hn m hm b i j t‖ ≤
          C * (((m : ℝ) ^ 16 * (n : ℝ) ^ 16) / |t|) ^ (1 / 7681 : ℝ) := by
  obtain ⟨L, hL, hloc⟩ := V191.actual_outerCorrelation_bound_by_escapeCost
  obtain ⟨K, hK, hcost⟩ := V197.actual_composite_uniform_escape_cost
  refine ⟨L * (2 : ℝ) ^ (1 / 3840 : ℝ) + K, by positivity, ?_⟩
  intro n hn m hm b i j hmatch t ht
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  let s : ℝ := (m : ℝ) ^ 8 * (n : ℝ) ^ 8
  have hs : 0 < s := by dsimp [s]; positivity
  have hsquare : s ^ 2 = (m : ℝ) ^ 16 * (n : ℝ) ^ 16 := by dsimp [s]; ring
  obtain ⟨ε, hε, hfirst, hsecond⟩ := correlation_cutoff_balance s |t| hs (abs_pos.mpr ht)
  calc
    ‖V177.outerCorrelation n hn m hm b i j t‖ ≤
        L * (s * (2 * ε)) ^ (1 / 3840 : ℝ) +
          V191.compositeEscapeCost (physicalVec b.1) (physicalVec i.1)
            (physicalVec j.1) ε / |t| := hloc n hn m hm b i j hmatch ε hε t ht
    _ ≤ L * (s * (2 * ε)) ^ (1 / 3840 : ℝ) + (K / ε ^ 2) / |t| :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (hcost n hn m hm b i j ε hε)
        (abs_nonneg t))
    _ = (L * (2 : ℝ) ^ (1 / 3840 : ℝ) + K) *
        (((m : ℝ) ^ 16 * (n : ℝ) ^ 16) / |t|) ^ (1 / 7681 : ℝ) := by
      rw [hfirst, hsecond, hsquare]
      ring

/-- The requested uniform estimate for all real heights with |t| ≥ 1. -/
theorem actual_outerCorrelation_uniform_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m),
      ∀ (b : ShellIndex m) (i j : ShellIndex n),
      ¬ V158.outerProfileMatch n hn m hm b i j →
      ∀ t : ℝ, 1 ≤ |t| →
        ‖V177.outerCorrelation n hn m hm b i j t‖ ≤
          C * (((m : ℝ) ^ 16 * (n : ℝ) ^ 16) / |t|) ^ (1 / 7681 : ℝ) := by
  obtain ⟨C, hC, h⟩ := actual_outerCorrelation_uniform_decay_nonzero
  refine ⟨C, hC, ?_⟩
  intro n hn m hm b i j hmatch t ht
  exact h n hn m hm b i j hmatch t (abs_pos.mp (lt_of_lt_of_le zero_lt_one ht))

end DesertOctavian.V198
