
/-! ## §4 The sum over the levels -/

/-- The weighted sum of `a` over the primes up to `x`. -/
noncomputable def levelSum (x : ℝ) (w : ℕ → ℝ) (a : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, w p * a p

/-- The weighted tails `Σ w(p)(1 − χ(p))` of a character over the primes up to `x`. On the proof path these are the
swap combs that the level traces decompose into. -/
noncomputable def tails (x : ℝ) (w : ℕ → ℝ) (χ : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, w p * (1 - χ p)

/-- `χ₋₈` as a real function. -/
noncomputable def chi8m (n : ℕ) : ℝ := (chi8mZ n : ℝ)
/-- `χ₋₇` as a real function. -/
noncomputable def chi7m (n : ℕ) : ℝ := (chi7mZ n : ℝ)
/-- `χ₋₄` as a real function (equal to the project's `chi4` by `chi4_eq_chi4Z`). -/
noncomputable def chi4R (n : ℕ) : ℝ := (chi4Z n : ℝ)

/-- The trace of `T₂` at level `p` by Eichler's formula at `m = 2`. -/
noncomputable def traceTwo (p : ℕ) : ℝ := (traceTwoZ p : ℝ) / 2

/-- The trace less the eigenvalue `3 = σ₁(2)` of the constant vector: the trace of `T₂` on the cusp space. -/
noncomputable def cuspTraceTwo (p : ℕ) : ℝ := traceTwo p - 3

theorem chi4R_eq (n : ℕ) : chi4R n = RH.Plans.DedekindGaussian.chi4 n := (chi4_eq_chi4Z n).symm

/-- Summed over the primes up to `x` with any weight, the Hecke-2 level trace is half the `χ₋₈` tails plus the `χ₋₇`
tails plus half the `χ₋₄` tails. On the proof path it rewrites the level-summed trace as three swap combs. -/
theorem levelSum_traceTwo (x : ℝ) (w : ℕ → ℝ) :
    levelSum x w traceTwo = (1 / 2) * tails x w chi8m + tails x w chi7m + (1 / 2) * tails x w chi4R := by
  unfold levelSum tails
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold traceTwo traceTwoZ chi8m chi7m chi4R
  push_cast
  ring

/-- Any level data `a` whose doubles are Eichler's count at every prime up to `x` (as the certificates show at each
certified level) has the same level sum. On the proof path it moves certified traces into the swap combs. -/
theorem levelSum_of_traces (x : ℝ) (w : ℕ → ℝ) (a : ℕ → ℝ)
    (ha : ∀ p, p.Prime → p ≤ ⌊x⌋₊ → 2 * a p = (traceTwoZ p : ℝ)) :
    levelSum x w a = (1 / 2) * tails x w chi8m + tails x w chi7m + (1 / 2) * tails x w chi4R := by
  rw [← levelSum_traceTwo]
  unfold levelSum
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hp1, hpp⟩ := Finset.mem_filter.1 hp
  have := ha p hpp (Finset.mem_Icc.1 hp1).2
  unfold traceTwo
  rw [← this]
  ring

/-- The level-summed trace of `T₂` on the cusp space is minus the prime count weighted by `w`, less half the weighted
sums of `χ₋₈ + 2χ₋₇ + χ₋₄`. On the proof path it is the cusp part that Ramanujan at `2` controls, as character sums. -/
theorem levelSum_cuspTraceTwo (x : ℝ) (w : ℕ → ℝ) :
    levelSum x w cuspTraceTwo = - levelSum x w (fun _ => 1)
      - (1 / 2) * (levelSum x w chi8m + 2 * levelSum x w chi7m + levelSum x w chi4R) := by
  unfold levelSum
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold cuspTraceTwo traceTwo traceTwoZ chi8m chi7m chi4R
  push_cast
  ring

/-- `levelSum_traceTwo` with the window weight `log p / √p · autocorr g (log p)`. On the proof path it is the level trace
read against the explicit formula's test function. -/
theorem levelSum_traceTwo_window (x : ℝ) (g : ℝ → ℝ) :
    levelSum x (fun p => Real.log p / Real.sqrt p * RH.Thesis.autocorr g (Real.log p)) traceTwo =
      (1 / 2) * tails x (fun p => Real.log p / Real.sqrt p * RH.Thesis.autocorr g (Real.log p)) chi8m
      + tails x (fun p => Real.log p / Real.sqrt p * RH.Thesis.autocorr g (Real.log p)) chi7m
      + (1 / 2) * tails x (fun p => Real.log p / Real.sqrt p * RH.Thesis.autocorr g (Real.log p)) chi4R :=
  levelSum_traceTwo x _

/-- `levelSum_traceTwo` with the Riesz weight `log p · (x/p − 1)`. On the proof path it is the level trace read against
the Riesz-smoothed prime sums of the one-sided doors. -/
theorem levelSum_traceTwo_riesz (x : ℝ) :
    levelSum x (fun p => Real.log p * (x / p - 1)) traceTwo =
      (1 / 2) * tails x (fun p => Real.log p * (x / p - 1)) chi8m
      + tails x (fun p => Real.log p * (x / p - 1)) chi7m
      + (1 / 2) * tails x (fun p => Real.log p * (x / p - 1)) chi4R :=
  levelSum_traceTwo x _

/-! ## §5 The level sum on the Guinand–Weil door -/

open scoped ArithmeticFunction

/-- The Riesz weight `log p · (x/p − 1)`. -/
noncomputable def rieszW (x : ℝ) (p : ℕ) : ℝ := Real.log p * (x / p - 1)

/-- `χ₋₃` as a real function. -/
noncomputable def chi3R (n : ℕ) : ℝ := (chi3Z n : ℝ)

/-- A level's number of supersingular classes less Eichler's mass `(p − 1)/12`. -/
noncomputable def dimSubMass (p : ℕ) : ℝ := (RH.FillM8.ssCount p : ℝ) - ((p : ℝ) - 1) / 12

/-- The prime-power part of the Riesz sum: `Σ Λ(n)(x/n − 1)` over the non-primes `n ≤ x`. -/
noncomputable def powersRiesz (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime), (Λ n : ℝ) * (x / n - 1)

/-- For `p` not divisible by `4`, dimension minus mass is `(1 − χ₋₄(p))/4 + (1 − χ₋₃(p))/3`. On the proof path it turns
the level count into the two swap combs. -/
theorem dimSubMass_eq (p : ℕ) (hp : ¬ 4 ∣ p) :
    dimSubMass p = (1 - chi4R p) / 4 + (1 - chi3R p) / 3 := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 12 ∧ p = 12 * k + r :=
    ⟨p / 12, p % 12, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod p 12).symm⟩
  unfold dimSubMass chi4R chi3R chi4Z chi3Z RH.FillM8.ssCount
  have hd : (12 * k + r) / 12 = k := by omega
  have hm : (12 * k + r) % 12 = r := by omega
  have h2 : (12 * k + r) % 2 = r % 2 := by omega
  have h4 : (12 * k + r) % 4 = r % 4 := by omega
  have h3 : (12 * k + r) % 3 = r % 3 := by omega
  have h4r : r % 4 ≠ 0 := by omega
  rw [hd, hm, h2, h4, h3]
  push_cast
  interval_cases r <;> first | (exfalso; omega) | (norm_num; done) | (norm_num; linarith)

/-- `dimSubMass_eq` at every prime. -/
theorem dimSubMass_eq_prime (p : ℕ) (hp : p.Prime) :
    dimSubMass p = (1 - chi4R p) / 4 + (1 - chi3R p) / 3 := by
  refine dimSubMass_eq p fun h => ?_
  have h2 : 2 ∣ p := dvd_trans (by norm_num) h
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
  subst this
  omega

/-- With the Riesz weight, the level-summed dimension minus mass is `7/12` of the Riesz prime sum less a quarter of the
`χ₋₄` twist and a third of the `χ₋₃` twist. On the proof path it expresses the untwisted Riesz prime sum through the
Brandt levels. -/
theorem levelSum_dimSubMass (x : ℝ) :
    levelSum x (rieszW x) dimSubMass = (7 / 12) * levelSum x (rieszW x) (fun _ => 1)
      - (1 / 4) * levelSum x (rieszW x) chi4R - (1 / 3) * levelSum x (rieszW x) chi3R := by
  unfold levelSum
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [dimSubMass_eq_prime p (Finset.mem_filter.1 hp).2]
  ring

/-- `Sz` splits into the Riesz-weighted prime sum and the prime-power part. On the proof path it isolates the prime
terms that the levels carry. -/
theorem Sz_eq_levelSum (x : ℝ) :
    RH.GzDoor.Sz x = levelSum x (rieszW x) (fun _ => 1) + powersRiesz x := by
  unfold RH.GzDoor.Sz levelSum powersRiesz
  rw [← Finset.sum_filter_add_sum_filter_not _ Nat.Prime]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2, rieszW, mul_one]

/-- The Guinand–Weil sum `Gz` as the Brandt levels' dimension minus mass with the Riesz weight, the two twisted prime
sums, the prime powers and the main term. On the proof path it is the identity the level door applies. -/
theorem Gz_eq_levels (x : ℝ) :
    RH.GzDoor.Gz x = (12 / 7) * (levelSum x (rieszW x) dimSubMass + (1 / 4) * levelSum x (rieszW x) chi4R
      + (1 / 3) * levelSum x (rieszW x) chi3R) + powersRiesz x - x * Real.log x
      + (1 + Real.eulerMascheroniConstant) * x := by
  rw [RH.GzDoor.Gz, Sz_eq_levelSum, levelSum_dimSubMass]
  ring

/-- A one-sided bound on the Brandt levels' dimension minus mass summed with the Riesz weight, with the two twisted
prime sums and the prime powers, gives RH. On the proof path it is the level-sum door onto `riemannHypothesis_of_Gz_bound`. -/
theorem riemannHypothesis_of_levelRiesz (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      σ * ((12 / 7) * (levelSum x (rieszW x) dimSubMass + (1 / 4) * levelSum x (rieszW x) chi4R
        + (1 / 3) * levelSum x (rieszW x) chi3R) + powersRiesz x - x * Real.log x
        + (1 + Real.eulerMascheroniConstant) * x) ≤ C * x ^ (1 / 2 + ε)) :
    _root_.RiemannHypothesis :=
  RH.GzDoor.riemannHypothesis_of_Gz_bound σ hσ fun ε hε => by
    obtain ⟨C, X0, h⟩ := hbound ε hε
    exact ⟨C, X0, fun x hx => by rw [Gz_eq_levels]; exact h x hx⟩

end RH.LevelJoin.HeckeTwo

#print axioms RH.LevelJoin.HeckeTwo.traceTwo_11
#print axioms RH.LevelJoin.HeckeTwo.traceTwo_293
#print axioms RH.LevelJoin.HeckeTwo.traceSq_11
#print axioms RH.LevelJoin.HeckeTwo.traceSq_293
#print axioms RH.LevelJoin.HeckeTwo.pencilTrace_11
#print axioms RH.LevelJoin.HeckeTwo.pencilTrace_293
#print axioms RH.LevelJoin.HeckeTwo.pencilTrace_nonneg_11
#print axioms RH.LevelJoin.HeckeTwo.pencilTrace_nonneg_293
#print axioms RH.LevelJoin.HeckeTwo.chi4_eq_chi4Z
#print axioms RH.LevelJoin.HeckeTwo.levelSum_traceTwo
#print axioms RH.LevelJoin.HeckeTwo.levelSum_of_traces
#print axioms RH.LevelJoin.HeckeTwo.levelSum_cuspTraceTwo
#print axioms RH.LevelJoin.HeckeTwo.levelSum_traceTwo_window
#print axioms RH.LevelJoin.HeckeTwo.levelSum_traceTwo_riesz
#print axioms RH.LevelJoin.HeckeTwo.Gz_eq_levels
#print axioms RH.LevelJoin.HeckeTwo.riemannHypothesis_of_levelRiesz
