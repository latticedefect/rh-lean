import RHClose.PolyaWeightedEnergyLimit
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Identification of the full Pólya weighted prime energy

The finite scalar limit of the cancelled cutoff energies bounds every fixed
finite collection of nonnegative prime jump terms.  Fixed-shift convergence
then proves summability of the full Pólya prime series.  Finally, Tannery's
theorem removes both the Pólya cutoff and the moving finite prime level.

The diagonal prime mass is never split from its translated-square
cancellation.  No RH hypothesis, spectral gap, or infinite-energy finiteness
is assumed.

Corpus/API search: `summable_of_sum_range_le`, `tendsto_tsum_of_dominated_convergence`,
`tsum_eq_sum`, moving `Finset.Icc` supports, and `Nat.le_floor_iff` were checked
across vendored Mathlib, SpherePacking, ClassicalRH, PrimeNumberTheoremAnd,
RiemannHypothesis, and RHClose.  The finite scalar supplier is
`PolyaWeightedEnergyLimit.cutoffWeightedEnergy_tendsto`; fixed-shift convergence
and domination come from `PolyaWeightedJumpLimit`.
-/

namespace RHClose.PolyaPrimeEnergyLimit

open Filter
open scoped ArithmeticFunction Topology
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RiemannHypothesis.PairGramExpansion
open RHClose.PolyaMixedCutoff RHClose.PolyaWeightedJumpLimit
open RHClose.WeightedJumpIdentity RHClose.WeightedWeilIdentity
open RHClose.PolyaWeightedEnergyLimit

/-- One term of the full, noncompact Pólya weighted prime energy. -/
noncomputable def fullWeightedPrimeTerm (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (Λ k / Real.sqrt (k : ℝ)) * weightedJump Phi f (Real.log (k : ℝ))

/-- The full Pólya weighted prime energy, once summability is established below. -/
noncomputable def fullWeightedPrimeEnergy (f : ℝ → ℝ) : ℝ :=
  ∑' k : ℕ, fullWeightedPrimeTerm f k

/-- The full-Pólya prime energy truncated at the literal arithmetic level
`P`: every integer `k ≤ P` is present.  The `k = 0` term is harmless because
the von Mangoldt coefficient vanishes there.  This is the cutoff whose index
matches a Brandt wave containing all primes `Q ≤ P` and their powers. -/
noncomputable def fullWeightedPrimeEnergyTo (P : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (P + 1), fullWeightedPrimeTerm f k

/-- The literal `k ≤ P` presentation of `fullWeightedPrimeEnergyTo`. -/
theorem fullWeightedPrimeEnergyTo_eq_Icc (P : ℕ) (f : ℝ → ℝ) :
    fullWeightedPrimeEnergyTo P f =
      ∑ k ∈ Finset.Icc 1 P, fullWeightedPrimeTerm f k := by
  have hrange : Finset.range (P + 1) = insert 0 (Finset.Icc 1 P) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [fullWeightedPrimeEnergyTo, hrange, Finset.sum_insert (by simp)]
  simp [fullWeightedPrimeTerm, ArithmeticFunction.map_zero]

private noncomputable def cutoffPrimeTerm (n : ℕ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (Λ k / Real.sqrt (k : ℝ)) *
    weightedJump (cutoffPhi n) f (Real.log (k : ℝ))

/-- Every full weighted prime term is nonnegative. -/
theorem fullWeightedPrimeTerm_nonneg (f : ℝ → ℝ) (k : ℕ) :
    0 ≤ fullWeightedPrimeTerm f k := by
  unfold fullWeightedPrimeTerm
  exact mul_nonneg
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
    (weightedJump_nonneg Phi f RHClose.PhiPositivity.phiNonneg_holds _)

private theorem cutoffPrimeTerm_nonneg (n : ℕ) (f : ℝ → ℝ) (k : ℕ) :
    0 ≤ cutoffPrimeTerm n f k := by
  unfold cutoffPrimeTerm
  exact mul_nonneg
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
    (weightedJump_cutoff_nonneg n f _)

private theorem cutoffPrimeTerm_zero (n : ℕ) (f : ℝ → ℝ) :
    cutoffPrimeTerm n f 0 = 0 := by
  have hΛ0 : (Λ 0 : ℝ) = 0 := by
    rw [ArithmeticFunction.map_zero]
  simp [cutoffPrimeTerm, hΛ0]

private theorem cutoffPrimeTerm_tendsto {x : ℝ} {f : ℝ → ℝ}
    (hf : IsWindow x f) (k : ℕ) :
    Tendsto (fun n => cutoffPrimeTerm n f k) atTop
      (nhds (fullWeightedPrimeTerm f k)) := by
  unfold cutoffPrimeTerm fullWeightedPrimeTerm
  exact (weightedJump_cutoff_tendsto hf.smooth.continuous
    (isWindow_hasCompactSupport hf) _).const_mul _

private theorem cutoffPrimeTerm_le_full {x : ℝ} {f : ℝ → ℝ}
    (hf : IsWindow x f) (n k : ℕ) :
    cutoffPrimeTerm n f k ≤ fullWeightedPrimeTerm f k := by
  unfold cutoffPrimeTerm fullWeightedPrimeTerm
  apply mul_le_mul_of_nonneg_left _
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
  exact (weightedJump_cutoff_monotone hf.smooth.continuous
    (isWindow_hasCompactSupport hf) _).ge_of_tendsto
      (weightedJump_cutoff_tendsto hf.smooth.continuous
        (isWindow_hasCompactSupport hf) _) n

/-- The moving prime level contains the natural-number cutoff index. -/
theorem natCast_le_cutoffLevel (n : ℕ) : (n : ℝ) ≤ cutoffLevel n := by
  rw [cutoffLevel]
  calc
    (n : ℝ) ≤ 1 + (2 * (n : ℝ) + 2 * taperδ) := by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hδ := taperδ_pos
      linarith
    _ ≤ Real.exp (2 * (n : ℝ) + 2 * taperδ) := by
      simpa only [add_comm] using
        Real.add_one_le_exp (2 * (n : ℝ) + 2 * taperδ)

private theorem nat_le_moving_floor (x : ℝ) {k n : ℕ} (hkn : k ≤ n) :
    k ≤ ⌊max x (cutoffLevel n)⌋₊ := by
  have hkcast : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hkmax : (k : ℝ) ≤ max x (cutoffLevel n) :=
    (hkcast.trans (natCast_le_cutoffLevel n)).trans (le_max_right _ _)
  have hmax0 : 0 ≤ max x (cutoffLevel n) :=
    (zero_le_one.trans (le_of_lt (one_lt_cutoffLevel n))).trans
      (le_max_right _ _)
  exact (Nat.le_floor_iff hmax0).2 hkmax

/-- The full Pólya weighted prime terms form a summable series.  Finiteness is
deduced from the finite scalar cutoff-energy limit rather than assumed. -/
theorem summable_fullWeightedPrimeTerm {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    Summable (fullWeightedPrimeTerm f) := by
  let D : ℝ := weilForm x (fun w => Phi w * f w)
    - 2 * poleMoment (fun w => Phi w * f w) ^ 2
    + (1 / 2) * poleMoment (fun w => Phi w * f w ^ 2)
  have hD : Tendsto (cutoffWeightedEnergy x f) atTop (nhds D) := by
    simpa [D] using cutoffWeightedEnergy_tendsto hx hf
  apply summable_of_sum_range_le (fullWeightedPrimeTerm_nonneg f)
  intro N
  have hpartial : Tendsto
      (fun n => ∑ k ∈ Finset.range N, cutoffPrimeTerm n f k) atTop
      (nhds (∑ k ∈ Finset.range N, fullWeightedPrimeTerm f k)) :=
    tendsto_finset_sum _ fun k _ => cutoffPrimeTerm_tendsto hf k
  apply le_of_tendsto_of_tendsto hpartial hD
  filter_upwards [eventually_ge_atTop N] with n hn
  let s : Finset ℕ := Finset.Icc 1 ⌊max x (cutoffLevel n)⌋₊
  have hsubset : Finset.range N ⊆ (insert 0 s : Finset ℕ) := by
    intro k hk
    by_cases hk0 : k = 0
    · exact Finset.mem_insert.mpr (Or.inl hk0)
    · have hklt : k < N := Finset.mem_range.mp hk
      have hkn : k ≤ n := by omega
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      exact Finset.mem_insert.mpr (Or.inr
        (Finset.mem_Icc.mpr ⟨hk1, nat_le_moving_floor x hkn⟩))
  have hsum : (∑ k ∈ Finset.range N, cutoffPrimeTerm n f k) ≤
      ∑ k ∈ (insert 0 s : Finset ℕ), cutoffPrimeTerm n f k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun k _ _ => cutoffPrimeTerm_nonneg n f k)
  calc
    ∑ k ∈ Finset.range N, cutoffPrimeTerm n f k
        ≤ weightedPrimeEnergy (max x (cutoffLevel n)) (cutoffPhi n) f := by
          calc
            _ ≤ ∑ k ∈ (insert 0 s : Finset ℕ), cutoffPrimeTerm n f k := hsum
            _ = weightedPrimeEnergy (max x (cutoffLevel n)) (cutoffPhi n) f := by
              rw [Finset.sum_insert (by simp [s]), cutoffPrimeTerm_zero, zero_add]
              rfl
    _ ≤ cutoffWeightedEnergy x f n := by
      exact le_add_of_nonneg_left
        (weightedLevyEnergy_nonneg _ _ (cutoffPhi_nonneg n))

/-- The prime-power ledger truncated at the actual arithmetic level `P`
converges to the full Pólya prime energy as `P → ∞`.  Unlike
`weightedPrimeEnergy_cutoff_tendsto`, this theorem does not use the Pólya
kernel-cutoff index as the prime cutoff. -/
theorem fullWeightedPrimeEnergyTo_tendsto {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto (fun P => fullWeightedPrimeEnergyTo P f) atTop
      (nhds (fullWeightedPrimeEnergy f)) := by
  have hsum := summable_fullWeightedPrimeTerm hx hf
  have hpartial := hsum.hasSum.tendsto_sum_nat
  simpa only [fullWeightedPrimeEnergyTo, fullWeightedPrimeEnergy] using
    hpartial.comp (tendsto_add_atTop_nat 1)

private noncomputable def movingPrimeTerm (x : ℝ) (f : ℝ → ℝ)
    (n k : ℕ) : ℝ :=
  if k ∈ Finset.Icc 1 ⌊max x (cutoffLevel n)⌋₊ then cutoffPrimeTerm n f k else 0

private theorem movingPrimeTerm_tendsto {x : ℝ} {f : ℝ → ℝ}
    (hf : IsWindow x f) (k : ℕ) :
    Tendsto (fun n => movingPrimeTerm x f n k) atTop
      (nhds (fullWeightedPrimeTerm f k)) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [movingPrimeTerm, fullWeightedPrimeTerm,
      ArithmeticFunction.map_zero]
  · apply (cutoffPrimeTerm_tendsto hf k).congr'
    filter_upwards [eventually_ge_atTop k] with n hkn
    have hmem : k ∈ Finset.Icc 1 ⌊max x (cutoffLevel n)⌋₊ :=
      Finset.mem_Icc.mpr ⟨hk, nat_le_moving_floor x hkn⟩
    simp [movingPrimeTerm, hmem]

private theorem tsum_movingPrimeTerm_eq (x : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    (∑' k : ℕ, movingPrimeTerm x f n k) =
      weightedPrimeEnergy (max x (cutoffLevel n)) (cutoffPhi n) f := by
  classical
  let s : Finset ℕ := Finset.Icc 1 ⌊max x (cutoffLevel n)⌋₊
  calc
    (∑' k : ℕ, movingPrimeTerm x f n k) =
        ∑ k ∈ s, movingPrimeTerm x f n k := by
          apply tsum_eq_sum (s := s)
          intro k hk
          simp [movingPrimeTerm, s, hk]
    _ = ∑ k ∈ s, cutoffPrimeTerm n f k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [movingPrimeTerm, if_pos (by simpa [s] using hk)]
    _ = weightedPrimeEnergy (max x (cutoffLevel n)) (cutoffPhi n) f := by
      rfl

/-- Removing the Pólya cutoff commutes with the moving finite prime sum. -/
theorem weightedPrimeEnergy_cutoff_tendsto {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun n => weightedPrimeEnergy (max x (cutoffLevel n)) (cutoffPhi n) f)
      atTop (nhds (fullWeightedPrimeEnergy f)) := by
  have hsum := summable_fullWeightedPrimeTerm hx hf
  have ht := tendsto_tsum_of_dominated_convergence
    (f := movingPrimeTerm x f) (g := fullWeightedPrimeTerm f)
    (bound := fullWeightedPrimeTerm f) hsum (movingPrimeTerm_tendsto hf) ?_
  · simpa only [tsum_movingPrimeTerm_eq, fullWeightedPrimeEnergy] using ht
  · filter_upwards with n
    intro k
    by_cases hk : k ∈ Finset.Icc 1 ⌊max x (cutoffLevel n)⌋₊
    · rw [movingPrimeTerm, if_pos hk, Real.norm_eq_abs,
          abs_of_nonneg (cutoffPrimeTerm_nonneg n f k)]
      exact cutoffPrimeTerm_le_full hf n k
    · simp [movingPrimeTerm, hk, fullWeightedPrimeTerm_nonneg]

#print axioms fullWeightedPrimeTerm
#print axioms fullWeightedPrimeEnergy
#print axioms fullWeightedPrimeEnergyTo
#print axioms fullWeightedPrimeEnergyTo_eq_Icc
#print axioms fullWeightedPrimeTerm_nonneg
#print axioms natCast_le_cutoffLevel
#print axioms summable_fullWeightedPrimeTerm
#print axioms fullWeightedPrimeEnergyTo_tendsto
#print axioms weightedPrimeEnergy_cutoff_tendsto

end RHClose.PolyaPrimeEnergyLimit
