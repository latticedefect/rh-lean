import RHClose.PolyaPrimeEnergyLimit
import RHClose.InvoluteQToP

/-!
# PrimePowerLabelSupport — the canonical nonduplicating tooth labels

The V-basis uses labels `(q,a)` with `q` prime and `a≥1`. This finite support
lists exactly the von-Mangoldt teeth below an outer level, with no duplicate
index. It connects the pair-labelled V trace form to the literal integer
cutoff in `PolyaPrimeEnergyLimit`.
-/

namespace RHClose.PrimePowerLabelSupport

open RHClose.PolyaPrimeEnergyLimit
open Filter RiemannHypothesis
open scoped ArithmeticFunction BigOperators Topology

/-- All prime-power labels strictly below `p`. -/
def primePowerLabels (p : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range p).product (Finset.range p)).filter
    (fun i => i.1.Prime ∧ 0 < i.2 ∧ i.1 ^ i.2 < p)

theorem mem_primePowerLabels_iff {p : ℕ} {i : ℕ × ℕ} :
    i ∈ primePowerLabels p ↔
      i.1 < p ∧ i.2 < p ∧ i.1.Prime ∧ 0 < i.2 ∧ i.1 ^ i.2 < p := by
  simp [primePowerLabels, Finset.mem_product, and_assoc]

/-- The prime-power map is injective on the canonical support. -/
theorem primePowerLabels_injective (p : ℕ)
    {i j : ℕ × ℕ} (hi : i ∈ primePowerLabels p)
    (hj : j ∈ primePowerLabels p)
    (heq : i.1 ^ i.2 = j.1 ^ j.2) : i = j := by
  have hi' := mem_primePowerLabels_iff.mp hi
  have hj' := mem_primePowerLabels_iff.mp hj
  obtain ⟨hq, ha⟩ := Nat.Prime.pow_inj' hi'.2.2.1 hj'.2.2.1
    (by omega) (by omega) heq
  exact Prod.ext hq ha

/-- Every label maps into the true prime-power support below the level. -/
theorem image_primePowerLabels_eq_filter (p : ℕ) :
    (primePowerLabels p).image (fun i => i.1 ^ i.2) =
      (Finset.Ico 1 p).filter IsPrimePow := by
  ext n
  constructor
  · intro hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    have hi' := mem_primePowerLabels_iff.mp hi
    have hq := hi'.2.2.1
    have ha := hi'.2.2.2.1
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_Ico.mpr
      exact ⟨hq.one_le.trans (Nat.le_pow ha), hi'.2.2.2.2⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨i.1, i.2, hq, ha, rfl⟩
  · intro hn
    have hn' := Finset.mem_filter.mp hn
    obtain ⟨q, hqle, a, hale, hq, ha, hpow⟩ :=
      (isPrimePow_nat_iff_bounded n).mp hn'.2
    have hnp : n < p := (Finset.mem_Ico.mp hn'.1).2
    apply Finset.mem_image.mpr
    refine ⟨(q, a), ?_, hpow⟩
    apply mem_primePowerLabels_iff.mpr
    exact ⟨lt_of_le_of_lt hqle hnp, lt_of_le_of_lt hale hnp,
      hq, ha, by simpa [hpow] using hnp⟩

/-- The pair-indexed sum is exactly the literal von-Mangoldt prime-energy
ledger below the level; non-prime-power integers contribute zero. -/
theorem sum_primePowerLabels_eq_primeEnergyBefore
    (p : ℕ) (f : ℝ → ℝ) :
    (∑ i ∈ primePowerLabels p, fullWeightedPrimeTerm f (i.1 ^ i.2)) =
      ∑ n ∈ Finset.Ico 1 p, fullWeightedPrimeTerm f n := by
  classical
  calc
    (∑ i ∈ primePowerLabels p, fullWeightedPrimeTerm f (i.1 ^ i.2)) =
        ∑ n ∈ (primePowerLabels p).image (fun i => i.1 ^ i.2),
          fullWeightedPrimeTerm f n := by
      rw [Finset.sum_image (fun i hi j hj h => primePowerLabels_injective p hi hj h)]
    _ = ∑ n ∈ (Finset.Ico 1 p).filter IsPrimePow,
          fullWeightedPrimeTerm f n := by
      rw [image_primePowerLabels_eq_filter]
    _ = ∑ n ∈ Finset.Ico 1 p, fullWeightedPrimeTerm f n := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : IsPrimePow n
      · simp [hn]
      · have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn
        simp [hn, fullWeightedPrimeTerm, hΛ]

/-- On any cofinal sequence of prime levels, the canonical label ledger
converges to the already-proved full Pólya prime energy. -/
theorem sum_primePowerLabels_tendsto_fullPrime
    (pk : ℕ → ℕ) (hp : Tendsto pk atTop atTop)
    (hprime : ∀ k, (pk k).Prime)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto (fun k => ∑ i ∈ primePowerLabels (pk k),
      fullWeightedPrimeTerm f (i.1 ^ i.2))
      atTop (nhds (fullWeightedPrimeEnergy f)) := by
  have hsub : Tendsto (fun k => pk k - 1) atTop atTop :=
    (Filter.tendsto_sub_atTop_nat 1).comp hp
  have hlimit := (fullWeightedPrimeEnergyTo_tendsto hx hf).comp hsub
  have heq : ∀ k,
      (∑ i ∈ primePowerLabels (pk k), fullWeightedPrimeTerm f (i.1 ^ i.2)) =
        fullWeightedPrimeEnergyTo (pk k - 1) f := by
    intro k
    rw [sum_primePowerLabels_eq_primeEnergyBefore,
      fullWeightedPrimeEnergyTo_eq_Icc]
    apply Finset.sum_congr
    · ext n
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      have hp1 : 1 ≤ pk k := (hprime k).one_le
      omega
    · intro n _
      rfl
  simpa only [heq] using hlimit

end RHClose.PrimePowerLabelSupport

#print axioms RHClose.PrimePowerLabelSupport.primePowerLabels_injective
#print axioms RHClose.PrimePowerLabelSupport.image_primePowerLabels_eq_filter
#print axioms RHClose.PrimePowerLabelSupport.sum_primePowerLabels_eq_primeEnergyBefore
#print axioms RHClose.PrimePowerLabelSupport.sum_primePowerLabels_tendsto_fullPrime
