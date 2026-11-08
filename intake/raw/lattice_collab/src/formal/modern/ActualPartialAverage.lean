import RootFibers

open Complex Finset

namespace DesertRoot

/-- The prime choices averaged out at the finite integer cutoff. -/
def outsidePrimes (D : Finset ℕ) (N : ℕ) : Finset ℕ :=
  Nat.primesBelow (N + 1) \ D

/-- Inside the integer cutoff, the finite outside-prime condition is the
full outside-D factorization condition, including all primes above the cutoff. -/
theorem outside_factorization_condition_iff (D : Finset ℕ) (d N n : ℕ)
    (hn : n ∈ Finset.Icc 1 N) :
    (∀ p : outsidePrimes D N, d ∣ n.factorization p) ↔
      ∀ p, p ∉ D → d ∣ n.factorization p := by
  constructor
  · intro h p hpD
    by_cases hp : p ∈ Nat.primesBelow (N + 1)
    · exact h ⟨p, Finset.mem_sdiff.mpr ⟨hp, hpD⟩⟩
    · have h0 : n.factorization p = 0 := by
        by_contra hne
        apply hp
        have hpd := Nat.dvd_of_factorization_pos hne
        have hmem : p ∈ n.primeFactors := by
          rw [← Nat.support_factorization]
          exact Finsupp.mem_support_iff.mpr hne
        rw [Nat.mem_primesBelow]
        obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
        exact ⟨by have := Nat.le_of_dvd (by omega) hpd; omega,
          Nat.prime_of_mem_primeFactors hmem⟩
      rw [h0]
      exact dvd_zero d
  · intro h p
    exact h p (Finset.mem_sdiff.mp p.property).2

open scoped Classical in
/-- Actual averaging of every root choice outside D gives the filtered
partial family, for arbitrary weights. The displayed sum is unnormalized. -/
theorem partial_root_weighted_average {D : Finset ℕ} {d : ℕ}
    (hd : 0 < d) (N : ℕ) (ε : D → Fin d) (b : ℕ → ℂ) :
    ∑ δ : outsidePrimes D N → Fin d, ∑ n ∈ Finset.Icc 1 N,
        Generations.lamN d ε n * Generations.lamN d δ n * b n =
      (d : ℂ) ^ (outsidePrimes D N).card *
        ∑ n ∈ (Finset.Icc 1 N).filter
          (fun n => ∀ p, p ∉ D → d ∣ n.factorization p),
          Generations.lamN d ε n * b n := by
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hcomm : ∀ δ : outsidePrimes D N → Fin d,
      Generations.lamN d ε n * Generations.lamN d δ n * b n =
        Generations.lamN d δ n * (Generations.lamN d ε n * b n) := by
    intro δ
    ring
  simp only [hcomm, ← Finset.sum_mul, Generations.lamN_avg hd,
    outside_factorization_condition_iff D d N n hn]
  split_ifs <;> simp

/-- The literal clock-weight specialization identifies the already defined
filtered partialRootMember with actual outside-prime root averaging. -/
theorem partial_root_cpow_average {D : Finset ℕ} {d : ℕ}
    (hd : 0 < d) (N : ℕ) (ε : D → Fin d) (w : ℂ) :
    ∑ δ : outsidePrimes D N → Fin d, ∑ n ∈ Finset.Icc 1 N,
        Generations.lamN d ε n * Generations.lamN d δ n *
          ((n : ℝ) : ℂ) ^ (-w) =
      (d : ℂ) ^ (outsidePrimes D N).card * partialRootMember D d N w ε := by
  exact partial_root_weighted_average hd N ε (fun n => ((n : ℝ) : ℂ) ^ (-w))

end DesertRoot
