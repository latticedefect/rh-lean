import UpperPrimeBand

open Finset Complex
namespace DesertRoot

/-- The exact exponent window of the original equal-cut arithmetic pairs.
The window may be empty. No logarithmic rounding is suppressed. -/
theorem rootCutPairs_prime_window {D : Finset ℕ} {p d u N : ℕ}
    (hp : p.Prime) (hpD : p ∈ D) (hu : u < d)
    (hlo : p ^ u ≤ N) (hhi : N < p ^ (u + 1)) :
    rootCutPairs D d N p =
      (Finset.Icc (d - u) u).image (fun j => (p ^ j, p ^ (d - j))) := by
  classical
  ext ab
  constructor
  · intro hab
    rcases ab with ⟨a, b⟩
    have h := Finset.mem_filter.mp hab
    have hc := Finset.mem_product.mp h.1
    have haN := (Finset.mem_Icc.mp hc.1).2
    have hbN := (Finset.mem_Icc.mp hc.2).2
    have hadvd : a ∣ p ^ d := ⟨b, h.2.1.symm⟩
    have hbdvd : b ∣ p ^ d := ⟨a, by simpa only [mul_comm] using h.2.1.symm⟩
    obtain ⟨e, _, hae⟩ := (Nat.dvd_prime_pow hp).mp hadvd
    obtain ⟨f, _, hbf⟩ := (Nat.dvd_prime_pow hp).mp hbdvd
    have heu : e ≤ u := by
      by_contra hn
      have he : u + 1 ≤ e := by omega
      have hl := (Nat.pow_le_pow_iff_right hp.one_lt).mpr he
      rw [← hae] at hl
      omega
    have hfu : f ≤ u := by
      by_contra hn
      have hf : u + 1 ≤ f := by omega
      have hl := (Nat.pow_le_pow_iff_right hp.one_lt).mpr hf
      rw [← hbf] at hl
      omega
    have hef : e + f = d := by
      have heq : p ^ (e + f) = p ^ d := by
        rw [pow_add, ← hae, ← hbf]
        exact h.2.1
      exact Nat.le_antisymm
        ((Nat.pow_le_pow_iff_right hp.one_lt).mp heq.le)
        ((Nat.pow_le_pow_iff_right hp.one_lt).mp heq.ge)
    apply Finset.mem_image.mpr
    refine ⟨e, Finset.mem_Icc.mpr ⟨by omega, heu⟩, ?_⟩
    have hfe : d - e = f := by omega
    simp only [hfe, ← hae, ← hbf]
  · intro hab
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hab
    have hj' := Finset.mem_Icc.mp hj
    have hjd : j ≤ d := by omega
    have hdu : d - j ≤ u := by omega
    have hja : p ^ j ≤ N := le_trans
      ((Nat.pow_le_pow_iff_right hp.one_lt).mpr hj'.2) hlo
    have hjb : p ^ (d - j) ≤ N := le_trans
      ((Nat.pow_le_pow_iff_right hp.one_lt).mpr hdu) hlo
    have hpos (e : ℕ) : 1 ≤ p ^ e :=
      Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hpos _, hja⟩,
      Finset.mem_Icc.mpr ⟨hpos _, hjb⟩⟩, ?_, ?_, ?_⟩
    · rw [← pow_add, Nat.add_sub_of_le hjd]
    · intro q hq
      have hqp : p ≠ q := by intro he; exact hq (he ▸ hpD)
      simp [hp.factorization_pow, hqp]
    · intro q hq
      have hqp : p ≠ q := by intro he; exact hq (he ▸ hpD)
      simp [hp.factorization_pow, hqp]

/-- An identity for the existing coefficient, not a replacement coefficient
defined by its geometric-sum formula. -/
theorem rootCutCoefficient_prime_window {D : Finset ℕ} {p d u N : ℕ}
    (hp : p.Prime) (hpD : p ∈ D) (hu : u < d)
    (hlo : p ^ u ≤ N) (hhi : N < p ^ (u + 1)) :
    rootCutCoefficient D d N p =
      ∑ j ∈ Finset.Icc (d - u) u, Generations.rootOf d ^ j := by
  classical
  unfold rootCutCoefficient
  rw [rootCutPairs_prime_window hp hpD hu hlo hhi, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j _
    exact rootColor_prime_power hp hpD
  · intro a _ b _ h
    have heq : p ^ a = p ^ b := congrArg Prod.fst h
    exact Nat.le_antisymm
      ((Nat.pow_le_pow_iff_right hp.one_lt).mp heq.le)
      ((Nat.pow_le_pow_iff_right hp.one_lt).mp heq.ge)

end DesertRoot
