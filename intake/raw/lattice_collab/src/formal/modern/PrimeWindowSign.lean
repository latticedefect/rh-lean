import PrimeWindow
import GeometricWindow

open Finset Complex
namespace DesertRoot

/-- Above the inner prime cutoff, every equal-cut root coefficient is
nonpositive, including the case of an empty exponent window. -/
theorem rootCutCoefficient_prime_nonpos {D : Finset ℕ} {p d N : ℕ}
    (hp : p.Prime) (hpD : p ∈ D) (hd : 1 < d) (hcut : N < p ^ d) :
    (rootCutCoefficient D d N p).re ≤ 0 := by
  classical
  by_cases hN : N = 0
  · subst N
    simp [rootCutCoefficient, rootCutPairs]
  let u := Nat.log p N
  have hu : u < d := Nat.log_lt_of_lt_pow hN hcut
  have hlo : p ^ u ≤ N := Nat.pow_log_le_self p hN
  have hhi : N < p ^ (u + 1) := Nat.lt_pow_succ_log_self hp.one_lt N
  rw [rootCutCoefficient_prime_window hp hpD hu hlo hhi]
  by_cases hwindow : d - u ≤ u
  · exact le_of_lt (central_root_window_re_neg hd (by omega) hwindow hu (by omega))
  · have he : Finset.Icc (d - u) u = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simp [he]

/-- Changing root degree alone preserves the prime sign obstruction under
the original equal cuts N=M^d, at every prime p>M in D. -/
theorem rootCutCoefficient_outer_prime_nonpos {D : Finset ℕ} {p d M : ℕ}
    (hp : p.Prime) (hpD : p ∈ D) (hd : 1 < d) (hMp : M < p) :
    (rootCutCoefficient D d (M ^ d) p).re ≤ 0 := by
  apply rootCutCoefficient_prime_nonpos hp hpD hd
  exact Nat.pow_lt_pow_left hMp (by omega)

/-- A positive actual prime coefficient requires admitting the entire
prime-power divisor range; depth growth alone does not suffice. -/
theorem positive_prime_coefficient_requires_full_cut {D : Finset ℕ} {p d N : ℕ}
    (hp : p.Prime) (hpD : p ∈ D) (hd : 1 < d)
    (hpos : 0 < (rootCutCoefficient D d N p).re) : p ^ d ≤ N := by
  by_contra h
  exact (not_lt_of_ge (rootCutCoefficient_prime_nonpos hp hpD hd (by omega))) hpos

/-- Nonnegative real mixtures of varying root degrees retain the outer
prime obstruction. Signed or complex mixtures are not asserted here. -/
theorem nonnegative_root_mixture_outer_prime_nonpos
    {ι : Type*} [Fintype ι] {D : Finset ℕ} {p M : ℕ}
    (d : ι → ℕ) (c : ι → ℝ) (hp : p.Prime) (hpD : p ∈ D)
    (hd : ∀ i, 1 < d i) (hc : ∀ i, 0 ≤ c i) (hMp : M < p) :
    ∑ i, c i * (rootCutCoefficient D (d i) (M ^ d i) p).re ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  exact mul_nonpos_of_nonneg_of_nonpos (hc i)
    (rootCutCoefficient_outer_prime_nonpos hp hpD (hd i) hMp)

end DesertRoot
