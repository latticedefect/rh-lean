import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.NumberField.Basic

open NumberField

theorem absNorm_span_natCast (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  rw [Ideal.absNorm_span_singleton, show (n : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) (n : ℤ) by simp,
    Algebra.norm_algebraMap, RingOfIntegers.rank, Module.finrank_self, pow_one, Int.natAbs_natCast]

theorem eq_span_of_absNorm_eq (I : Ideal (𝓞 ℚ)) (n : ℕ) (h : Ideal.absNorm I = n) :
    I = Ideal.span {(n : 𝓞 ℚ)} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Ideal.absNorm_eq_zero_iff] at h; simp [h]
  · have hle : Ideal.span {(n : 𝓞 ℚ)} ≤ I := by
      rw [Ideal.span_singleton_le_iff_mem, ← h]; exact Ideal.absNorm_mem I
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 hle
    have h1 : Ideal.absNorm J = 1 := by
      have := congrArg Ideal.absNorm hJ
      rw [absNorm_span_natCast, map_mul, h] at this
      have : n * Ideal.absNorm J = n * 1 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hn this
    rw [Ideal.absNorm_eq_one_iff] at h1
    rw [hJ, h1, Ideal.mul_top]

theorem card_absNorm_eq_one (n : ℕ) : Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨_, absNorm_span_natCast n⟩, fun ⟨I, hI⟩ => ?_⟩
  exact Subtype.ext (eq_span_of_absNorm_eq I n hI)

theorem dedekindZeta_rat (s : ℂ) (hs : 1 < s.re) : dedekindZeta ℚ s = riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs, dedekindZeta]
  congr 1
  funext n
  simp [card_absNorm_eq_one]

#print axioms dedekindZeta_rat
