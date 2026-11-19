-- VENDORED from intake/raw/plans_2026-11-17/hecke_reality/HeckeReality.lean@8e09fae48 (whole file, sealed as it is; source sha256 5fa7149f30da43582aa061d7c6c77bf4fa686b695022a09bd132784f6178e890): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
The Hecke value of a zero at the primes 2 and 3: that both are real is the Riemann hypothesis.

For a real `q > 1` and a complex `s` the Hecke value is `q^s + q^(1 − s)`: the eigenvalue at the spectral parameter
`s` of the walk on the `(q + 1)`-regular tree, and the number by which the Hecke step at `q` multiplies the transform
of a window. `RH.WalkAngle.tree_real_iff` says it is real exactly when `Re s = ½` or `sin (Im s · log q) = 0`.
At `q = 2` and `q = 3` together the second case leaves only `Im s = 0`, because `log 2 / log 3` is irrational
(`3^a = 2^b` forces `a = b = 0`), and `ζ` has no zero on the real segment `(0, 1)`
(`RH.Thesis.riemannZeta_ne_zero_of_mem_Ioo`).

* `im_eq_zero_of_sin_log_two_three`: `sin (t log 2) = 0` and `sin (t log 3) = 0` give `t = 0`;
* `re_eq_half_of_real_two_three`: a nontrivial zero whose Hecke values at 2 and at 3 are real has `Re = ½`;
* `riemannHypothesis_of_real_hecke_two_three`: the door onto Mathlib's `RiemannHypothesis`;
* `real_hecke_of_re_eq_half`: on the line the Hecke value at every `q > 1` is real;
* `riemannHypothesis_iff_real_hecke_two_three`: the equivalence.

No bound on the size of the Hecke value is asked. `RH.KerrModeMap.Wire.riemannHypothesis_of_hecke_bound` asks, at one
`ℓ` for each zero, that the value be real and of modulus at most `2√ℓ`; with two primes the band is not needed.
-/
import Mathlib
import Theorems.Thm_RH_WalkAngle_tree_real_iff
import Theorems.Thm_RH_Thesis_riemannZeta_ne_zero_of_mem_Ioo
import Theorems.Thm_RH_Connections_thesisRH_iff_rh

namespace RH.WalkAngle.TwoPrimes

/-- If `sin (t log 2) = 0` and `sin (t log 3) = 0` then `t = 0`, because `3^a = 2^b` in natural numbers forces
`a = b = 0`. On the Kerr / scattering route (the two-prime Hecke door `riemannHypothesis_of_real_hecke_two_three`). It
removes the case `sin (Im ρ · log q) = 0` of `RH.WalkAngle.tree_real_iff` once two primes are used. -/
theorem im_eq_zero_of_sin_log_two_three (t : ℝ) (h2 : Real.sin (t * Real.log 2) = 0)
    (h3 : Real.sin (t * Real.log 3) = 0) : t = 0 := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h2
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h3
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have e : (k : ℝ) * Real.log 3 = (m : ℝ) * Real.log 2 := by
    have h : (k : ℝ) * Real.log 3 * Real.pi = (m : ℝ) * Real.log 2 * Real.pi := by
      calc (k : ℝ) * Real.log 3 * Real.pi = ((k : ℝ) * Real.pi) * Real.log 3 := by ring
        _ = t * Real.log 2 * Real.log 3 := by rw [hk]
        _ = ((m : ℝ) * Real.pi) * Real.log 2 := by rw [hm]; ring
        _ = (m : ℝ) * Real.log 2 * Real.pi := by ring
    exact mul_right_cancel₀ hpi h
  have e' : ((k.natAbs : ℕ) : ℝ) * Real.log 3 = ((m.natAbs : ℕ) : ℝ) * Real.log 2 := by
    have := congrArg abs e
    rw [abs_mul, abs_mul, abs_of_pos hl3, abs_of_pos hl2] at this
    simpa [Nat.cast_natAbs] using this
  have hpow : ((3 : ℝ) ^ k.natAbs) = (2 : ℝ) ^ m.natAbs := by
    apply Real.log_injOn_pos (by simp : (3 : ℝ) ^ k.natAbs ∈ Set.Ioi 0) (by simp : (2 : ℝ) ^ m.natAbs ∈ Set.Ioi 0)
    rw [Real.log_pow, Real.log_pow]; exact e'
  have hnat : (3 : ℕ) ^ k.natAbs = 2 ^ m.natAbs := by exact_mod_cast hpow
  have hc : Nat.Coprime (3 ^ k.natAbs) (2 ^ m.natAbs) := Nat.Coprime.pow _ _ (by norm_num)
  rw [← hnat] at hc
  have h1 : 3 ^ k.natAbs = 1 := (Nat.coprime_self _).mp hc
  have hk0 : k.natAbs = 0 := by
    by_contra ha
    have : 3 ≤ 3 ^ k.natAbs := Nat.le_self_pow ha 3
    omega
  have hkz : k = 0 := Int.natAbs_eq_zero.mp hk0
  rw [hkz] at hk
  have : t * Real.log 2 = 0 := by simpa using hk.symm
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd h hl2.ne'

/-- A nontrivial zero `ρ` of `ζ` whose Hecke values `2^ρ + 2^(1 − ρ)` and `3^ρ + 3^(1 − ρ)` are both real has
`Re ρ = ½`. On the Kerr / scattering route (the two-prime Hecke door `riemannHypothesis_of_real_hecke_two_three`).
Reality at two primes replaces reality together with the band `2√ℓ` at one prime. -/
theorem re_eq_half_of_real_two_three {ρ : ℂ} (hρ : RH.Thesis.IsNontrivialZero ρ)
    (h2 : (((2 : ℝ) : ℂ) ^ ρ + ((2 : ℝ) : ℂ) ^ (1 - ρ)).im = 0)
    (h3 : (((3 : ℝ) : ℂ) ^ ρ + ((3 : ℝ) : ℂ) ^ (1 - ρ)).im = 0) : ρ.re = 1 / 2 := by
  rcases (RH.WalkAngle.tree_real_iff (q := 2) (hq := by norm_num) (s := ρ)).mp h2 with h | h2'
  · exact h
  rcases (RH.WalkAngle.tree_real_iff (q := 3) (hq := by norm_num) (s := ρ)).mp h3 with h | h3'
  · exact h
  exfalso
  have ht : ρ.im = 0 := im_eq_zero_of_sin_log_two_three ρ.im h2' h3'
  obtain ⟨hz, h0, h1⟩ := hρ
  have hre : ρ = ((ρ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [ht]
  rw [hre] at hz
  exact RH.Thesis.riemannZeta_ne_zero_of_mem_Ioo (h0 := h0) (h1 := h1) hz

/-- The two-prime Hecke door: if for every nontrivial zero `ρ` of `ζ` the Hecke values `2^ρ + 2^(1 − ρ)` and
`3^ρ + 3^(1 − ρ)` are real, then Mathlib's `RiemannHypothesis` holds. No bound on the size of the values is asked. On
the Kerr / scattering route: its hypothesis is that route's Hecke condition at each zero. -/
theorem riemannHypothesis_of_real_hecke_two_three
    (h : ∀ ρ : ℂ, RH.Thesis.IsNontrivialZero ρ →
      (((2 : ℝ) : ℂ) ^ ρ + ((2 : ℝ) : ℂ) ^ (1 - ρ)).im = 0 ∧
      (((3 : ℝ) : ℂ) ^ ρ + ((3 : ℝ) : ℂ) ^ (1 - ρ)).im = 0) :
    _root_.RiemannHypothesis := by
  rw [← RH.Connections.thesisRH_iff_rh]
  intro ρ hρ
  exact re_eq_half_of_real_two_three hρ (h ρ hρ).1 (h ρ hρ).2

/-- For real `q > 1` and `Re s = ½` the Hecke value `q^s + q^(1 − s)` is real. On the Kerr / scattering route (the
two-prime Hecke door `riemannHypothesis_of_real_hecke_two_three`). It is the converse half, which makes the door's
hypothesis equivalent to the Riemann hypothesis. -/
theorem real_hecke_of_re_eq_half {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : s.re = 1 / 2) :
    (((q : ℝ) : ℂ) ^ s + ((q : ℝ) : ℂ) ^ (1 - s)).im = 0 :=
  (RH.WalkAngle.tree_real_iff (q := q) (hq := hq) (s := s)).mpr (Or.inl hs)

/-- Mathlib's `RiemannHypothesis` holds exactly when, for every nontrivial zero `ρ` of `ζ`, the Hecke values
`2^ρ + 2^(1 − ρ)` and `3^ρ + 3^(1 − ρ)` are real. On the Kerr / scattering route (the two-prime Hecke door
`riemannHypothesis_of_real_hecke_two_three`). It states the route's Hecke condition at each zero as reality at two
primes. -/
theorem riemannHypothesis_iff_real_hecke_two_three :
    _root_.RiemannHypothesis ↔ ∀ ρ : ℂ, RH.Thesis.IsNontrivialZero ρ →
      (((2 : ℝ) : ℂ) ^ ρ + ((2 : ℝ) : ℂ) ^ (1 - ρ)).im = 0 ∧
      (((3 : ℝ) : ℂ) ^ ρ + ((3 : ℝ) : ℂ) ^ (1 - ρ)).im = 0 := by
  constructor
  · intro h ρ hρ
    have hre : ρ.re = 1 / 2 := (RH.Connections.thesisRH_iff_rh.mpr h) ρ hρ
    exact ⟨real_hecke_of_re_eq_half (by norm_num) hre, real_hecke_of_re_eq_half (by norm_num) hre⟩
  · exact riemannHypothesis_of_real_hecke_two_three

end RH.WalkAngle.TwoPrimes

#print axioms RH.WalkAngle.TwoPrimes.im_eq_zero_of_sin_log_two_three
#print axioms RH.WalkAngle.TwoPrimes.re_eq_half_of_real_two_three
#print axioms RH.WalkAngle.TwoPrimes.riemannHypothesis_of_real_hecke_two_three
#print axioms RH.WalkAngle.TwoPrimes.real_hecke_of_re_eq_half
#print axioms RH.WalkAngle.TwoPrimes.riemannHypothesis_iff_real_hecke_two_three
