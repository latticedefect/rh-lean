/-
# OrbitCensus — the KH comb as the Eichler–Selberg orbit census

Receipt 206 (sage/_out/206_kh_orbit_census.json): the Kronecker–Hurwitz comb
`2σ₁(n) = Σ_{t²≤4n} H(4n−t²) + λ(n)` (ClassNumberComb, receipt 118/203) reads
as a THREE-WAY orbit census indexed by conic type of the tooth (n, t):

- **ELLIPTIC** teeth (t² < 4n): class-number weighted, H-weighted angle
  θ = arccos(t/(2√n)) distributed semicircle-like (measured L1 deviation
  from (2/π)sin²θ → 0.037 at N = 300, receipt 206 histogram).
- **PARABOLIC** boundary (t² = 4n, eccentricity e = 1 exactly): the paid
  mode — weight H(0) = ζ(−1) at every perfect-square level, total
  cumulative mass −⌊√N⌋/6 (THE MASS LAW, proved below as
  `parabolic_mass_law`).
- **HYPERBOLIC**/scattering side: λ(n) = Σ_{d∣n} min(d, n/d), proved
  √n-thin per level below (`min_divisor_le_sqrt`, `lambda_le`) — the
  divisor-pairing term never contributes more than one √n per divisor.

This module puts the census's own arithmetic (not the class numbers
themselves, ClassNumberComb's job) in the kernel: the paid-mode mass law
(∀-N), the eccentricity dictionary relating the comb's angle coordinate
to the conic type via cos∘arccos, the hyperbolic thinness bound, and a
trichotomy instance at n = 1, 4 regrouping ClassNumberComb's own KH
identities by orbit type. Sommerfeld reading ledgered 2026-07-11.
Background lane: no root-socket claim.
-/
import ClassicalRH.Confluence.ClassNumberComb
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Real.Sqrt
import Mathlib.NumberTheory.Divisors

namespace ClassicalRH.Confluence.OrbitCensus

open ArithmeticFunction ClassicalRH.Confluence.ClassNumberComb

/-! ## 1. The paid-mode mass law -/

/-- The number of perfect squares in `[1, N]`. -/
noncomputable def parabolicCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => IsSquare n)).card

/-- Squares in `[1, N]` are exactly `m²` for `m ∈ [1, ⌊√N⌋]` — the count
is `⌊√N⌋`. -/
theorem parabolicCount_eq_sqrt : ∀ N : ℕ, parabolicCount N = Nat.sqrt N := by
  intro N
  unfold parabolicCount
  have key : (Finset.Icc 1 (Nat.sqrt N)).card
      = ((Finset.Icc 1 N).filter (fun n => IsSquare n)).card := by
    apply Finset.card_bij (fun m _ => m ^ 2)
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ⟨m, sq m ▸ rfl⟩⟩
      · nlinarith [hm.1]
      · calc m ^ 2 ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left hm.2 2
          _ ≤ N := Nat.sqrt_le' N
    · intro m1 hm1 m2 hm2 h
      exact Nat.pow_left_injective (by norm_num) h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_Icc] at hb
      obtain ⟨⟨hb1, hb2⟩, r, hr⟩ := hb
      refine ⟨r, ?_, ?_⟩
      · simp only [Finset.mem_Icc]
        refine ⟨?_, ?_⟩
        · nlinarith [hr, hb1]
        · rw [Nat.le_sqrt']
          nlinarith [hr, hb2]
      · rw [hr]; ring
  rw [← key, Nat.card_Icc]
  omega

/-- **THE PAID-MODE MASS LAW**: every perfect-square level `n ≤ N`
contributes the SAME weight `H(0) = ζ(−1)` (twice, at `t = ±⌊2√n⌋`, in the
comb — but here counted once per level, matching `parabolicCount`'s tally
of levels not teeth); the cumulative mass through level `N` is
`−⌊√N⌋/6`. This is the census's parabolic total, ∀ N. -/
theorem parabolic_mass_law : ∀ N : ℕ,
    2 * (parabolicCount N : ℚ) * ClassicalRH.Confluence.ClassNumberComb.hurwitzH 0
      = -(Nat.sqrt N : ℚ) / 6 := by
  intro N
  rw [parabolicCount_eq_sqrt]
  norm_num [ClassicalRH.Confluence.ClassNumberComb.hurwitzH]
  ring

/-! ## 2. The eccentricity dictionary -/

/-- Eccentricity of the tooth `(n, t)`: `e = |t| / (2√n)`. For `t : ℕ`
the absolute value is definitionally redundant (`|t| = t`, used below via
`abs_of_nonneg`) — kept for the reading against the signed census (t ranges
over `{−⌊2√n⌋, …, ⌊2√n⌋}` in the Sage receipt; here the sign is folded in
by symmetry and `t : ℕ` records `|t|` directly). -/
noncomputable def ecc (n t : ℕ) : ℝ := |(t : ℝ)| / (2 * Real.sqrt n)

private lemma sqrt4n_eq (n : ℕ) : Real.sqrt (4 * (n : ℝ)) = 2 * Real.sqrt n := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

private lemma two_sqrt_pos (n : ℕ) (hn : 0 < n) : 0 < 2 * Real.sqrt n := by
  have : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  linarith

/-- The angle coordinate `θ = arccos(t/(2√n))` recovers the eccentricity
via `cos`: `cos(arccos(t/(2√n))) = ecc n t`. Needs `t² ≤ 4n` (an elliptic
or parabolic tooth) to land `t/(2√n)` in `[−1, 1]`; since `t : ℕ` here the
lower bound `−1 ≤ t/(2√n)` is automatic (`t/(2√n) ≥ 0`). -/
theorem ecc_eq_cos_arccos (n t : ℕ) (hn : 0 < n) (h : t ^ 2 ≤ 4 * n) :
    Real.cos (Real.arccos ((t : ℝ) / (2 * Real.sqrt n))) = ecc n t := by
  have hpos := two_sqrt_pos n hn
  have hx1 : (t : ℝ) / (2 * Real.sqrt n) ≤ 1 := by
    rw [div_le_one hpos, ← sqrt4n_eq n, Real.le_sqrt (Nat.cast_nonneg t) (by positivity)]
    exact_mod_cast h
  have hx0 : (0 : ℝ) ≤ (t : ℝ) / (2 * Real.sqrt n) := by positivity
  rw [Real.cos_arccos (by linarith) hx1, ecc, abs_of_nonneg (Nat.cast_nonneg t)]

/-- The tooth is strictly ELLIPTIC (interior, e < 1) iff `t² < 4n`. -/
theorem ecc_lt_one_iff (n t : ℕ) (hn : 0 < n) : ecc n t < 1 ↔ t ^ 2 < 4 * n := by
  have hpos := two_sqrt_pos n hn
  rw [ecc, abs_of_nonneg (Nat.cast_nonneg t), div_lt_one hpos, ← sqrt4n_eq n,
    Real.lt_sqrt (Nat.cast_nonneg t)]
  constructor
  · intro hh; exact_mod_cast hh
  · intro hh; exact_mod_cast hh

/-- The tooth is exactly PARABOLIC (boundary, e = 1) iff `t² = 4n` — the
paid mode's eccentricity is exactly one. -/
theorem ecc_eq_one_iff (n t : ℕ) (hn : 0 < n) : ecc n t = 1 ↔ t ^ 2 = 4 * n := by
  have hpos := two_sqrt_pos n hn
  rw [ecc, abs_of_nonneg (Nat.cast_nonneg t), div_eq_one_iff_eq (ne_of_gt hpos), ← sqrt4n_eq n]
  have hsq : Real.sqrt (4 * (n : ℝ)) ^ 2 = 4 * (n : ℝ) := Real.sq_sqrt (by positivity)
  rw [← sq_eq_sq₀ (Nat.cast_nonneg t) (Real.sqrt_nonneg _), hsq]
  constructor
  · intro hh; exact_mod_cast hh
  · intro hh; exact_mod_cast hh

/-! ## 3. The hyperbolic bound — scattering is √n-thin -/

/-- Any divisor pairing `(d, n/d)` has its smaller member below `√n` — the
HYPERBOLIC side of the census never contributes more than `√n` per
divisor. -/
theorem min_divisor_le_sqrt (n d : ℕ) (hn : 0 < n) (hd : d ∣ n) :
    min d (n / d) ≤ Nat.sqrt n := by
  apply Nat.le_sqrt.mpr
  calc min d (n / d) * min d (n / d) ≤ d * (n / d) :=
        Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
    _ = n := Nat.mul_div_cancel' hd

/-- `λ(n) = Σ_{d∣n} min(d, n/d)` is bounded by `√n · τ(n)` — the hyperbolic
total at level `n` is thin: at most one `√n` per divisor. -/
theorem lambda_le (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, min d (n / d)) ≤ Nat.sqrt n * n.divisors.card := by
  have h := Finset.sum_le_card_nsmul n.divisors (fun d => min d (n / d)) (Nat.sqrt n)
    (fun d hd => min_divisor_le_sqrt n d hn (Nat.dvd_of_mem_divisors hd))
  simpa [mul_comm] using h

/-! ## 4. The trichotomy instances at n = 1, 4 -/

/-- The Kronecker–Hurwitz identity at `n = 4` (the first perfect-square
level), regrouped into the three orbit classes: ELLIPTIC teeth (`|t| < 4`,
5 of the 9 discriminants — `N = 7, 12, 15, 16, 15, 12, 7`), PARABOLIC
boundary (`t = ±4`, weight `H(0)` twice), HYPERBOLIC total `λ(4)`. Same
identity as `ClassNumberComb.kh_four`, terms re-associated by class. -/
theorem kh_four_trichotomy :
    2 * (ArithmeticFunction.sigma 1 4 : ℚ) =
      ((hurwitzH 7 + hurwitzH 12 + hurwitzH 15 + hurwitzH 16 + hurwitzH 15 + hurwitzH 12
          + hurwitzH 7)
        + (hurwitzH 0 + hurwitzH 0)
        + ((min 1 4 : ℕ) + (min 2 2 : ℕ) + (min 4 1 : ℕ))) := by
  rw [kh_four]; ring

/-- The Kronecker–Hurwitz identity at `n = 1`, regrouped by orbit class:
ELLIPTIC teeth (`|t| < 2`, `N = 3, 4, 3`), PARABOLIC boundary (`t = ±2`,
weight `H(0)` twice), HYPERBOLIC total `λ(1)`. Same identity as
`ClassNumberComb.kh_one`, terms re-associated. -/
theorem kh_one_trichotomy :
    2 * (ArithmeticFunction.sigma 1 1 : ℚ) =
      ((hurwitzH 3 + hurwitzH 4 + hurwitzH 3)
        + (hurwitzH 0 + hurwitzH 0)
        + ((min 1 1 : ℕ))) := by
  rw [kh_one]; ring

end ClassicalRH.Confluence.OrbitCensus
