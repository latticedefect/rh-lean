import RHClose.BrandtHeckeMultiplication
import ClassicalRH.Confluence.ClassNumberComb

/-!
# BrandtEichlerTrace -- the Eichler trace formula as an arithmetic property of the tower

The formula below was proposed for the Brandt module of prime level `p`
and `N` coprime to `p`:

`tr B_p(N) = ∑_{s² ≤ 4N} H_p(4N − s²)`,  `H_p(0) = (p−1)/24`,
`H_p(M) = H(M)·(1 − (−M | p))/2` for `M > 0`.

Correction (2026-09-25): this simplified local factor omits the case in
which `p` divides the quadratic order's conductor. It gives `65/3` for
`p = 5, N = 19`, whereas the rank-one Brandt Ward law forces trace `20`.
The analogous `p = 7, N = 37` values are `121/3` and `38`.
Therefore the unrestricted `EichlerTraceTower` property below cannot be
instantiated on the genuine supersingular carrier. See the exact rational
receipt in `lean_flt_base/receipts/bridge_2026_09_25/` and Hatcher,
*Heights and L-Series*, pp. 538–539, for the conductor-sensitive invariant.

with `H` the Hurwitz class number (verified exactly at `p = 167`,
`sage/276_brandt_traces_class_numbers_167`; nine instances in
`ClassicalRH/Confluence/LevelTraceIdentity167{,Ext}.lean`).  The abstract
`HeckeTower` fields do not force a tower to be a Brandt module. The named
property `EichlerTraceTower` records the displayed simplified formula as
an explicit hypothesis. Its conditional consequences remain valid, while
the property itself is too strong for the actual carrier.

`hurwitzClassNumber` is defined by enumerating reduced positive-definite binary
quadratic forms `(a, b, c)` of discriminant `−N` (`|b| ≤ a ≤ c`, `b ≥ 0` when
`|b| = a` or `a = c`), weighted `1/2` for multiples of `x² + y²` and `1/3` for
multiples of `x² + xy + y²`; it agrees with `ClassNumberComb.hurwitzH` on
`1 ≤ N ≤ 20`.

Under `EichlerTraceTower`, a single Brandt trace splits into the mass term
(`(p−1)/12` exactly when `N` is a square) and the class-number term, and with
`BrandtHeckeMultiplication` every Brandt trace product `tr(T_m T_n)` becomes a
divisor sum of mass and class-number terms.
-/

namespace RHClose.BrandtEichlerTrace

open Matrix
open scoped BigOperators
open RHClose.InvoluteQToP
open RHClose.InvolutedBornWave
open RHClose.CompleteWaveTraceStitch
open RHClose.BrandtHeckeMultiplication

noncomputable section

/-- The weight of a reduced form: `1/2` for multiples of `x² + y²`, `1/3` for
multiples of `x² + xy + y²`, `1` otherwise. -/
def reducedFormWeight (a b c : ℤ) : ℚ :=
  if b = 0 ∧ a = c then 1 / 2 else if b = a ∧ a = c then 1 / 3 else 1

/-- **The Hurwitz class number** `H(N)`, `N > 0`, by reduced forms. -/
def hurwitzClassNumber (N : ℕ) : ℚ :=
  ∑ a ∈ Finset.Icc (1 : ℤ) N, ∑ b ∈ Finset.Icc (-(N : ℤ)) N,
    if (b ^ 2 + (N : ℤ)) % (4 * a) = 0 ∧ |b| ≤ a ∧ a ≤ (b ^ 2 + (N : ℤ)) / (4 * a) ∧
        ((|b| = a ∨ a = (b ^ 2 + (N : ℤ)) / (4 * a)) → 0 ≤ b) then
      reducedFormWeight a b ((b ^ 2 + (N : ℤ)) / (4 * a))
    else 0

set_option maxHeartbeats 4000000 in
/-- Agreement with the tree's class-number table on `1 ≤ N ≤ 20`. -/
theorem hurwitzClassNumber_eq_table :
    ∀ N : ℕ, 1 ≤ N → N ≤ 20 →
      hurwitzClassNumber N = ClassicalRH.Confluence.ClassNumberComb.hurwitzH N := by
  -- reindex both `ℤ`-Icc ranges onto `ℕ`-ranges (`Finset.range`), avoiding the
  -- `LocallyFiniteOrder ℤ` embedding that blocks `decide`'s kernel reduction on `ℚ`.
  have hA : ∀ M : ℕ, Finset.Icc (1 : ℤ) (M : ℤ) = (Finset.range M).image (fun i : ℕ => (i : ℤ) + 1) := by
    intro M; ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(x - 1).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  have hB : ∀ M : ℕ, Finset.Icc (-(M : ℤ)) (M : ℤ) =
      (Finset.range (2 * M + 1)).image (fun i : ℕ => (i : ℤ) - M) := by
    intro M; ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(x + M).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  intro N hN1 hN2
  interval_cases N <;>
    · unfold hurwitzClassNumber
      rw [hA _, Finset.sum_image (fun i _ j _ h => by omega)]
      rw [Finset.sum_congr rfl (fun i _ => by rw [hB _, Finset.sum_image (fun i _ j _ h => by omega)])]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [reducedFormWeight, ClassicalRH.Confluence.ClassNumberComb.hurwitzH]

/-- The level-`p` Hurwitz weight of the Eichler trace formula. -/
def levelHurwitz (p N : ℕ) : ℚ :=
  if N = 0 then ((p : ℚ) - 1) / 24
  else hurwitzClassNumber N * (1 - (jacobiSym (-(N : ℤ)) p : ℚ)) / 2

/-- A simplified trace-formula property of a Hecke tower. It omits the
conductor-divisible local term and is not a valid all-index supplier target
for the genuine supersingular Brandt tower. -/
def EichlerTraceTower {H p : ℕ} (S : InvolutedHeckeTower H p) : Prop :=
  ∀ N : ℕ, 0 < N → Nat.Coprime N p →
    Matrix.trace (realHeckeMatrix S N) =
      ∑ s ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
        if s ^ 2 ≤ 4 * (N : ℤ) then ((levelHurwitz p (4 * N - s.natAbs ^ 2) : ℚ) : ℝ) else 0

/-- The mass term: `(p−1)/12` on squares. -/
def massTerm (p N : ℕ) : ℝ := if IsSquare N then ((p : ℝ) - 1) / 12 else 0

/-- The class-number term. -/
def classTerm (p N : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
    if s ^ 2 < 4 * (N : ℤ) then ((levelHurwitz p (4 * N - s.natAbs ^ 2) : ℚ) : ℝ) else 0

/-- **Mass / class split of a single Brandt trace.** -/
theorem trace_eq_mass_add_class {H p : ℕ} (S : InvolutedHeckeTower H p)
    (hE : EichlerTraceTower S) {N : ℕ} (hN : 0 < N) (hcop : Nat.Coprime N p) :
    Matrix.trace (realHeckeMatrix S N) = massTerm p N + classTerm p N := by
  rw [hE N hN hcop]
  -- split the summand `if s² ≤ 4N` into the `<` piece (→ `classTerm`) and the
  -- `=` piece (→ `massTerm`), pointwise on the summation range.
  have hsplit : ∀ s ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
      (if s ^ 2 ≤ 4 * (N : ℤ) then ((levelHurwitz p (4 * N - s.natAbs ^ 2) : ℚ) : ℝ) else 0) =
      (if s ^ 2 < 4 * (N : ℤ) then ((levelHurwitz p (4 * N - s.natAbs ^ 2) : ℚ) : ℝ) else 0) +
      (if s ^ 2 = 4 * (N : ℤ) then ((levelHurwitz p (4 * N - s.natAbs ^ 2) : ℚ) : ℝ) else 0) := by
    intro s _
    rcases lt_trichotomy (s ^ 2) (4 * (N : ℤ)) with h | h | h
    · rw [if_pos (le_of_lt h), if_pos h, if_neg (ne_of_lt h), add_zero]
    · rw [if_pos (le_of_eq h), if_neg (by omega), if_pos h, zero_add]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  -- the `<` piece is syntactically `classTerm p N`.
  have e1 : (∑ s ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
      if s ^ 2 < 4 * (N : ℤ) then ((levelHurwitz p (4 * N - s.natAbs ^ 2) : ℚ) : ℝ) else 0) =
      classTerm p N := rfl
  -- the `=` piece is `massTerm p N`: two roots `±2k` when `N = k²`, none otherwise.
  have e2 : (∑ s ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
      if s ^ 2 = 4 * (N : ℤ) then ((levelHurwitz p (4 * N - s.natAbs ^ 2) : ℚ) : ℝ) else 0) =
      massTerm p N := by
    by_cases hsq : IsSquare N
    · obtain ⟨k, hk⟩ := hsq
      have hkpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · exfalso; rw [hk0, Nat.mul_zero] at hk; omega
        · exact hk0
      have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
      have hN0 : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N
      have hcond : ∀ s : ℤ, (s ^ 2 = 4 * (N : ℤ)) ↔ (s = 2 * (k : ℤ) ∨ s = -(2 * (k : ℤ))) := by
        intro s
        have h4N : (4 * (N : ℤ)) = (2 * (k : ℤ)) ^ 2 := by rw [hk]; push_cast; ring
        rw [h4N]; exact sq_eq_sq_iff_eq_or_eq_neg
      have hne : (2 * (k : ℤ)) ≠ -(2 * (k : ℤ)) := by
        intro h
        have h1 : (4 : ℤ) * k = 0 := by linarith
        have h2 : (k : ℤ) = 0 := by linarith
        have h3 : k = 0 := by exact_mod_cast h2
        omega
      have hkN : (k : ℤ) ≤ N := by rw [hk]; push_cast; nlinarith
      have hmem1 : (2 * (k : ℤ)) ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N) := by
        rw [Finset.mem_Icc]; constructor <;> nlinarith
      have hmem2 : (-(2 * (k : ℤ))) ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N) := by
        rw [Finset.mem_Icc]; constructor <;> nlinarith
      have hval : ∀ x : ℤ, x.natAbs = 2 * k →
          ((levelHurwitz p (4 * N - x.natAbs ^ 2) : ℚ) : ℝ) = ((p : ℝ) - 1) / 24 := by
        intro x hx
        rw [hx]
        have heq : 4 * N = (2 * k) ^ 2 := by rw [hk]; ring
        rw [heq, Nat.sub_self]
        simp only [levelHurwitz]
        push_cast
        ring
      have hnat1 : (2 * (k : ℤ)).natAbs = 2 * k := by
        rw [show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring]
        exact Int.natAbs_natCast (2 * k)
      have hnat2 : (-(2 * (k : ℤ))).natAbs = 2 * k := by rw [Int.natAbs_neg]; exact hnat1
      have hpt : ∀ s ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
          (if s ^ 2 = 4 * (N : ℤ) then ((levelHurwitz p (4 * N - s.natAbs ^ 2) : ℚ) : ℝ) else 0) =
          (if s = 2 * (k : ℤ) then ((levelHurwitz p (4 * N - s.natAbs ^ 2) : ℚ) : ℝ) else 0) +
          (if s = -(2 * (k : ℤ)) then ((levelHurwitz p (4 * N - s.natAbs ^ 2) : ℚ) : ℝ) else 0) := by
        intro s _
        by_cases h1 : s = 2 * (k : ℤ)
        · have hcond1 : s ^ 2 = 4 * (N : ℤ) := (hcond s).mpr (Or.inl h1)
          have h2 : s ≠ -(2 * (k : ℤ)) := by rw [h1]; exact hne
          rw [if_pos hcond1, if_pos h1, if_neg h2, add_zero]
        · by_cases h2 : s = -(2 * (k : ℤ))
          · have hcond1 : s ^ 2 = 4 * (N : ℤ) := (hcond s).mpr (Or.inr h2)
            rw [if_pos hcond1, if_neg h1, if_pos h2, zero_add]
          · have hcond1 : s ^ 2 ≠ 4 * (N : ℤ) := by
              intro hcontra
              rcases (hcond s).mp hcontra with h | h
              · exact h1 h
              · exact h2 h
            rw [if_neg hcond1, if_neg h1, if_neg h2, add_zero]
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib,
          Finset.sum_ite_eq_of_mem' _ _ _ hmem1, Finset.sum_ite_eq_of_mem' _ _ _ hmem2,
          hval _ hnat1, hval _ hnat2]
      unfold massTerm
      rw [if_pos ⟨k, hk⟩]; ring
    · have hcond2 : ∀ s : ℤ, s ^ 2 ≠ 4 * (N : ℤ) := by
        intro s hs
        apply hsq
        have h2dvd : (2 : ℤ) ∣ s := by
          have hdvd2 : (2 : ℤ) ∣ s ^ 2 := ⟨2 * (N : ℤ), by rw [hs]; ring⟩
          exact Int.prime_two.dvd_of_dvd_pow hdvd2
        obtain ⟨t, ht⟩ := h2dvd
        have h4 : (2 * t) ^ 2 = 4 * (N : ℤ) := by rw [← ht]; exact hs
        have h4' : 4 * t ^ 2 = 4 * (N : ℤ) := by rw [← h4]; ring
        have ht2 : t ^ 2 = (N : ℤ) := by linarith
        have hNeq : (N : ℤ) = ((t.natAbs : ℤ)) ^ 2 := by rw [Int.natAbs_sq]; exact ht2.symm
        have hfin : N = t.natAbs * t.natAbs := by
          have h5 : (N : ℤ) = ((t.natAbs * t.natAbs : ℕ) : ℤ) := by rw [hNeq]; push_cast; ring
          exact_mod_cast h5
        exact ⟨t.natAbs, hfin⟩
      rw [Finset.sum_eq_zero (fun s _ => if_neg (hcond2 s))]
      unfold massTerm
      rw [if_neg hsq]
  rw [e1, e2]; ring

/-- **Brandt trace products as divisor sums of mass and class-number terms.** -/
theorem waveTraceProduct_eq_mass_add_class {H p : ℕ} (S : InvolutedHeckeTower H p)
    (hE : EichlerTraceTower S) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmp : Nat.Coprime m p) (hnp : Nat.Coprime n p) :
    waveTraceProduct S m n =
      ∑ d ∈ (Nat.gcd m n).divisors,
        (d : ℝ) * (massTerm p (m * n / d ^ 2) + classTerm p (m * n / d ^ 2)) := by
  rw [waveTraceProduct_eq_sum_divisors S hm hn hmp hnp]
  apply Finset.sum_congr rfl
  intro d hdmem
  have hd := hdmem
  rw [Nat.mem_divisors] at hd
  obtain ⟨hdvd, hgcdne⟩ := hd
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hdmem
  have hdm : d ∣ m := hdvd.trans (Nat.gcd_dvd_left m n)
  have hdn : d ∣ n := hdvd.trans (Nat.gcd_dvd_right m n)
  have hd2 : d ^ 2 ∣ m * n := by rw [sq]; exact Nat.mul_dvd_mul hdm hdn
  have hmnpos : 0 < m * n := Nat.mul_pos hm hn
  have hpos : 0 < m * n / d ^ 2 := Nat.div_pos (Nat.le_of_dvd hmnpos hd2) (by positivity)
  have hmnp : Nat.Coprime (m * n) p := hmp.mul_left hnp
  have hdvdmn : (m * n / d ^ 2) ∣ (m * n) := Nat.div_dvd_of_dvd hd2
  have hcop2 : Nat.Coprime (m * n / d ^ 2) p := Nat.Coprime.coprime_dvd_left hdvdmn hmnp
  rw [trace_eq_mass_add_class S hE hpos hcop2]

#print axioms hurwitzClassNumber_eq_table
#print axioms trace_eq_mass_add_class
#print axioms waveTraceProduct_eq_mass_add_class

end

end RHClose.BrandtEichlerTrace
