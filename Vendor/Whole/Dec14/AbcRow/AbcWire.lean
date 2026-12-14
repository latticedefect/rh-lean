import Vendor.Whole.Dec14.AbcRow.AbcRow
import Vendor.Whole.Dec13.AlpogeStatements.AbcInequalityRationals
import Mathlib.NumberTheory.FLT.MasonStothers
import Mathlib.NumberTheory.FLT.Polynomial

/-!
# The abc row wired: OpenAI's abc against Alpöge's, Mathlib's FLT and Mason–Stothers

* `conjecture`: OpenAI's own `OAI.NumberTheory.ABC.Conjecture` (`c ≤ K rad(abc)^{1+ε}`, `K > 0`) holds.
* Alpöge's abc over `ℚ` (`Alpoge.AbcInequalityRationals.Statement`) asks `c ≤ tower 3 (12n + 90) · rad(abc)^{1+1/(n+1)}`.
  Its radical is OpenAI's (`naturalRadical_eq_radical`). Its inequality holds at every `ε > 0` with some constant
  (`naturalInequalityAt_exists`), and it implies OpenAI's statement (`abc_of_alpoge`). What it adds is the explicit
  constant.
* `fermatLastTheoremFor_eventually`: Mathlib's `FermatLastTheoremFor n` for every large `n`, from `asymptotic_fermat`.
* `radical_eq_radical`, `abc_ufm`: OpenAI's radical is Mathlib's `UniqueFactorizationMonoid.radical` on `ℕ`, so abc is
  stated with the radical Mathlib's Mason–Stothers (`Polynomial.abc`) uses. `abc_both_sides` and `fermat_both_sides` put
  the number field and the function field on one statement.
-/

set_option autoImplicit false

open OAI.NumberTheory.ABC Alpoge.AbcInequalityRationals.AbcStatement

namespace RH.AbcRow

/-! ## OpenAI's `Conjecture` -/

/-- OpenAI's `OAI.NumberTheory.ABC.Conjecture`: for `ε > 0` there is `K > 0` with `c ≤ K rad(abc)^{1+ε}` for coprime
positive `a + b = c`. On the abc row: their definition of the abc Prop, discharged by their theorem. -/
theorem conjecture : OAI.NumberTheory.ABC.Conjecture := by
  intro ε hε
  obtain ⟨K, hK⟩ := abc.variants.lt_constant_mul ε hε
  refine ⟨|K| + 1, by positivity, fun a b c ha hb hc h hab => ?_⟩
  have hlt := hK a b c ha hb hc (pairwise_coprime_of_add hab h) h
  have hR : 0 ≤ (radical (a * b * c) : ℝ) ^ (1 + ε) := by positivity
  nlinarith [le_abs_self K]

/-! ## Alpöge's abc over `ℚ` -/

/-- Alpöge's `naturalRadical` is OpenAI's `radical`. On the abc row: the two statements speak of one radical. -/
theorem naturalRadical_eq_radical (m : ℕ) : naturalRadical m = radical m := rfl

/-- Alpöge's inequality `NaturalInequalityAt ε K` holds at every `ε > 0` for some `K`. On the abc row: Alpöge's abc
over `ℚ` with its explicit constants replaced by existential ones, proved from OpenAI's. -/
theorem naturalInequalityAt_exists {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, NaturalInequalityAt ε K := by
  obtain ⟨K, -, hK⟩ := conjecture ε hε
  refine ⟨K, fun a b c ha hb hab h => ?_⟩
  rw [naturalRadical_eq_radical]
  exact hK a b c ha hb (by omega) h hab

/-- The radical of a natural number is positive. -/
theorem radical_pos (n : ℕ) : 0 < radical n := by
  unfold radical
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- Alpöge's abc over `ℚ` implies OpenAI's `abc.variants.lt_constant_mul` statement. On the abc row: his statement
refines theirs by the explicit constant `tower 3 (12n + 90)`. -/
theorem abc_of_alpoge (h : Alpoge.AbcInequalityRationals.Statement) (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ,
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * (radical (a * b * c) : ℝ) ^ (1 + ε) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hA := h n
  generalize (tower 3 (12 * n + 90) : ℕ) = T at hA
  refine ⟨(T : ℝ) + 1, fun a b c ha hb hc hp hs => ?_⟩
  have hac : Nat.Coprime a c := hp (by simp) (by simp) (by omega)
  rw [← hs, Nat.coprime_self_add_right] at hac
  have hbound := hA a b c ha hb hac hs
  rw [naturalRadical_eq_radical] at hbound
  have hR1 : (1 : ℝ) ≤ (radical (a * b * c) : ℝ) := by exact_mod_cast radical_pos _
  have hexp : (radical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) ≤
      (radical (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hpos : 0 < (radical (a * b * c) : ℝ) ^ (1 + ε) := by positivity
  calc (c : ℝ) ≤ (T : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := hbound
    _ ≤ (T : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ < ((T : ℝ) + 1) * (radical (a * b * c) : ℝ) ^ (1 + ε) := by linarith

/-! ## Mathlib's Fermat -/

/-- Mathlib's `FermatLastTheoremFor n` holds for every `n` from some `N` on. On the abc row: `asymptotic_fermat` with the
coprime reduction `fermatLastTheoremWith_of_fermatLastTheoremWith_coprime`. -/
theorem fermatLastTheoremFor_eventually : ∃ N : ℕ, ∀ n ≥ N, FermatLastTheoremFor n := by
  obtain ⟨N, hN⟩ := asymptotic_fermat
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  show FermatLastTheoremWith ℕ n
  apply fermatLastTheoremWith_of_fermatLastTheoremWith_coprime
  intro a b c ha hb _ hgcd h
  have hd : Nat.gcd a b ∣ c := by
    have h1 : Nat.gcd a b ^ n ∣ c ^ n := by
      rw [← h]
      exact dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left a b) n)
        (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right a b) n)
    exact (Nat.pow_dvd_pow_iff hn0).mp h1
  have hg : Nat.gcd a b ∣ ({a, b, c} : Finset ℕ).gcd id := by
    apply Finset.dvd_gcd
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.gcd_dvd_right _ _
    · exact hd
  rw [hgcd] at hg
  exact hN n (le_of_max_le_left hn) a b c (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
    (Nat.dvd_one.mp hg) h

/-! ## One radical for both sides -/

/-- OpenAI's radical is Mathlib's `UniqueFactorizationMonoid.radical` on `ℕ`. On the abc row: the radical of Mathlib's
Mason–Stothers. -/
theorem radical_eq_radical (n : ℕ) : radical n = UniqueFactorizationMonoid.radical n := by
  rw [UniqueFactorizationMonoid.radical]
  unfold radical
  congr 1
  ext p
  simp [UniqueFactorizationMonoid.primeFactors, Nat.factors_eq]

/-- abc over `ℕ` with Mathlib's radical: for `ε > 0` there is `K` with `c < K rad(abc)^{1+ε}` for coprime positive
`a + b = c`. On the abc row: OpenAI's theorem in Mathlib's language. -/
theorem abc_ufm (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
    (c : ℝ) < K * ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) := by
  obtain ⟨K, hK⟩ := abc.variants.lt_constant_mul ε hε
  refine ⟨K, fun a b c ha hb hab h => ?_⟩
  rw [← radical_eq_radical]
  exact hK a b c ha hb (by omega) (pairwise_coprime_of_add hab h) h

/-- **abc on both sides.** Over `ℕ`: `abc_ufm`. Over `k[X]` for a field `k`: Mathlib's Mason–Stothers, each of `a, b, c`
of degree below the radical's, or all three derivatives zero. Both with `UniqueFactorizationMonoid.radical`. On the abc
row: the number-field and function-field abc on one statement. -/
theorem abc_both_sides :
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      (c : ℝ) < K * ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)) ∧
    (∀ (k : Type) [Field k] [DecidableEq k] (a b c : Polynomial k), a ≠ 0 → b ≠ 0 → c ≠ 0 → IsCoprime a b →
      a + b + c = 0 →
      (a.natDegree + 1 ≤ (UniqueFactorizationMonoid.radical (a * b * c)).natDegree ∧
        b.natDegree + 1 ≤ (UniqueFactorizationMonoid.radical (a * b * c)).natDegree ∧
        c.natDegree + 1 ≤ (UniqueFactorizationMonoid.radical (a * b * c)).natDegree) ∨
      (Polynomial.derivative a = 0 ∧ Polynomial.derivative b = 0 ∧ Polynomial.derivative c = 0)) :=
  ⟨abc_ufm, fun _ _ _ _ _ _ ha hb hc hab h => Polynomial.abc ha hb hc hab h⟩

/-- **Fermat on both sides.** Over `ℕ`: `FermatLastTheoremFor n` for every large `n`. Over `k[X]` for a field `k`, every
`n ≥ 3` with `n ≠ 0` in `k`: coprime nonzero `aⁿ + bⁿ = cⁿ` only with constants (Mathlib's `Polynomial.flt`). On the abc
row: each from its side's abc. -/
theorem fermat_both_sides :
    (∃ N : ℕ, ∀ n ≥ N, FermatLastTheoremFor n) ∧
    (∀ (k : Type) [Field k] (n : ℕ), 3 ≤ n → (n : k) ≠ 0 → ∀ a b c : Polynomial k, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      IsCoprime a b → a ^ n + b ^ n = c ^ n → a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0) :=
  ⟨fermatLastTheoremFor_eventually, fun _ _ _ hn hk _ _ _ ha hb hc hab h => Polynomial.flt hn hk ha hb hc hab h⟩

end RH.AbcRow
