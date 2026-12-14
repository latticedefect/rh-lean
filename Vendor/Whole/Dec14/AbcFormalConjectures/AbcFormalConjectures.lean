import Mathlib
import OAI.NumberTheory.ABC.Main
import Vendor.Whole.Dec13.AlpogeStatements.AbcInequalityRationals

/-!
# Levent Alpöge's abc bridge to the Formal Conjectures abc statements

Tom: "levetns abc", with the bridge file pasted. The bridge is ported raw below. Every name is under
`RH.AbcFormalConjectures`, the pasted `#print` lines are dropped, and the mis-decoded characters
(`AlpÃ¶ge`, `â„•`, …) are restored.

* `FC.ABC`: the bridge's copies of `ABC.radical`, `ABC.quality` and of the statements of `ABC.abc`,
  `ABC.abc.variants.lt_constant_mul` and `ABC.abc.variants.quality` from Formal Conjectures
  (`FormalConjectures/Wikipedia/ABC.lean`), each turned into a `def … : Prop`.
* `AbcInequalityRationals`: the bridge's copy of Alpöge's `Statement` (`statements_only/AbcInequalityRationals.lean`).
* `ABCBridge`: the bridge's three theorems. Alpöge's `Statement` (explicit constant `tower 3 (12n + 90)`) implies each
  of the three Formal Conjectures statements.

Added on the tree:
* `statement_iff_port`: the bridge's copy of Alpöge's `Statement` is the tree's port
  `Alpoge.AbcInequalityRationals.Statement` (`Vendor.Whole.Dec13.AlpogeStatements`).
* `fc_lt_constant_mul`, `fc_abc`, `fc_quality`: the three Formal Conjectures statements hold. OpenAI's port
  `OAI.NumberTheory.ABC` is the Formal Conjectures file with the proofs filled in, so each one is OpenAI's
  theorem read through the bridge's copy.
* `fc_all_of_port`: the bridge with the tree's Alpöge port as its hypothesis.

Alpöge's explicit constant is not proved anywhere in the tree: the bridge's direction (his statement implies the
Formal Conjectures ones) is the only direction here that uses his statement.
-/

namespace RH.AbcFormalConjectures

namespace FC.ABC

/--
The radical of `n` denoted is the product of the distinct prime factors of `n`.
-/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/--
Quality `q(a, b, c)` of the triple `(a, b, c)` is defined as `q(a,b,c) = log (c) / log (rad(abc))`.
-/
noncomputable def quality (a b c : ℕ) : ℝ := (c : ℝ).log / (radical <| a * b * c : ℝ).log

/--
For every positive real number `ε`, there exist only finitely many triples `(a, b, c)` of coprime positive integers,
with `a + b = c`, such that `c > rad(abc)^(1+ε)`
-/
def abc_statement : Prop := ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite

/--
For every positive real number ε, there exists a constant `K_ε` such that for all triples (a, b, c) of coprime
positive integers, with a + b = c we have `c < K_ε rad(abc)^(1+ε)`.
-/
def lt_constant_mul_statement : Prop := ∀ ε : ℝ, 0 < ε → ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ)^(1 + ε)

/--
For every positive real number ε, there exist only finitely many triples `(a, b, c)` of coprime positive integers
with `a + b = c` such that `q(a, b, c) > 1 + ε`.
-/
def quality_statement : Prop := ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ quality a b c > (1 + ε)}.Finite

end FC.ABC

section AlpogeCopy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace AbcInequalityRationals

section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

end AbcStatement

end

section

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

end

section

namespace AbcStatement

def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

end AbcStatement

end

def Statement : Prop :=
  AbcStatement.AbcInequality

end AbcInequalityRationals

end AlpogeCopy

namespace ABCBridge

open AbcInequalityRationals AbcInequalityRationals.AbcStatement

/-- The two radicals agree. -/
theorem radical_eq (n : ℕ) : FC.ABC.radical n = naturalRadical n := rfl

theorem one_le_radical (n : ℕ) : (1 : ℝ) ≤ (FC.ABC.radical n : ℝ) := by
  have : 0 < FC.ABC.radical n :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast this

/-- Pairwise coprimality of `{a, b, c}` with `a + b = c`, `0 < a` gives `a.Coprime b`
(also when `a = b`, where the set collapses to `{a, 2a}` and coprimality forces `a = 1`). -/
theorem coprime_of_pairwise {a b c : ℕ} (ha : 0 < a)
    (hp : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime) (habc : a + b = c) : a.Coprime b := by
  by_cases hab : a = b
  · subst hab
    have hac : a ≠ c := by omega
    have h1 : a.Coprime c := hp (by simp) (by simp) hac
    have h2 : a = 1 := Nat.Coprime.eq_one_of_dvd h1 ⟨2, by omega⟩
    rw [h2]
    exact Nat.coprime_one_left _
  · exact hp (by simp) (by simp) hab

/-- A. Alpöge's statement implies `ABC.abc.variants.lt_constant_mul`. -/
theorem fc_lt_constant_mul_of_alpoge (h : AbcInequalityRationals.Statement) :
    FC.ABC.lt_constant_mul_statement := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨((tower 3 (12 * n + 90) : ℕ) : ℝ) + 1, ?_⟩
  intro a b c ha hb hc hp habc
  have hcop := coprime_of_pairwise ha hp habc
  have h1 : (c : ℝ) ≤ ((tower 3 (12 * n + 90) : ℕ) : ℝ) *
      (FC.ABC.radical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := h n a b c ha hb hcop habc
  have hr := one_le_radical (a * b * c)
  have hT : (0 : ℝ) ≤ ((tower 3 (12 * n + 90) : ℕ) : ℝ) := Nat.cast_nonneg _
  generalize ((tower 3 (12 * n + 90) : ℕ) : ℝ) = T at *
  generalize (FC.ABC.radical (a * b * c) : ℝ) = r at *
  have hpos : 0 < r ^ (1 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hle : r ^ (1 + 1 / ((n : ℝ) + 1)) ≤ r ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  calc (c : ℝ) ≤ T * r ^ (1 + 1 / ((n : ℝ) + 1)) := h1
    _ ≤ T * r ^ (1 + ε) := mul_le_mul_of_nonneg_left hle hT
    _ < (T + 1) * r ^ (1 + ε) := by linarith

/-- B. Alpöge's statement implies `ABC.abc` (finiteness). -/
theorem fc_abc_of_alpoge (h : AbcInequalityRationals.Statement) : FC.ABC.abc_statement := by
  intro ε hε
  obtain ⟨K, hK⟩ := fc_lt_constant_mul_of_alpoge h (ε / 2) (by positivity)
  refine ((Set.finite_Iio ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊).prod
    ((Set.finite_Iio ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊).prod
      (Set.finite_Iio ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊))).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hp, habc, hlt⟩
  have h2 := hK a b c ha hb hc hp habc
  have hr := one_le_radical (a * b * c)
  generalize (FC.ABC.radical (a * b * c) : ℝ) = r at *
  have hr0 : 0 < r := by linarith
  have hsplit : r ^ (1 + ε) = r ^ (1 + ε / 2) * r ^ (ε / 2) := by
    rw [← Real.rpow_add hr0]; ring_nf
  have hx : 0 < r ^ (1 + ε / 2) := Real.rpow_pos_of_pos hr0 _
  have hy : 0 < r ^ (ε / 2) := Real.rpow_pos_of_pos hr0 _
  have hKy : r ^ (ε / 2) < K := by
    have : r ^ (1 + ε / 2) * r ^ (ε / 2) < r ^ (1 + ε / 2) * K := by
      rw [← hsplit, mul_comm _ K]; linarith
    exact lt_of_mul_lt_mul_left this hx.le
  have hK0 : 0 < K := by linarith
  have hrK : r ≤ K ^ (2 / ε) := by
    have h3 : (r ^ (ε / 2)) ^ (2 / ε) ≤ K ^ (2 / ε) :=
      Real.rpow_le_rpow hy.le hKy.le (by positivity)
    rwa [← Real.rpow_mul hr0.le, show ε / 2 * (2 / ε) = 1 by field_simp, Real.rpow_one] at h3
  have hcB : (c : ℝ) < K * (K ^ (2 / ε)) ^ (1 + ε / 2) := by
    have : r ^ (1 + ε / 2) ≤ (K ^ (2 / ε)) ^ (1 + ε / 2) :=
      Real.rpow_le_rpow hr0.le hrK (by positivity)
    calc (c : ℝ) < K * r ^ (1 + ε / 2) := h2
      _ ≤ K * (K ^ (2 / ε)) ^ (1 + ε / 2) := mul_le_mul_of_nonneg_left this hK0.le
  have hcN : c < ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊ := by
    have : (c : ℝ) < (⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊ : ℝ) :=
      lt_of_lt_of_le hcB (Nat.le_ceil _)
    exact_mod_cast this
  simp only [Set.mem_prod, Set.mem_Iio]
  omega

/-- C. Alpöge's statement implies `ABC.abc.variants.quality`. -/
theorem fc_quality_of_alpoge (h : AbcInequalityRationals.Statement) :
    FC.ABC.quality_statement := by
  intro ε hε
  refine (fc_abc_of_alpoge h ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hp, habc, hq⟩
  refine ⟨ha, hb, hc, hp, habc, ?_⟩
  have hr := one_le_radical (a * b * c)
  unfold FC.ABC.quality at hq
  generalize (FC.ABC.radical (a * b * c) : ℝ) = r at *
  have hr0 : 0 < r := by linarith
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  rcases (Real.log_nonneg hr).eq_or_lt with h0 | h0
  · rw [← h0, div_zero] at hq
    linarith
  · have h1 : (1 + ε) * Real.log r < Real.log c := (lt_div_iff₀ h0).mp hq
    calc r ^ (1 + ε) = Real.exp (Real.log r * (1 + ε)) := Real.rpow_def_of_pos hr0 _
      _ < Real.exp (Real.log c) := Real.exp_lt_exp.mpr (by linarith)
      _ = c := Real.exp_log hc0

end ABCBridge

/-! ## On the tree -/

/-- The bridge's `tower` is the tower of the tree's Alpöge port. -/
theorem tower_eq_port : ∀ h x : ℕ,
    AbcInequalityRationals.AbcStatement.tower h x = Alpoge.AbcInequalityRationals.AbcStatement.tower h x
  | 0, _ => rfl
  | h + 1, x => by
    simp only [AbcInequalityRationals.AbcStatement.tower, Alpoge.AbcInequalityRationals.AbcStatement.tower,
      tower_eq_port h x]

/-- The bridge's copy of Alpöge's `Statement` is the tree's port of it: the copy is faithful. -/
theorem statement_iff_port :
    AbcInequalityRationals.Statement ↔ Alpoge.AbcInequalityRationals.Statement := by
  unfold AbcInequalityRationals.Statement Alpoge.AbcInequalityRationals.Statement
    AbcInequalityRationals.AbcStatement.AbcInequality Alpoge.AbcInequalityRationals.AbcStatement.AbcInequality
    AbcInequalityRationals.AbcStatement.NaturalInequalityAt Alpoge.AbcInequalityRationals.AbcStatement.NaturalInequalityAt
    AbcInequalityRationals.AbcStatement.naturalRadical Alpoge.AbcInequalityRationals.AbcStatement.naturalRadical
  simp only [tower_eq_port]

/-- The bridge's radical is OpenAI's (`OAI.NumberTheory.ABC.radical`, Formal Conjectures' with proofs). -/
theorem radical_eq_oai (n : ℕ) : FC.ABC.radical n = OAI.NumberTheory.ABC.radical n := rfl

/-- The bridge's quality is OpenAI's. -/
theorem quality_eq_oai (a b c : ℕ) : FC.ABC.quality a b c = OAI.NumberTheory.ABC.quality a b c := rfl

/-- Formal Conjectures' `ABC.abc.variants.lt_constant_mul` holds: OpenAI's theorem of that name. -/
theorem fc_lt_constant_mul : FC.ABC.lt_constant_mul_statement :=
  fun ε hε => OAI.NumberTheory.ABC.abc.variants.lt_constant_mul ε hε

/-- Formal Conjectures' `ABC.abc` holds: OpenAI's theorem of that name. -/
theorem fc_abc : FC.ABC.abc_statement :=
  fun ε hε => OAI.NumberTheory.ABC.abc ε hε

/-- Formal Conjectures' `ABC.abc.variants.quality` holds: OpenAI's theorem of that name. -/
theorem fc_quality : FC.ABC.quality_statement :=
  fun ε hε => OAI.NumberTheory.ABC.abc.variants.quality ε hε

/-- The bridge with the tree's Alpöge port as hypothesis: his explicit-constant abc over `ℚ` gives all three
Formal Conjectures statements. -/
theorem fc_all_of_port (h : Alpoge.AbcInequalityRationals.Statement) :
    FC.ABC.lt_constant_mul_statement ∧ FC.ABC.abc_statement ∧ FC.ABC.quality_statement :=
  have h' := statement_iff_port.2 h
  ⟨ABCBridge.fc_lt_constant_mul_of_alpoge h', ABCBridge.fc_abc_of_alpoge h',
    ABCBridge.fc_quality_of_alpoge h'⟩

/-- The three Formal Conjectures abc statements, together. -/
theorem fc_all : FC.ABC.lt_constant_mul_statement ∧ FC.ABC.abc_statement ∧ FC.ABC.quality_statement :=
  ⟨fc_lt_constant_mul, fc_abc, fc_quality⟩

end RH.AbcFormalConjectures
