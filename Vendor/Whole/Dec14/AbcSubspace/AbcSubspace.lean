import Vendor.Whole.Dec13.AlpogeStatements.EffectiveSubspace
import Vendor.Whole.Dec14.AbcRow.AbcHeight
import Vendor.Whole.Dec14.AbcFormalConjectures.AbcFormalConjectures
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-!
# abc from Alpöge's effective subspace theorem, with explicit constants

OpenAI's abc in the tree (`Ports/OpenaiErh/OAI/NumberTheory/ABC`, `RH.AbcRow.conjecture`) is ineffective: its constant
comes from a bound produced by contradiction. Levent Alpöge's statements in the tree include an effective subspace theorem
with explicit constants (`Alpoge.EffectiveSubspace.Statement`, `Vendor/Whole/Dec13/AlpogeStatements/EffectiveSubspace.lean`),
whose proof is absent upstream; it stays a hypothesis here.

From it: for coprime positive `a + b = c`,
`log c ≤ log 2 + B (1 + log rad(abc))`, `B = singleBound 2 3 1 0 = 2 ^ (96 ^ 76 · 2 ^ 14)`
(`abc_effective_of_subspace`), so `c ≤ 2 e^B rad(abc)^B` (`abc_effective_mul`), and the S-unit form with
`Σ_{p ∈ S} log p` in place of `log rad` (`abc_sunit_of_subspace`). The exponent is `B`, not `1 + ε`.

The argument, over `K = ℚ`, `r = 2` variables, `R = 3` forms, `n = 0` (exponent `r + 1/(n+1) = 3`):
* `x = (a, b)`; forms `X`, `Y`, `X + Y` (`forms`); `T` the places at the primes of `S` (`places`).
* At `∞` take `X, Y`; at `p ∈ T` take `X + Y, X` if `p ∣ c`, else `X, Y` (`infChoice`, `finChoice`; `frames`).
* Both norms of `x`: `max(a, b)` at `∞`, `1` at every `p` (coprime). The chosen values multiply to `|abc|_p` at each
  `p ∈ T` (`prod_choice`), so the left-hand side is `(a/m)(b/m)/(abc) = 1/(m² c) ≤ m⁻³`, `m = max(a, b)`
  (`leftHandSide_eq`, product formula `finprod_natCast`).
* `listHeight = 0` (`listHeight_forms`), `log |disc ℚ| = 0`, `Σ_{v ∈ T} log N(v) = Σ_{p ∈ S} log p`
  (`sum_log_absNorm`).
* If `log m > B (1 + Σ log p)`, the hypothesis gives `y ≠ 0`, `y ⊥ x`, `h(y) ≤ 4² · 3² = 144`. But `y` is a multiple of
  `(b, −a)`, so `h(y) = log m` (`affineHeight_of_orth`, Mathlib's `logHeight_smul_eq_logHeight`), and
  `log m ≤ 144 < B` (`lt_singleBound`): a contradiction (`log_max_le_of_subspace`).
-/

set_option autoImplicit false

open NumberField IsDedekindDomain
open Alpoge.EffectiveSubspace.Arithmetic.Roth.Subspace

namespace RH.AbcSubspace

/-! ## The constant -/

/-- `Nat.log 2 2 = 1`. -/
theorem log_two_two : Nat.log 2 ((1 + 1) * (0 + 1)) = 1 :=
  Nat.log_eq_one_iff'.mpr ⟨le_rfl, by norm_num⟩

/-- Alpöge's constant at `r = 2` variables, `R = 3` forms, degree `1`, `n = 0`. -/
theorem singleBound_eq : singleBound 2 3 1 0 = 2 ^ (96 ^ 76 * 2 ^ 14) := by
  have hexp : (16 * (2 + 3 + 1)) ^ (3 * 2 + 70) *
      ((1 + 1) ^ 7 * (0 + 1) ^ 6 * (Nat.log 2 ((1 + 1) * (0 + 1)) + 1) ^ 7) = 96 ^ 76 * 2 ^ 14 := by
    rw [log_two_two]
    norm_num
  exact (singleBound.eq_1 2 3 1 0).trans (congrArg (fun e => 2 ^ e) hexp)

/-- The constant exceeds `144`, the bound on the small vector. -/
theorem lt_singleBound : (144 : ℝ) < singleBound 2 3 1 0 := by
  rw [singleBound_eq]
  have h8 : 8 ≤ 96 ^ 76 * 2 ^ 14 :=
    calc 8 ≤ 2 ^ 14 := by norm_num
      _ ≤ 96 ^ 76 * 2 ^ 14 := Nat.le_mul_of_pos_left _ (by positivity)
  generalize 96 ^ 76 * 2 ^ 14 = E at h8 ⊢
  have h1 : (2 : ℝ) ^ 8 ≤ (2 : ℝ) ^ E := pow_le_pow_right₀ (by norm_num) h8
  push_cast
  norm_num at h1
  linarith

/-! ## Heights -/

/-- Alpöge's `relativeLogHeight` is Mathlib's multiplicative height `Height.mulHeight` on nonzero tuples. -/
theorem relativeLogHeight_eq_mulHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) (hx : x ≠ 0) : relativeLogHeight x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

/-- Over `ℚ`, Alpöge's `affineHeight` is Mathlib's logarithmic height `Height.logHeight` on nonzero tuples. -/
theorem affineHeight_rat {n : ℕ} (x : Fin n → ℚ) (hx : x ≠ 0) :
    affineHeight x = Height.logHeight x := by
  unfold affineHeight
  rw [relativeLogHeight_eq_mulHeight x hx, Module.finrank_self, Nat.cast_one, div_one]
  rfl

/-- A tuple of integers whose common divisors are units has `gcd = 1`. -/
theorem gcd_eq_one {k : ℕ} (z : Fin k → ℤ) (h : ∀ g : ℤ, (∀ i, g ∣ z i) → IsUnit g) :
    Finset.univ.gcd z = 1 := by
  have hu : IsUnit (Finset.univ.gcd z) := h _ fun i => Finset.gcd_dvd (Finset.mem_univ i)
  rw [← Finset.normalize_gcd, normalize_eq_one.mpr hu]

/-- A supremum over `Fin 2` is a max. -/
theorem iSup_fin_two {α : Type} [ConditionallyCompleteLinearOrder α] (f : Fin 2 → α) :
    ⨆ i, f i = max (f 0) (f 1) := by
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (le_ciSup (Finite.bddAbove_range f) 0) (le_ciSup (Finite.bddAbove_range f) 1)

/-- The height of a coprime pair of integers is the log of the larger absolute value. -/
theorem affineHeight_pair {u v : ℤ} (h : IsCoprime u v) :
    affineHeight ![(u : ℚ), (v : ℚ)] = Real.log ((max |u| |v| : ℤ) : ℝ) := by
  have hz : ![(u : ℚ), (v : ℚ)] = ((↑) : ℤ → ℚ) ∘ ![u, v] := by
    ext i; fin_cases i <;> rfl
  have hgcd : Finset.univ.gcd ![u, v] = 1 :=
    gcd_eq_one _ fun g hg => h.isUnit_of_dvd' (by simpa using hg 0) (by simpa using hg 1)
  have hne : ![(u : ℚ), (v : ℚ)] ≠ 0 := by
    intro h0
    have h0' := congrFun h0 0
    have h1' := congrFun h0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, Int.cast_eq_zero] at h0' h1'
    rw [h0', h1'] at h
    exact not_isCoprime_zero_zero h
  rw [affineHeight_rat _ hne, hz, Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd, iSup_fin_two]
  rfl

/-- A tuple of integers with first entry `1` and every entry in `[-1, 1]` has height `0`. -/
theorem affineHeight_unit {k : ℕ} (z : Fin (k + 1) → ℤ) (h0 : z 0 = 1) (h : ∀ i, |z i| ≤ 1) :
    affineHeight (fun i => (z i : ℚ)) = 0 := by
  have hne : (fun i => (z i : ℚ)) ≠ 0 := by
    intro h'
    have := congrFun h' 0
    simp [h0] at this
  have hgcd : Finset.univ.gcd z = 1 :=
    gcd_eq_one _ fun g hg => isUnit_of_dvd_one (h0 ▸ hg 0)
  have hsup : ⨆ i, |z i| = 1 :=
    le_antisymm (ciSup_le h) (le_ciSup_of_le (Finite.bddAbove_range _) 0 (by simp [h0]))
  rw [affineHeight_rat _ hne, show (fun i => (z i : ℚ)) = ((↑) : ℤ → ℚ) ∘ z from rfl,
    Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd, hsup]
  simp

/-! ## The places of `ℚ` -/

/-- The infinite place of `ℚ` is real: multiplicity `1`. -/
theorem mult_rat (w : InfinitePlace ℚ) : w.mult = 1 := by
  rw [Subsingleton.elim w Rat.infinitePlace]
  exact Rat.isReal_infinitePlace.mult_eq_one

/-- The prime of a finite place of `ℚ`. -/
noncomputable def prime (v : FinitePlace ℚ) : ℕ :=
  Rat.HeightOneSpectrum.natGenerator (FinitePlace.maximalIdeal v)

/-- The prime of a finite place is prime. -/
theorem prime_prime (v : FinitePlace ℚ) : (prime v).Prime :=
  Rat.HeightOneSpectrum.prime_natGenerator _

/-- Distinct finite places of `ℚ` have distinct primes. -/
theorem prime_injective : Function.Injective prime :=
  RH.AbcRow.natGenerator_injective.comp FinitePlace.maximalIdeal_injective

/-- Every prime is the prime of a finite place of `ℚ`. -/
theorem mem_range_prime {p : ℕ} (hp : p.Prime) : p ∈ Set.range prime := by
  refine ⟨FinitePlace.mk (Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩), ?_⟩
  simp only [prime, FinitePlace.maximalIdeal_mk]
  exact congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩)

/-- The norm of a finite place of `ℚ` is its prime (via `RH.AbcRow.absNorm_eq_natGenerator`). -/
theorem absNorm_eq_prime (v : FinitePlace ℚ) : Ideal.absNorm v.maximalIdeal.asIdeal = prime v :=
  RH.AbcRow.absNorm_eq_natGenerator _

/-- A finite place sees a natural number its prime does not divide as a unit. -/
theorem natCast_eq_one {v : FinitePlace ℚ} {m : ℕ} (h : ¬ prime v ∣ m) : v (m : ℚ) = 1 := by
  rw [← FinitePlace.norm_embedding_eq v]
  have hm : ((m : 𝓞 ℚ) : ℚ) = (m : ℚ) := by simp
  rw [← hm, show ((m : 𝓞 ℚ) : ℚ) = algebraMap (𝓞 ℚ) ℚ (m : 𝓞 ℚ) from rfl,
    FinitePlace.norm_eq_one_iff_notMem]
  intro hmem
  apply h
  rw [prime, Rat.HeightOneSpectrum.natGenerator_dvd_iff]
  have := Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) hmem
  simpa using this

/-- The product formula at a positive integer: `∏_p |N|_p = 1 / N`. -/
theorem finprod_natCast {N : ℕ} (hN : N ≠ 0) : ∏ᶠ v : FinitePlace ℚ, v (N : ℚ) = (N : ℝ)⁻¹ := by
  have h := prod_abs_eq_one (K := ℚ) (x := (N : ℚ)) (by exact_mod_cast hN)
  rw [Fintype.prod_unique, mult_rat, pow_one, Rat.infinitePlace_apply] at h
  simp only [Rat.cast_natCast, Nat.abs_cast] at h
  exact eq_inv_of_mul_eq_one_right h

/-- The finite places at the primes of `S`. -/
noncomputable def places (S : Finset ℕ) : Finset (FinitePlace ℚ) :=
  S.preimage prime prime_injective.injOn

/-- `v ∈ places S` exactly when the prime of `v` is in `S`. -/
theorem mem_places {S : Finset ℕ} {v : FinitePlace ℚ} : v ∈ places S ↔ prime v ∈ S :=
  Finset.mem_preimage

/-- `Σ_{v ∈ T} log N(v) = Σ_{p ∈ S} log p` for `T = places S`. -/
theorem sum_log_absNorm (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ v ∈ places S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) = ∑ p ∈ S, Real.log p := by
  simp_rw [absNorm_eq_prime]
  exact Finset.sum_preimage prime S _ (fun p => Real.log p)
    fun p hp hpr => absurd (mem_range_prime (hS p hp)) hpr

/-! ## The data: forms `X`, `Y`, `X + Y` and their choice at each place -/

/-- The three forms `X`, `Y`, `X + Y` on `ℚ²`. -/
def forms : Fin 3 → Fin 2 → ℚ := ![![1, 0], ![0, 1], ![1, 1]]

/-- At the infinite place: `X` and `Y`. -/
def infChoice : InfinitePlace ℚ → Fin 2 → Fin 3 := fun _ => ![0, 1]

/-- At a finite place: `X + Y` and `X` if its prime divides `c`, else `X` and `Y`. -/
noncomputable def finChoice (c : ℕ) : FinitePlace ℚ → Fin 2 → Fin 3 := fun v =>
  if prime v ∣ c then ![2, 0] else ![0, 1]

/-- The forms `X`, `Y`, `X + Y` have heights `h(1,1,0) = h(1,0,1) = h(1,1,1) = 0`, so `listHeight = 0`. -/
theorem listHeight_forms : listHeight forms = 0 := by
  have h : ∀ r, formHeight (forms r) = 0 := by
    intro r
    unfold formHeight
    fin_cases r
    · have : (Fin.cons 1 (forms 0) : Fin 3 → ℚ) = fun i => ((![1, 1, 0] : Fin 3 → ℤ) i : ℚ) := by
        ext i; fin_cases i <;> rfl
      rw [show ((⟨0, by norm_num⟩ : Fin 3)) = 0 from rfl, this]
      exact affineHeight_unit _ rfl fun i => by fin_cases i <;> simp
    · have : (Fin.cons 1 (forms 1) : Fin 3 → ℚ) = fun i => ((![1, 0, 1] : Fin 3 → ℤ) i : ℚ) := by
        ext i; fin_cases i <;> rfl
      rw [show ((⟨1, by norm_num⟩ : Fin 3)) = 1 from rfl, this]
      exact affineHeight_unit _ rfl fun i => by fin_cases i <;> simp
    · have : (Fin.cons 1 (forms 2) : Fin 3 → ℚ) = fun i => ((![1, 1, 1] : Fin 3 → ℤ) i : ℚ) := by
        ext i; fin_cases i <;> rfl
      rw [show ((⟨2, by norm_num⟩ : Fin 3)) = 2 from rfl, this]
      exact affineHeight_unit _ rfl fun i => by fin_cases i <;> simp
  unfold listHeight
  simp [h]

/-- Two vectors of `ℚ²` with nonzero determinant are linearly independent. -/
theorem pair_independent {u v : Fin 2 → ℚ} (h : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    LinearIndependent ℚ ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrFun hst 0
  have h1 := congrFun hst 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  constructor
  · by_contra hs
    apply h
    have : u 0 * v 1 - u 1 * v 0 = 0 := by
      have e : s * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * h0 - v 0 * h1
      exact (mul_eq_zero.mp e).resolve_left hs
    exact this
  · by_contra ht
    apply h
    have e : t * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination u 0 * h1 - u 1 * h0
    exact (mul_eq_zero.mp e).resolve_left ht

/-- Alpöge's `Frames`: the two forms chosen at each place are linearly independent. -/
theorem frames (c : ℕ) (T : Finset (FinitePlace ℚ)) : Frames forms T infChoice (finChoice c) := by
  constructor
  · intro w
    have : (fun i => forms (infChoice w i)) = ![forms 0, forms 1] := by
      ext i; fin_cases i <;> rfl
    rw [this]
    exact pair_independent (by simp [forms])
  · intro v _
    by_cases hpc : prime v ∣ c
    · have : (fun i => forms (finChoice c v i)) = ![forms 2, forms 0] := by
        ext i; fin_cases i <;> simp [finChoice, hpc]
      rw [this]
      exact pair_independent (by simp [forms])
    · have : (fun i => forms (finChoice c v i)) = ![forms 0, forms 1] := by
        ext i; fin_cases i <;> simp [finChoice, hpc]
      rw [this]
      exact pair_independent (by simp [forms])

/-! ## The two norms and the left-hand side at `x = (a, b)` -/

/-- Coprime naturals give a tuple of integers with `gcd = 1`. -/
theorem gcd_pair {a b : ℕ} (hab : a.Coprime b) : Finset.univ.gcd ![(a : ℤ), (b : ℤ)] = 1 :=
  gcd_eq_one _ fun g hg => (Nat.isCoprime_iff_coprime.mpr hab).isUnit_of_dvd' (by simpa using hg 0)
    (by simpa using hg 1)

/-- `(a, b)` as the cast of an integer tuple. -/
theorem pair_eq_comp (a b : ℕ) :
    ![(a : ℚ), (b : ℚ)] = ((↑) : ℤ → ℚ) ∘ ![(a : ℤ), (b : ℤ)] := by
  ext i; fin_cases i <;> simp

/-- The norm of `(a, b)` at the infinite place is `max(a, b)`. -/
theorem infiniteNorm_pair (w : InfinitePlace ℚ) (a b : ℕ) :
    infiniteNorm w ![(a : ℚ), (b : ℚ)] = max (a : ℝ) b := by
  unfold infiniteNorm
  rw [iSup_fin_two]
  simp

/-- The norm of a coprime `(a, b)` at every finite place is `1`. -/
theorem finiteNorm_pair (v : FinitePlace ℚ) {a b : ℕ} (hab : a.Coprime b) :
    finiteNorm v ![(a : ℚ), (b : ℚ)] = 1 := by
  unfold finiteNorm
  rw [pair_eq_comp]
  exact Rat.iSup_finitePlace_apply_eq_one_of_gcd_eq_one v (gcd_pair hab)

/-- The height of a coprime `(a, b)` is `log max(a, b)`. -/
theorem affineHeight_nat_pair {a b : ℕ} (hab : a.Coprime b) :
    affineHeight ![(a : ℚ), (b : ℚ)] = Real.log (max (a : ℝ) b) := by
  have h := affineHeight_pair (Nat.isCoprime_iff_coprime.mpr hab)
  simp only [Int.cast_natCast] at h
  rw [h]
  push_cast
  simp

/-- The three forms at `(a, b)`: `a`, `b`, `a + b`. -/
theorem dot_forms (a b : ℕ) :
    forms 0 ⬝ᵥ ![(a : ℚ), (b : ℚ)] = a ∧ forms 1 ⬝ᵥ ![(a : ℚ), (b : ℚ)] = b ∧
      forms 2 ⬝ᵥ ![(a : ℚ), (b : ℚ)] = a + b := by
  simp [forms, dotProduct, Fin.sum_univ_two]

/-- At a place of `T`, the two chosen forms multiply to `|abc|_v`. -/
theorem prod_choice {v : FinitePlace ℚ} {a b c : ℕ} (hab : a.Coprime b) (habc : a + b = c) :
    ∏ i : Fin 2, v (forms (finChoice c v i) ⬝ᵥ ![(a : ℚ), (b : ℚ)]) = v ((a * b * c : ℕ) : ℚ) := by
  obtain ⟨h0, h1, h2⟩ := dot_forms a b
  rw [Fin.prod_univ_two]
  push_cast
  rw [map_mul, map_mul]
  by_cases hpc : prime v ∣ c
  · have hpb : ¬ prime v ∣ b := by
      intro hpb
      have hpa : prime v ∣ a := (Nat.dvd_add_left hpb).mp (habc ▸ hpc)
      have := Nat.dvd_gcd hpa hpb
      rw [hab] at this
      exact (prime_prime v).one_lt.ne' (Nat.dvd_one.mp this)
    have hc : ((a : ℚ) + b) = c := by exact_mod_cast habc
    simp only [finChoice, hpc, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h2, hc,
      natCast_eq_one hpb]
    ring
  · simp only [finChoice, hpc, if_false, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1,
      natCast_eq_one hpc]
    ring

/-- **The left-hand side.** At `x = (a, b)`: `(a/m)(b/m) · 1/(abc)` with `m = max(a, b)`. -/
theorem leftHandSide_eq (S : Finset ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (habc : a + b = c) (hsupp : ∀ p, p.Prime → p ∣ a * b * c → p ∈ S) :
    leftHandSide forms (places S) infChoice (finChoice c) ![(a : ℚ), (b : ℚ)] =
      (a / max (a : ℝ) b) * (b / max (a : ℝ) b) * ((a * b * c : ℕ) : ℝ)⁻¹ := by
  obtain ⟨h0, h1, -⟩ := dot_forms a b
  unfold leftHandSide
  rw [Fintype.prod_unique, mult_rat, Fin.prod_univ_two]
  simp only [pow_one, infiniteNorm_pair, finiteNorm_pair _ hab, div_one, prod_choice hab habc]
  have hN : a * b * c ≠ 0 := by
    have : 0 < c := by omega
    positivity
  rw [← finprod_eq_prod_of_mulSupport_subset _ ?_, finprod_natCast hN]
  · simp [infChoice, h0, h1]
  · intro v hv
    rw [Function.mem_mulSupport] at hv
    rw [Finset.mem_coe, mem_places]
    by_contra hvS
    exact hv (natCast_eq_one fun hd => hvS (hsupp _ (prime_prime v) hd))

/-! ## The small vector -/

/-- A nonzero `y` orthogonal to `(a, b)` is a multiple of `(b, -a)`, so its height is `log max(a, b)`. -/
theorem affineHeight_of_orth {a b : ℕ} (hb : 0 < b) (hab : a.Coprime b) {y : Fin 2 → ℚ} (hy0 : y ≠ 0)
    (hyx : y ⬝ᵥ ![(a : ℚ), (b : ℚ)] = 0) : affineHeight y = Real.log (max (a : ℝ) b) := by
  have hy1 : y 0 * a + y 1 * b = 0 := by simpa [dotProduct, Fin.sum_univ_two] using hyx
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hy00 : y 0 ≠ 0 := by
    intro h0
    apply hy0
    have h1 : y 1 = 0 := by
      rw [h0, zero_mul, zero_add] at hy1
      exact (mul_eq_zero.mp hy1).resolve_right hb0
    ext i; fin_cases i
    · exact h0
    · exact h1
  have hyeq : y = (y 0 / b) • ![((b : ℤ) : ℚ), ((-(a : ℤ) : ℤ) : ℚ)] := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
        Int.cast_natCast]
      field_simp
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul, Int.cast_neg, Int.cast_natCast]
      field_simp
      linarith
  have hcop : IsCoprime (b : ℤ) (-(a : ℤ)) :=
    (Nat.isCoprime_iff_coprime.mpr hab.symm).neg_right
  have hw0 : ![((b : ℤ) : ℚ), ((-(a : ℤ) : ℤ) : ℚ)] ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp only [Matrix.cons_val_zero, Pi.zero_apply, Int.cast_natCast, Nat.cast_eq_zero] at this
    omega
  rw [affineHeight_rat y hy0, hyeq, Height.logHeight_smul_eq_logHeight _ (div_ne_zero hy00 hb0),
    ← affineHeight_rat _ hw0, affineHeight_pair hcop]
  simp only [abs_neg, Nat.abs_cast]
  push_cast
  rw [max_comm]

/-! ## The S-unit form -/

/-- **abc from Alpöge's effective subspace theorem, S-unit form.** For a finite set `S` of primes and coprime
positive `a + b = c` with every prime of `abc` in `S`:
`log max(a, b) ≤ B (1 + Σ_{p ∈ S} log p)`, `B = singleBound 2 3 1 0`. -/
theorem log_max_le_of_subspace (h : Alpoge.EffectiveSubspace.Statement) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (habc : a + b = c) (hsupp : ∀ p, p.Prime → p ∣ a * b * c → p ∈ S) :
    Real.log (max (a : ℝ) b) ≤ (singleBound 2 3 1 0 : ℝ) * (1 + ∑ p ∈ S, Real.log p) := by
  have hB := lt_singleBound
  by_contra hcon'
  have hcon := not_le.mp hcon'
  set m : ℝ := max (a : ℝ) b with hm
  have hm0 : 0 < m := lt_max_of_lt_left (by exact_mod_cast ha)
  have hmc : m ≤ c := by
    have hc : (c : ℝ) = a + b := by exact_mod_cast habc.symm
    rw [hc]
    exact max_le (by linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)])
      (by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)])
  have hx : ![(a : ℚ), (b : ℚ)] ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp only [Matrix.cons_val_zero, Pi.zero_apply, Nat.cast_eq_zero] at this
    omega
  have hxh := affineHeight_nat_pair hab
  have hsum : 0 ≤ ∑ p ∈ S, Real.log p :=
    Finset.sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (hS p hp).one_lt.le)
  have key := h 2 3 0 ℚ forms (places S) infChoice (finChoice c) le_rfl (frames c _)
    ![(a : ℚ), (b : ℚ)] hx
  have hle : leftHandSide forms (places S) infChoice (finChoice c) ![(a : ℚ), (b : ℚ)] ≤
      Real.exp (-((2 : ℕ) + 1 / (((0 : ℕ) : ℝ) + 1)) * (Module.finrank ℚ ℚ : ℝ) *
        affineHeight ![(a : ℚ), (b : ℚ)]) := by
    rw [leftHandSide_eq S ha hb hab habc hsupp, Module.finrank_self, hxh, ← hm]
    have he : -(((2 : ℕ) : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1)) * ((1 : ℕ) : ℝ) * Real.log m =
        -(((3 : ℕ) : ℝ) * Real.log m) := by push_cast; ring
    rw [he, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hm0]
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
    have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
    have hlhs : a / m * (b / m) * ((a * b * c : ℕ) : ℝ)⁻¹ = (m ^ 2 * c)⁻¹ := by
      push_cast
      field_simp
    rw [hlhs]
    apply inv_anti₀ (by positivity)
    calc m ^ 3 = m ^ 2 * m := by ring
      _ ≤ m ^ 2 * c := mul_le_mul_of_nonneg_left hmc (by positivity)
  have hlt : (singleBound 2 3 (Module.finrank ℚ ℚ) 0 : ℝ) * (1 + listHeight forms +
      Real.log |(discr ℚ : ℝ)| + ∑ v ∈ places S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) <
      affineHeight ![(a : ℚ), (b : ℚ)] := by
    rw [Module.finrank_self, listHeight_forms, NumberField.discr_rat, sum_log_absNorm S hS, hxh,
      Int.cast_one, abs_one, Real.log_one, add_zero, add_zero]
    exact hcon
  obtain ⟨y, hy0, hyx, hyh⟩ := key hle hlt
  rw [affineHeight_of_orth hb hab hy0 hyx, listHeight_forms, ← hm] at hyh
  norm_num at hyh
  have : (singleBound 2 3 1 0 : ℝ) ≤ (singleBound 2 3 1 0 : ℝ) * (1 + ∑ p ∈ S, Real.log p) :=
    le_mul_of_one_le_right (by linarith) (by linarith)
  linarith

/-- `c ≤ 2 max(a, b)` turns the bound on `log max(a, b)` into one on `log c`. -/
theorem log_le_two_mul_max {a b c : ℕ} (ha : 0 < a) (habc : a + b = c) :
    Real.log c ≤ Real.log 2 + Real.log (max (a : ℝ) b) := by
  have hm0 : 0 < max (a : ℝ) b := lt_max_of_lt_left (by exact_mod_cast ha)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hc : (c : ℝ) ≤ 2 * max (a : ℝ) b := by
    have : (c : ℝ) = a + b := by exact_mod_cast habc.symm
    rw [this]
    linarith [le_max_left (a : ℝ) b, le_max_right (a : ℝ) b]
  rw [← Real.log_mul two_ne_zero hm0.ne']
  exact Real.log_le_log hc0 hc

/-- **Effective abc for S-units, from Alpöge's effective subspace theorem.** For a finite set `S` of primes and
coprime positive `a + b = c` whose primes all lie in `S`: `log c ≤ log 2 + B (1 + Σ_{p ∈ S} log p)`,
`B = singleBound 2 3 1 0 = 2 ^ (96 ^ 76 · 2 ^ 14)`. Conditional on `Alpoge.EffectiveSubspace.Statement`. -/
theorem abc_sunit_of_subspace (h : Alpoge.EffectiveSubspace.Statement) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (habc : a + b = c) (hsupp : ∀ p, p.Prime → p ∣ a * b * c → p ∈ S) :
    Real.log c ≤ Real.log 2 + (singleBound 2 3 1 0 : ℝ) * (1 + ∑ p ∈ S, Real.log p) := by
  have h1 := log_le_two_mul_max ha habc
  have h2 := log_max_le_of_subspace h S hS ha hb hab habc hsupp
  linarith

/-- `log rad(N) = Σ_{p ∣ N} log p`. -/
theorem log_radical (N : ℕ) :
    Real.log (OAI.NumberTheory.ABC.radical N) = ∑ p ∈ N.primeFactors, Real.log p := by
  rw [OAI.NumberTheory.ABC.radical, Nat.cast_prod,
    Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  rfl

/-- **Effective abc with exponent `B`, from Alpöge's effective subspace theorem.** For coprime positive
`a + b = c`: `log c ≤ log 2 + B (1 + log rad(abc))`, `B = singleBound 2 3 1 0 = 2 ^ (96 ^ 76 · 2 ^ 14)`.
Conditional on `Alpoge.EffectiveSubspace.Statement`, which stays a hypothesis. -/
theorem abc_effective_of_subspace (h : Alpoge.EffectiveSubspace.Statement) :
    ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      Real.log c ≤ Real.log 2 + (singleBound 2 3 1 0 : ℝ) *
        (1 + Real.log (OAI.NumberTheory.ABC.radical (a * b * c))) := by
  intro a b c ha hb hab habc
  have hN : a * b * c ≠ 0 := by
    have : 0 < c := by omega
    positivity
  rw [log_radical]
  exact abc_sunit_of_subspace h _ (fun p hp => Nat.prime_of_mem_primeFactors hp) ha hb hab habc
    fun p hp hd => Nat.mem_primeFactors.mpr ⟨hp, hd, hN⟩

/-- **The multiplicative form.** `c ≤ 2 e^B rad(abc)^B` for coprime positive `a + b = c`, conditional on
`Alpoge.EffectiveSubspace.Statement`. Every constant is explicit. -/
theorem abc_effective_mul (h : Alpoge.EffectiveSubspace.Statement) :
    ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (c : ℝ) ≤ 2 * Real.exp (singleBound 2 3 1 0) *
        (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ singleBound 2 3 1 0 := by
  intro a b c ha hb hab habc
  have hl := abc_effective_of_subspace h a b c ha hb hab habc
  have hR : 0 < (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) := by
    exact_mod_cast RH.AbcRow.radical_pos _
  have hc : 0 < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  generalize singleBound 2 3 1 0 = B at hl ⊢
  generalize (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) = R at hl hR ⊢
  calc (c : ℝ) = Real.exp (Real.log c) := (Real.exp_log hc).symm
    _ ≤ Real.exp (Real.log 2 + B * (1 + Real.log R)) := Real.exp_le_exp.mpr hl
    _ = 2 * Real.exp B * R ^ B := by
      rw [mul_add, mul_one, ← add_assoc, Real.exp_add, Real.exp_add, Real.exp_log two_pos,
        Real.exp_nat_mul, Real.exp_log hR]

/-- The effective weak abc in OpenAI's shape: one explicit `K > 0` and one explicit exponent `κ = B`, against
OpenAI's `1 + ε` with an unnamed `K`. Conditional on `Alpoge.EffectiveSubspace.Statement`. -/
theorem abc_effective_shape (h : Alpoge.EffectiveSubspace.Statement) :
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (2 * Real.exp (singleBound 2 3 1 0)) *
        (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ ((singleBound 2 3 1 0 : ℕ) : ℝ) := by
  intro a b c ha hb _ habc hab
  rw [Real.rpow_natCast]
  exact abc_effective_mul h a b c ha hb hab habc

/-! ## The tie -/

/-- **The three abc statements side by side.**
1. OpenAI's abc (`OAI.NumberTheory.ABC.Conjecture`, exponent `1 + ε`, constant from a contradiction): proved.
2. Alpöge's effective subspace theorem gives `c ≤ 2 e^B rad(abc)^B` with `B = 2 ^ (96 ^ 76 · 2 ^ 14)`: proved from his
   `EffectiveSubspace.Statement`, which stays a hypothesis.
3. Alpöge's explicit abc (`AbcInequalityRationals.Statement`, `tower 3 (12n + 90)`, exponent `1 + 1/(n+1)`) gives the
   three Formal Conjectures abc statements: proved from his statement, which stays a hypothesis. -/
theorem tie :
    OAI.NumberTheory.ABC.Conjecture ∧
    (Alpoge.EffectiveSubspace.Statement → ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (c : ℝ) ≤ 2 * Real.exp (singleBound 2 3 1 0) *
        (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ singleBound 2 3 1 0) ∧
    (Alpoge.AbcInequalityRationals.Statement →
      RH.AbcFormalConjectures.FC.ABC.lt_constant_mul_statement ∧
        RH.AbcFormalConjectures.FC.ABC.abc_statement ∧ RH.AbcFormalConjectures.FC.ABC.quality_statement) :=
  ⟨RH.AbcRow.conjecture, abc_effective_mul, RH.AbcFormalConjectures.fc_all_of_port⟩

end RH.AbcSubspace
