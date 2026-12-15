import Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka
import OAI.NumberTheory.ABC.Effective.Main
import OAI.NumberTheory.ABC.Effective.OptimalMultiplier

/-!
# Effective abc on the Frey modification: Szpiro in leg form with an explicit constant

OpenAI's effective abc (openai/math @d8a83e95, Theorem A of *Effective abc and exceptional hypersurfaces for higher
sums*, `OAI.NumberTheory.ABC.Effective.*`, ported under `Ports/OpenaiErh`) gives, for every real `δ > 0`,
`c ≤ K_δ rad(abc)^{1+δ}` with the explicit multiplier `K_δ = cutoff δ = 3 ^ 2 ^ (2 ^ (2 ^ ⌈64000/η⌉₊) ^ 50) ^ 3`,
`η = δ / (1 + 2δ)` (`explicit_abc_bound`). It also proves that every triple with `c ≥ K_δ` has ratio
`c / rad^{1+δ}` below that of `(1, 1, 2)` (`strict_cutoff`), that the least multiplier `optimum δ` is attained below
the cutoff (`optimal_multiplier`), and that for `δ = p/q` the maximizing triples and the optimum are primitive
recursive (`primrec_maximizers`, `primrec_optimum`).

On the tree's objects:
* **Szpiro in leg form, explicit.** For the Frey modification `Δℤ ⊆ ℤ` of a coprime `A + B = C`
  (`RH.AbsoluteShtuka.freyMod`, `Δ = 16 (ABC)²`, legs the primes of `ABC`), every abc multiplier `K` gives
  `degChange ≤ (6 + 6δ) Σ_legs log p + log (16 K⁶)` (`frey_legs_of_mem`), by `|Δ| = 16 (ABC)² ≤ 16 C⁶ ≤ 16 K⁶ rad^{6+6δ}`
  as in `RH.FreyStitch.freyDiscSzpiro`. With `K = cutoff δ` this is `frey_szpiro_legs_explicit`; in the `(6 + ε)` form
  of `RH.AbsoluteShtuka.frey_szpiro_legs` the constant is `16 · cutoff(ε/6)⁶` (`frey_szpiro_legs_effective`), no
  longer an existential. With the least multiplier `optimum δ ≤ cutoff δ` it is `frey_szpiro_legs_optimum`.
* **Beyond the cutoff** (`frey_legs_beyond_cutoff`): for `C ≥ cutoff δ` the change of degree is below
  `(6 + 6δ) Σ_legs log p + (4 − 6δ) log 2`, Szpiro with the constant of `(1, 1, 2)`.
* **The logarithmic radical** (`legWeight_gt`, `logarithmicRadical_gt`): above the height threshold the leg weight,
  which is Alpöge's logarithmic radical of `A/C`, exceeds `(1 − η) log C`.
* **Attainment and computation** (`optimum_attained`, `frey_constant_primrec`, `maximizers_primrec`).
* **At `δ = 1`** (`cutoff_one`): `cutoff 1 = 3 ^ 2 ^ 2 ^ (3 · 2 ^ 9600000)`, and Szpiro in leg form reads
  `degChange ≤ 12 Σ_legs log p + log (16 · (3 ^ 2 ^ 2 ^ (3 · 2 ^ 9600000))⁶)` (`frey_szpiro_legs_one`). The number is
  kept symbolic: the kernel does not evaluate `Nat.pow` with an exponent beyond 32 bits, so every step of `cutoff_one`
  is a congruence between syntactically equal terms.

The capstone is `effective_szpiro_on_shtuka`.
-/

set_option autoImplicit false

namespace RH.AbcEffective

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective RH.AbsoluteShtuka

/-! ## 1. OpenAI's effective abc, and its multipliers -/

/-- **Effective abc** (OpenAI's `explicit_abc_bound`): for `δ > 0` and coprime positive `A + B = C`,
`C ≤ cutoff δ · rad(ABC)^{1+δ}`. -/
theorem explicit_abc (δ : ℝ) (hδ : 0 < δ) {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hAB : Nat.Coprime A B)
    (h : A + B = C) : (C : ℝ) ≤ (cutoff δ : ℝ) * (radical (A * B * C) : ℝ) ^ (1 + δ) :=
  explicit_abc_bound δ hδ A B C hA hB h hAB

/-- The explicit cutoff is a valid abc multiplier. -/
theorem cutoff_mem (δ : ℝ) (hδ : 0 < δ) : (cutoff δ : ℝ) ∈ multipliers δ :=
  fun a b c ht => explicit_abc_bound δ hδ a b c ht.1 ht.2.1 ht.2.2.1 ht.2.2.2

/-- The least multiplier is a valid abc multiplier. -/
theorem optimum_mem (δ : ℝ) (hδ : 0 < δ) : optimum δ ∈ multipliers δ :=
  (optimal_multiplier δ hδ).2.2.1.1

/-- **The least multiplier**: `optimum δ` is the least valid abc multiplier (OpenAI's `optimal_multiplier`). -/
theorem optimum_isLeast (δ : ℝ) (hδ : 0 < δ) : IsLeast (multipliers δ) (optimum δ) :=
  (optimal_multiplier δ hδ).2.2.1

/-- `0 < optimum δ ≤ cutoff δ`. -/
theorem optimum_pos_le_cutoff (δ : ℝ) (hδ : 0 < δ) : 0 < optimum δ ∧ optimum δ ≤ (cutoff δ : ℝ) :=
  ⟨(optimal_multiplier δ hδ).2.1, (optimum_isLeast δ hδ).2 (cutoff_mem δ hδ)⟩

/-- `0 < cutoff δ`. -/
theorem cutoff_pos (δ : ℝ) : (0 : ℝ) < cutoff δ := by
  unfold cutoff
  positivity

/-! ## 2. The Frey discriminant -/

/-- `|Δ(E_{A,B})| > 0` for positive `A`, `B`. -/
theorem freyDisc_pos {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    0 < |(((RH.FreyStitch.freyAB (A : ℚ) (B : ℚ)).Δ : ℚ) : ℝ)| := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  rw [RH.FreyStitch.freyAB_Δ]
  push_cast
  have hx : (0 : ℝ) < (A : ℝ) * B * (A + B) := mul_pos (mul_pos hA' hB') (add_pos hA' hB')
  rw [abs_of_pos (mul_pos (by norm_num) (pow_pos hx 2))]
  exact mul_pos (by norm_num) (pow_pos hx 2)

/-- `|Δ(E_{A,B})| = 16 (ABC)² ≤ 16 C⁶` for `A + B = C`. -/
theorem freyDisc_le_sixth {A B C : ℕ} (h : A + B = C) :
    |(((RH.FreyStitch.freyAB (A : ℚ) (B : ℚ)).Δ : ℚ) : ℝ)| ≤ 16 * (C : ℝ) ^ 6 := by
  have hCr : ((A : ℝ) + B) = C := by exact_mod_cast h
  rw [RH.FreyStitch.freyAB_Δ]
  push_cast
  rw [abs_of_nonneg (by positivity)]
  have hA : (A : ℝ) ≤ C := by rw [← hCr]; linarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)]
  have hB : (B : ℝ) ≤ C := by rw [← hCr]; linarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
  rw [hCr]
  have hABC : (A : ℝ) * B * C ≤ C * C * C := by gcongr
  calc 16 * ((A : ℝ) * B * C) ^ 2 ≤ 16 * ((C : ℝ) * C * C) ^ 2 := by gcongr
    _ = 16 * (C : ℝ) ^ 6 := by ring

/-- **Szpiro for the Frey discriminant from any abc multiplier.** If `K` is a valid multiplier for exponent increment
`δ`, then `|Δ(E_{A,B})| ≤ 16 K⁶ rad(ABC)^{6+6δ}` for coprime positive `A + B = C`. On the Frey stitch:
`|Δ| = 16 (ABC)² ≤ 16 C⁶ ≤ 16 K⁶ rad^{6+6δ}`, the route of `RH.FreyStitch.freyDiscSzpiro`. -/
theorem freyDisc_le_of_mem {δ K : ℝ} (hK : K ∈ multipliers δ) {A B C : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hAB : Nat.Coprime A B) (h : A + B = C) :
    |(((RH.FreyStitch.freyAB (A : ℚ) (B : ℚ)).Δ : ℚ) : ℝ)| ≤
      16 * K ^ 6 * (radical (A * B * C) : ℝ) ^ (6 + 6 * δ) := by
  have hc : (C : ℝ) ≤ K * (radical (A * B * C) : ℝ) ^ (1 + δ) := hK A B C ⟨hA, hB, h, hAB⟩
  have hR : 0 < (radical (A * B * C) : ℝ) := by exact_mod_cast RH.AbcRow.radical_pos _
  have h6 : (C : ℝ) ^ 6 ≤ K ^ 6 * (radical (A * B * C) : ℝ) ^ (6 + 6 * δ) := by
    rw [← RH.FreyStitch.rpow_six hR, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hc 6
  calc _ ≤ 16 * (C : ℝ) ^ 6 := freyDisc_le_sixth h
    _ ≤ 16 * (K ^ 6 * (radical (A * B * C) : ℝ) ^ (6 + 6 * δ)) := by gcongr
    _ = _ := by ring

/-- **Effective Szpiro for the Frey discriminant**: `|Δ(E_{A,B})| ≤ 16 · cutoff(δ)⁶ · rad(ABC)^{6+6δ}`. The explicit
form of `RH.FreyStitch.freyDiscSzpiro`. -/
theorem freyDisc_explicit (δ : ℝ) (hδ : 0 < δ) {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hAB : Nat.Coprime A B)
    (h : A + B = C) :
    |(((RH.FreyStitch.freyAB (A : ℚ) (B : ℚ)).Δ : ℚ) : ℝ)| ≤
      16 * (cutoff δ : ℝ) ^ 6 * (radical (A * B * C) : ℝ) ^ (6 + 6 * δ) :=
  freyDisc_le_of_mem (cutoff_mem δ hδ) hA hB hAB h

/-- **Effective modified Szpiro for Frey curves**: `|c₄(E_{A,B})|³ ≤ 4096 · cutoff(ε/6)⁶ · rad(ABC)^{6+ε}`. The
explicit `K` of `RH.FreyStitch.FreySzpiro` (`freySzpiro_explicit`). -/
theorem freySzpiro_explicit (ε : ℝ) (hε : 0 < ε) {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hAB : Nat.Coprime A B)
    (h : A + B = C) :
    |(((RH.FreyStitch.freyAB (A : ℚ) (B : ℚ)).c₄ : ℚ) : ℝ)| ^ 3 ≤
      4096 * (cutoff (ε / 6) : ℝ) ^ 6 * (radical (A * B * C) : ℝ) ^ (6 + ε) := by
  have hc := explicit_abc (ε / 6) (by positivity) hA hB hAB h
  have hR : 0 < (radical (A * B * C) : ℝ) := by exact_mod_cast RH.AbcRow.radical_pos _
  have hC : ((A : ℝ) + B) = C := by exact_mod_cast h
  have h6 : (C : ℝ) ^ 6 ≤ ((cutoff (ε / 6) : ℝ) * (radical (A * B * C) : ℝ) ^ (1 + ε / 6)) ^ 6 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hc 6
  rw [mul_pow, RH.FreyStitch.rpow_six hR, show 6 + 6 * (ε / 6) = 6 + ε by ring] at h6
  have hb := (RH.FreyStitch.c₄_cube_bounds A B).2
  rw [hC] at hb
  nlinarith

/-- The explicit `FreySzpiro`: the existential of `RH.FreyStitch.freySzpiro` with the witness
`K = 4096 · cutoff(ε/6)⁶`. -/
theorem freySzpiro_effective : RH.FreyStitch.FreySzpiro :=
  fun ε hε => ⟨4096 * (cutoff (ε / 6) : ℝ) ^ 6, fun _ _ _ hA hB hAB h => freySzpiro_explicit ε hε hA hB hAB h⟩

/-! ## 3. Szpiro in leg form on the absolute shtuka, explicit -/

/-- **Szpiro in leg form from any abc multiplier.** If `K > 0` is a valid multiplier for `δ`, the change of degree of
the Frey modification of a coprime positive `A + B = C` is at most `(6 + 6δ) Σ_{p ∈ legs} log p + log (16 K⁶)`. -/
theorem frey_legs_of_mem {δ K : ℝ} (hK0 : 0 < K) (hK : K ∈ multipliers δ) {A B C : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hAB : Nat.Coprime A B) (h : A + B = C) :
    (freyMod A B C hA hB h).degChange ≤
      (6 + 6 * δ) * ∑ p ∈ (freyMod A B C hA hB h).legs, Real.log p + Real.log (16 * K ^ 6) := by
  have hR : 0 < (radical (A * B * C) : ℝ) := by exact_mod_cast RH.AbcRow.radical_pos _
  have hRp : 0 < (radical (A * B * C) : ℝ) ^ (6 + 6 * δ) := Real.rpow_pos_of_pos hR _
  have hlog := Real.log_le_log (freyDisc_pos hA hB) (freyDisc_le_of_mem hK hA hB hAB h)
  rw [Real.log_mul (by positivity) hRp.ne', Real.log_rpow hR, log_radical] at hlog
  rw [freyMod_degChange hA hB h]
  show _ ≤ (6 + 6 * δ) * ∑ p ∈ (A * B * C).primeFactors, Real.log p + Real.log (16 * K ^ 6)
  linarith

/-- **Instance D, effective: Szpiro in leg form with OpenAI's explicit constant.** For `δ > 0` and coprime positive
`A + B = C`, the Frey modification has
`degChange ≤ (6 + 6δ) Σ_{p ∈ legs} log p + log (16 · cutoff(δ)⁶)`. -/
theorem frey_szpiro_legs_explicit (δ : ℝ) (hδ : 0 < δ) {A B C : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hAB : Nat.Coprime A B) (h : A + B = C) :
    (freyMod A B C hA hB h).degChange ≤
      (6 + 6 * δ) * ∑ p ∈ (freyMod A B C hA hB h).legs, Real.log p + Real.log (16 * (cutoff δ : ℝ) ^ 6) :=
  frey_legs_of_mem (cutoff_pos δ) (cutoff_mem δ hδ) hA hB hAB h

/-- Szpiro in leg form in the `(6 + ε)` shape of `RH.AbsoluteShtuka.frey_szpiro_legs`, with the constant
`16 · cutoff(ε/6)⁶`. -/
theorem frey_szpiro_legs_explicit' (ε : ℝ) (hε : 0 < ε) {A B C : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hAB : Nat.Coprime A B) (h : A + B = C) :
    (freyMod A B C hA hB h).degChange ≤
      (6 + ε) * ∑ p ∈ (freyMod A B C hA hB h).legs, Real.log p + Real.log (16 * (cutoff (ε / 6) : ℝ) ^ 6) := by
  have := frey_szpiro_legs_explicit (ε / 6) (by positivity) hA hB hAB h
  rwa [show 6 + 6 * (ε / 6) = 6 + ε by ring] at this

/-- **`frey_szpiro_legs` made effective.** The constant of `RH.AbsoluteShtuka.frey_szpiro_legs` can be taken to be
`K = 16 · cutoff(ε/6)⁶`, OpenAI's explicit `K_{ε/6}`. -/
theorem frey_szpiro_legs_effective (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ K = 16 * (cutoff (ε / 6) : ℝ) ^ 6 ∧
    ∀ (A B C : ℕ) (hA : 0 < A) (hB : 0 < B), Nat.Coprime A B → ∀ (h : A + B = C),
      (freyMod A B C hA hB h).degChange ≤
        (6 + ε) * ∑ p ∈ (freyMod A B C hA hB h).legs, Real.log p + Real.log K :=
  ⟨16 * (cutoff (ε / 6) : ℝ) ^ 6, by have := cutoff_pos (ε / 6); positivity, rfl,
    fun _ _ _ hA hB hAB h => frey_szpiro_legs_explicit' ε hε hA hB hAB h⟩

/-- Szpiro in leg form with the least abc multiplier: `degChange ≤ (6 + 6δ) Σ_legs log p + log (16 · optimum(δ)⁶)`,
`optimum δ ≤ cutoff δ`. -/
theorem frey_szpiro_legs_optimum (δ : ℝ) (hδ : 0 < δ) {A B C : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hAB : Nat.Coprime A B) (h : A + B = C) :
    (freyMod A B C hA hB h).degChange ≤
      (6 + 6 * δ) * ∑ p ∈ (freyMod A B C hA hB h).legs, Real.log p + Real.log (16 * optimum δ ^ 6) :=
  frey_legs_of_mem (optimum_pos_le_cutoff δ hδ).1 (optimum_mem δ hδ) hA hB hAB h

/-! ## 4. Beyond the cutoff, and the logarithmic radical -/

/-- **The strict cutoff in leg form** (OpenAI's `strict_cutoff`): for `C ≥ cutoff δ`,
`log C < (1 + δ) Σ_{p ∈ legs} log p − δ log 2`, i.e. `C / rad(ABC)^{1+δ} < 2^{−δ}`, the ratio of `(1, 1, 2)`. -/
theorem log_lt_legs_of_cutoff_le (δ : ℝ) (hδ : 0 < δ) {A B C : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hAB : Nat.Coprime A B) (h : A + B = C) (hC : cutoff δ ≤ C) :
    Real.log C < (1 + δ) * ∑ p ∈ (freyMod A B C hA hB h).legs, Real.log p - δ * Real.log 2 := by
  have hs := strict_cutoff δ hδ (A, B, C) ⟨hA, hB, h, hAB⟩ hC
  rw [ratio_seed] at hs
  have hR : 0 < (radical (A * B * C) : ℝ) := by exact_mod_cast RH.AbcRow.radical_pos _
  have hRp : 0 < (radical (A * B * C) : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos hR _
  have hCpos : (0 : ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have hs' : (C : ℝ) / (radical (A * B * C) : ℝ) ^ (1 + δ) < (2 : ℝ) ^ (-δ) := hs
  rw [div_lt_iff₀ hRp] at hs'
  have hlog := Real.log_lt_log hCpos hs'
  rw [Real.log_mul (by positivity) hRp.ne', Real.log_rpow (by norm_num), Real.log_rpow hR, log_radical] at hlog
  show _ < (1 + δ) * ∑ p ∈ (A * B * C).primeFactors, Real.log p - δ * Real.log 2
  linarith

/-- **Beyond the cutoff, Szpiro holds with the constant of `(1, 1, 2)`.** For `C ≥ cutoff δ` the Frey modification has
`degChange < (6 + 6δ) Σ_{p ∈ legs} log p + (4 − 6δ) log 2`, i.e. `|Δ| < 16 · 2^{−6δ} rad(ABC)^{6+6δ}`. -/
theorem frey_legs_beyond_cutoff (δ : ℝ) (hδ : 0 < δ) {A B C : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hAB : Nat.Coprime A B) (h : A + B = C) (hC : cutoff δ ≤ C) :
    (freyMod A B C hA hB h).degChange <
      (6 + 6 * δ) * ∑ p ∈ (freyMod A B C hA hB h).legs, Real.log p + (4 - 6 * δ) * Real.log 2 := by
  have h1 := log_lt_legs_of_cutoff_le δ hδ hA hB hAB h hC
  have hCpos : (0 : ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have h2 := Real.log_le_log (freyDisc_pos hA hB) (freyDisc_le_sixth h)
  rw [Real.log_mul (by norm_num) (pow_pos hCpos 6).ne', Real.log_pow, show (16 : ℝ) = 2 ^ 4 by norm_num,
    Real.log_pow] at h2
  push_cast at h2
  rw [freyMod_degChange hA hB h]
  linarith

/-- **The explicit threshold for the logarithmic radical, in leg form** (OpenAI's `log_radical_bound`): for
`0 < η < 1/2` and `log C ≥ heightThreshold η`, the leg weight of the Frey modification exceeds `(1 − η) log C`. -/
theorem legWeight_gt (η : ℝ) (hη0 : 0 < η) (hη : η < 1 / 2) {A B C : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hAB : Nat.Coprime A B) (h : A + B = C) (hH : (heightThreshold η : ℝ) ≤ Real.log C) :
    (1 - η) * Real.log C < ∑ p ∈ (freyMod A B C hA hB h).legs, Real.log p := by
  have := log_radical_bound η hη0 hη A B C hA hB h hAB hH
  rw [log_radical] at this
  exact this

/-- The same for Alpöge's logarithmic radical of `A/C` (`RH.AbsoluteShtuka.legWeight_eq_logarithmicRadical`). -/
theorem logarithmicRadical_gt (η : ℝ) (hη0 : 0 < η) (hη : η < 1 / 2) {A B C : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hAB : Nat.Coprime A B) (h : A + B = C) (hH : (heightThreshold η : ℝ) ≤ Real.log C) :
    (1 - η) * Real.log C < Alpoge.AbcInequalityFields.AbcStatement.logarithmicRadical ((A : ℚ) / (C : ℚ)) := by
  rw [← legWeight_eq_logarithmicRadical hA hB hAB h]
  exact legWeight_gt η hη0 hη hA hB hAB h hH

/-! ## 5. Attainment and computation -/

/-- **The least multiplier is attained below the cutoff** (OpenAI's `optimal_multiplier`): some coprime positive
`A + B = C` with `C < cutoff δ` has `C = optimum δ · rad(ABC)^{1+δ}`. -/
theorem optimum_attained (δ : ℝ) (hδ : 0 < δ) : ∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ Nat.Coprime A B ∧ A + B = C ∧
    C < cutoff δ ∧ (C : ℝ) = optimum δ * (radical (A * B * C) : ℝ) ^ (1 + δ) := by
  obtain ⟨t, ⟨⟨hA, hB, h, hAB⟩, hlt⟩, e⟩ := (optimal_multiplier δ hδ).2.2.2.1
  refine ⟨t.1, t.2.1, t.2.2, hA, hB, hAB, h, hlt, ?_⟩
  have hR : 0 < (radical (t.1 * t.2.1 * t.2.2) : ℝ) := by exact_mod_cast RH.AbcRow.radical_pos _
  rw [← e, ratio, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne']

/-- **The cutoff and the maximizing triples are primitive recursive** (OpenAI's `primrec_maximizers`). -/
theorem maximizers_primrec :
    ∃ (limit : ℕ → ℕ → ℕ) (best : ℕ → ℕ → List RawTriple),
      Primrec₂ limit ∧ Primrec₂ best ∧ ∀ p q : ℕ, 0 < p → 0 < q →
        let δ := (p : ℝ) / q
        limit p q = cutoff δ ∧ best p q ≠ [] ∧
        ∀ t, t ∈ best p q ↔ Admissible t ∧ ratio δ t = optimum δ :=
  primrec_maximizers

/-- **The best Frey constant is computable.** For `δ = p/q`, a primitive recursive `power` gives the rational
`(16 · optimum(δ)⁶)^q = 16^q (v₁/v₂)⁶`, `v = power p q`: the constant of `frey_szpiro_legs_optimum` is a computable
`q`-th root of a rational (OpenAI's `primrec_optimum`). -/
theorem frey_constant_primrec : ∃ power : ℕ → ℕ → ℕ × ℕ, Primrec₂ power ∧ ∀ p q : ℕ, 0 < p → 0 < q →
    0 < (power p q).2 ∧
      (16 * optimum ((p : ℝ) / q) ^ 6) ^ q = 16 ^ q * (((power p q).1 : ℝ) / (power p q).2) ^ 6 := by
  obtain ⟨power, _, hp, _, hv⟩ := primrec_optimum
  refine ⟨power, hp, fun p q hp0 hq0 => ?_⟩
  obtain ⟨h0, hq, -, -⟩ := hv p q hp0 hq0
  refine ⟨h0, ?_⟩
  rw [mul_pow, ← pow_mul, mul_comm 6 q, pow_mul, hq]

/-! ## 6. The constant at `δ = 1` -/

/-- `η(1) = 1/3`. -/
theorem eta_one : eta 1 = 1 / 3 := by
  norm_num [eta]

/-- `⌈64000 / (1/3)⌉₊ = 192000`. -/
theorem ceil_third : ⌈(64000 : ℝ) / (1 / 3)⌉₊ = 192000 := by
  rw [show (64000 : ℝ) / (1 / 3) = ((192000 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]

/-- `cutoff 1` in the shape of its definition: `3 ^ 2 ^ (2 ^ (2 ^ 192000) ^ 50) ^ 3`. -/
theorem cutoff_one_shape : cutoff 1 = 3 ^ 2 ^ (2 ^ (2 ^ 192000) ^ 50) ^ 3 := by
  rw [cutoff, eta_one, heightThreshold, digitCount, wittLength, ceil_third]

/-- **The explicit constant at `δ = 1`**: `cutoff 1 = 3 ^ 2 ^ 2 ^ (3 · 2 ^ 9600000)`. Each step is a congruence, so
no numeral is evaluated. -/
theorem cutoff_one : cutoff 1 = 3 ^ 2 ^ 2 ^ (3 * 2 ^ 9600000) := by
  have h50 : (192000 * 50 : ℕ) = 9600000 := by norm_num
  calc cutoff 1 = 3 ^ 2 ^ (2 ^ (2 ^ 192000) ^ 50) ^ 3 := cutoff_one_shape
    _ = 3 ^ 2 ^ (2 ^ 2 ^ (192000 * 50)) ^ 3 :=
      congrArg (fun n : ℕ => 3 ^ 2 ^ (2 ^ n) ^ 3) (pow_mul (2 : ℕ) 192000 50).symm
    _ = 3 ^ 2 ^ (2 ^ 2 ^ 9600000) ^ 3 := congrArg (fun n : ℕ => 3 ^ 2 ^ (2 ^ 2 ^ n) ^ 3) h50
    _ = 3 ^ 2 ^ 2 ^ (2 ^ 9600000 * 3) :=
      congrArg (fun n : ℕ => 3 ^ 2 ^ n) (pow_mul (2 : ℕ) (2 ^ 9600000) 3).symm
    _ = 3 ^ 2 ^ 2 ^ (3 * 2 ^ 9600000) := congrArg (fun n : ℕ => 3 ^ 2 ^ 2 ^ n) (Nat.mul_comm _ 3)

/-- **Szpiro in leg form at `δ = 1`, with the number**: for every coprime positive `A + B = C`,
`degChange ≤ 12 Σ_{p ∈ legs} log p + log (16 · (3 ^ 2 ^ 2 ^ (3 · 2 ^ 9600000))⁶)`. -/
theorem frey_szpiro_legs_one {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hAB : Nat.Coprime A B) (h : A + B = C) :
    (freyMod A B C hA hB h).degChange ≤
      12 * ∑ p ∈ (freyMod A B C hA hB h).legs, Real.log p +
        Real.log (16 * ((3 ^ 2 ^ 2 ^ (3 * 2 ^ 9600000) : ℕ) : ℝ) ^ 6) := by
  have := frey_szpiro_legs_explicit 1 one_pos hA hB hAB h
  rw [cutoff_one, show (6 : ℝ) + 6 * 1 = 12 by norm_num] at this
  exact this

/-! ## 7. Capstone -/

/-- **Effective abc on the absolute shtuka.** For `δ > 0`:
1. Szpiro in leg form holds for every Frey modification with the explicit constant `16 · cutoff(δ)⁶`;
2. beyond the cutoff it holds with the constant of `(1, 1, 2)`, strictly;
3. the least abc multiplier is positive, at most the cutoff, and attained below it;
4. the best Frey constant `16 · optimum(p/q)⁶` has a primitive recursive `q`-th power. -/
theorem effective_szpiro_on_shtuka (δ : ℝ) (hδ : 0 < δ) :
    (∀ (A B C : ℕ) (hA : 0 < A) (hB : 0 < B), Nat.Coprime A B → ∀ (h : A + B = C),
      (freyMod A B C hA hB h).degChange ≤
        (6 + 6 * δ) * ∑ p ∈ (freyMod A B C hA hB h).legs, Real.log p + Real.log (16 * (cutoff δ : ℝ) ^ 6)) ∧
    (∀ (A B C : ℕ) (hA : 0 < A) (hB : 0 < B), Nat.Coprime A B → ∀ (h : A + B = C), cutoff δ ≤ C →
      (freyMod A B C hA hB h).degChange <
        (6 + 6 * δ) * ∑ p ∈ (freyMod A B C hA hB h).legs, Real.log p + (4 - 6 * δ) * Real.log 2) ∧
    (0 < optimum δ ∧ optimum δ ≤ (cutoff δ : ℝ) ∧ ∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ Nat.Coprime A B ∧ A + B = C ∧
      C < cutoff δ ∧ (C : ℝ) = optimum δ * (radical (A * B * C) : ℝ) ^ (1 + δ)) ∧
    (∃ power : ℕ → ℕ → ℕ × ℕ, Primrec₂ power ∧ ∀ p q : ℕ, 0 < p → 0 < q →
      0 < (power p q).2 ∧
        (16 * optimum ((p : ℝ) / q) ^ 6) ^ q = 16 ^ q * (((power p q).1 : ℝ) / (power p q).2) ^ 6) :=
  ⟨fun _ _ _ hA hB hAB h => frey_szpiro_legs_explicit δ hδ hA hB hAB h,
    fun _ _ _ hA hB hAB h hC => frey_legs_beyond_cutoff δ hδ hA hB hAB h hC,
    ⟨(optimum_pos_le_cutoff δ hδ).1, (optimum_pos_le_cutoff δ hδ).2, optimum_attained δ hδ⟩,
    frey_constant_primrec⟩

end RH.AbcEffective
