import Vendor.Whole.Dec14.AbcRow.AbcWire
import Vendor.FLT.Definitions.Def_FLTPrelim_FreyPackage
import Vendor.FLT.Definitions.Def_WeierstrassCurve_HasseInvariant

/-!
# The Frey curve stitch: abc, Szpiro, and the supersingular locus

The Frey curve of `A + B = C` is `E_{A,B} : y² = x(x − A)(x + B)` (`freyAB`). It joins:

* **abc and Szpiro.** `Δ(E_{A,B}) = 16 (ABC)²` and `c₄(E_{A,B}) = 16 (A² + AB + B²)`, with `A² + AB + B²` between
  `¾ C²` and `C²`. So Szpiro's inequality for Frey curves in the modified form `|c₄|³ ≤ K rad(ABC)^{6+ε}` is OpenAI's
  `Conjecture` (`abc_iff_freySzpiro`), and holds (`freySzpiro`, `freyDiscSzpiro`). The radical stands in for the
  conductor.
* **The FLT tree's Frey curve.** `FreyPackage.freyCurve` is `E_{aᵖ, bᵖ}` after the change of variables
  `x = 4x', y = 8y' + 4x'` (`freyCurve_eq`), so `Δ = (abc)^{2p} / 2⁸` (`freyCurve_Δ`). With abc, Frey packages exist
  only for bounded `p` (`freyPackage_p_bounded`).
* **The supersingular locus.** The FLT tree's `hasseInvariant` of `E_{A,B}` at an odd `q` is the Deuring polynomial
  `4ᵐ Σ C(m,i)² (−A)^{m−i} Bⁱ`, `m = (q − 1)/2` (`hasse_freyAB`); for Legendre's curve it is `(−4)ᵐ Σ C(m,i)² tⁱ`
  (`hasse_legendre`). Mod an odd prime `ℓ`, the Frey curve of an integer triple has Hasse invariant zero exactly when
  `ℓ` divides `deuring ((ℓ − 1)/2) A B` (`freyAB_hasse_eq_zero_iff`).
-/

set_option autoImplicit false

open Polynomial OAI.NumberTheory.ABC

namespace RH.FreyStitch

/-! ## The Frey curve -/

/-- The Frey curve `y² = x(x − A)(x + B)`: `a₂ = B − A`, `a₄ = −AB`. -/
def freyAB {R : Type*} [CommRing R] (A B : R) : WeierstrassCurve R := ⟨0, B - A, 0, -(A * B), 0⟩

/-- `Δ(E_{A,B}) = 16 (AB(A + B))²`. On the Frey stitch: the discriminant side of Szpiro. -/
theorem freyAB_Δ {R : Type*} [CommRing R] (A B : R) : (freyAB A B).Δ = 16 * (A * B * (A + B)) ^ 2 := by
  simp only [freyAB, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

/-- `c₄(E_{A,B}) = 16 (A² + AB + B²)`. On the Frey stitch: the `c₄` side of modified Szpiro. -/
theorem freyAB_c₄ {R : Type*} [CommRing R] (A B : R) : (freyAB A B).c₄ = 16 * (A ^ 2 + A * B + B ^ 2) := by
  simp only [freyAB, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

/-- The FLT tree's Legendre curve `y² = x(x − 1)(x − t)` is the Frey curve `E_{1, −t}`. -/
theorem legendreCurve_eq_freyAB {R : Type*} [CommRing R] (t : R) :
    WeierstrassCurve.legendreCurve t = freyAB 1 (-t) := by
  simp only [WeierstrassCurve.legendreCurve, freyAB]
  congr 1 <;> ring

/-- The change of variables `x = 4x', y = 8y' + 4x'` (`u = 2`, `r = 0`, `s = 1`, `t = 0`). -/
noncomputable def toMinimal : WeierstrassCurve.VariableChange ℚ := ⟨Units.mk0 2 two_ne_zero, 0, 1, 0⟩

/-- **The FLT tree's Frey curve is `E_{aᵖ, bᵖ}`.** `FreyPackage.freyCurve` is the Frey curve of `aᵖ + bᵖ = cᵖ` after
`toMinimal`. On the Frey stitch: the abc Frey curve and the FLT tree's, one curve. -/
theorem freyCurve_eq (P : FreyPackage) :
    P.freyCurve = toMinimal • freyAB ((P.a : ℚ) ^ P.p) ((P.b : ℚ) ^ P.p) := by
  ext <;> simp [FreyPackage.freyCurve, toMinimal, freyAB, WeierstrassCurve.variableChange_a₁,
    WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆] <;> ring

/-- `Δ(freyCurve P) = (abc)^{2p} / 2⁸`. On the Frey stitch: Szpiro's discriminant of the FLT tree's curve. -/
theorem freyCurve_Δ (P : FreyPackage) :
    P.freyCurve.Δ = (((P.a : ℚ) * P.b * P.c) ^ P.p) ^ 2 / 2 ^ 8 := by
  have hc : ((P.a : ℚ) ^ P.p + (P.b : ℚ) ^ P.p) = (P.c : ℚ) ^ P.p := by exact_mod_cast P.hFLT
  rw [freyCurve_eq, WeierstrassCurve.variableChange_Δ, freyAB_Δ, hc]
  simp only [toMinimal, Units.val_inv_eq_inv_val, Units.val_mk0]
  ring

/-- `c₄(freyCurve P) = a^{2p} + aᵖbᵖ + b^{2p}`. -/
theorem freyCurve_c₄ (P : FreyPackage) :
    P.freyCurve.c₄ = ((P.a : ℚ) ^ P.p) ^ 2 + (P.a : ℚ) ^ P.p * (P.b : ℚ) ^ P.p + ((P.b : ℚ) ^ P.p) ^ 2 := by
  rw [freyCurve_eq, WeierstrassCurve.variableChange_c₄, freyAB_c₄]
  simp only [toMinimal, Units.val_inv_eq_inv_val, Units.val_mk0]
  ring

/-! ## Szpiro for Frey curves is abc -/

/-- Szpiro's inequality for Frey curves, modified form, with `rad(ABC)` in place of the conductor: for `ε > 0` there is
`K` with `|c₄(E_{A,B})|³ ≤ K rad(ABC)^{6+ε}` for coprime positive `A + B = C`. -/
def FreySzpiro : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ A B C : ℕ, 0 < A → 0 < B → Nat.Coprime A B → A + B = C →
    |(((freyAB (A : ℚ) (B : ℚ)).c₄ : ℚ) : ℝ)| ^ 3 ≤ K * (radical (A * B * C) : ℝ) ^ (6 + ε)

/-- `c₄(E_{A,B})` as a real number: `16 (A² + AB + B²)`. -/
theorem c₄_real (A B : ℕ) :
    (((freyAB (A : ℚ) (B : ℚ)).c₄ : ℚ) : ℝ) = 16 * ((A : ℝ) ^ 2 + A * B + (B : ℝ) ^ 2) := by
  rw [freyAB_c₄]
  push_cast
  ring

/-- `1728 C⁶ ≤ |c₄(E_{A,B})|³ ≤ 4096 C⁶` for `A, B ≥ 0`, `C = A + B`. -/
theorem c₄_cube_bounds (A B : ℕ) :
    1728 * ((A : ℝ) + B) ^ 6 ≤ |(((freyAB (A : ℚ) (B : ℚ)).c₄ : ℚ) : ℝ)| ^ 3 ∧
    |(((freyAB (A : ℚ) (B : ℚ)).c₄ : ℚ) : ℝ)| ^ 3 ≤ 4096 * ((A : ℝ) + B) ^ 6 := by
  rw [c₄_real]
  have hA : (0 : ℝ) ≤ A := by positivity
  have hB : (0 : ℝ) ≤ B := by positivity
  have hpos : 0 ≤ 16 * ((A : ℝ) ^ 2 + A * B + (B : ℝ) ^ 2) := by positivity
  rw [abs_of_nonneg hpos]
  have hlo : 12 * ((A : ℝ) + B) ^ 2 ≤ 16 * ((A : ℝ) ^ 2 + A * B + (B : ℝ) ^ 2) := by nlinarith [sq_nonneg ((A : ℝ) - B)]
  have hhi : 16 * ((A : ℝ) ^ 2 + A * B + (B : ℝ) ^ 2) ≤ 16 * ((A : ℝ) + B) ^ 2 := by nlinarith
  constructor
  · calc 1728 * ((A : ℝ) + B) ^ 6 = (12 * ((A : ℝ) + B) ^ 2) ^ 3 := by ring
      _ ≤ (16 * ((A : ℝ) ^ 2 + A * B + (B : ℝ) ^ 2)) ^ 3 := by gcongr
  · calc (16 * ((A : ℝ) ^ 2 + A * B + (B : ℝ) ^ 2)) ^ 3 ≤ (16 * ((A : ℝ) + B) ^ 2) ^ 3 := by gcongr
      _ = 4096 * ((A : ℝ) + B) ^ 6 := by ring

/-- `(x ^ (1 + δ)) ^ 6 = x ^ (6 + 6δ)` for `x > 0`. -/
theorem rpow_six {x δ : ℝ} (hx : 0 < x) : (x ^ (1 + δ)) ^ 6 = x ^ (6 + 6 * δ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num
  ring_nf

/-- **abc implies Szpiro for Frey curves.** On the Frey stitch: OpenAI's `Conjecture` at `ε/6`, with
`|c₄|³ ≤ 4096 C⁶`. -/
theorem freySzpiro_of_conjecture (h : OAI.NumberTheory.ABC.Conjecture) : FreySzpiro := by
  intro ε hε
  obtain ⟨K, hK0, hK⟩ := h (ε / 6) (by positivity)
  refine ⟨4096 * K ^ 6, fun A B C hA hB hAB hs => ?_⟩
  have hR : 0 < (radical (A * B * C) : ℝ) := by exact_mod_cast RH.AbcRow.radical_pos _
  have hc := hK A B C hA hB (by omega) hs hAB
  have hC : ((A : ℝ) + B) = C := by exact_mod_cast hs
  have h6 : ((C : ℝ)) ^ 6 ≤ (K * (radical (A * B * C) : ℝ) ^ (1 + ε / 6)) ^ 6 :=
    pow_le_pow_left₀ (by positivity) hc 6
  rw [mul_pow, rpow_six hR, show 6 + 6 * (ε / 6) = 6 + ε by ring] at h6
  have hb := (c₄_cube_bounds A B).2
  rw [hC] at hb
  nlinarith

/-- **Szpiro for Frey curves implies abc.** On the Frey stitch: `FreySzpiro` at `6ε`, with `1728 C⁶ ≤ |c₄|³`. -/
theorem conjecture_of_freySzpiro (h : FreySzpiro) : OAI.NumberTheory.ABC.Conjecture := by
  intro ε hε
  obtain ⟨K, hK⟩ := h (6 * ε) (by positivity)
  have hK1 := hK 1 1 2 one_pos one_pos (Nat.coprime_one_left 1) rfl
  have hR2 : 0 < (radical (1 * 1 * 2) : ℝ) := by exact_mod_cast RH.AbcRow.radical_pos _
  have hlo2 := (c₄_cube_bounds 1 1).1
  have hKpos : 0 < K := by
    have h0 : (0 : ℝ) < 1728 * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) ^ 6 := by positivity
    exact pos_of_mul_pos_left (h0.trans_le (hlo2.trans hK1)) (Real.rpow_pos_of_pos hR2 _).le
  refine ⟨(K / 1728) ^ ((1 : ℝ) / 6), by positivity, fun A B C hA hB hC hs hAB => ?_⟩
  have hR : 0 < (radical (A * B * C) : ℝ) := by exact_mod_cast RH.AbcRow.radical_pos _
  have hb := hK A B C hA hB hAB hs
  have hlo := (c₄_cube_bounds A B).1
  have hCr : ((A : ℝ) + B) = C := by exact_mod_cast hs
  rw [hCr] at hlo
  have hpow : ((K / 1728) ^ ((1 : ℝ) / 6)) ^ 6 = K / 1728 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h6 : (C : ℝ) ^ 6 ≤ ((K / 1728) ^ ((1 : ℝ) / 6) * (radical (A * B * C) : ℝ) ^ (1 + ε)) ^ 6 := by
    rw [mul_pow, hpow, rpow_six hR, div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (6 : ℕ) ≠ 0)).mp h6

/-- **Szpiro for Frey curves is abc.** On the Frey stitch: the two sides of one inequality. -/
theorem abc_iff_freySzpiro : OAI.NumberTheory.ABC.Conjecture ↔ FreySzpiro :=
  ⟨freySzpiro_of_conjecture, conjecture_of_freySzpiro⟩

/-- Szpiro for Frey curves holds: OpenAI's abc. -/
theorem freySzpiro : FreySzpiro := freySzpiro_of_conjecture RH.AbcRow.conjecture

/-- Szpiro's discriminant inequality for Frey curves: for `ε > 0` there is `K` with
`|Δ(E_{A,B})| ≤ K rad(ABC)^{6+ε}`. On the Frey stitch: `|Δ| = 16 (ABC)² ≤ 16 C⁶ ≤ |c₄|³ / 108`. -/
theorem freyDiscSzpiro (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, ∀ A B C : ℕ, 0 < A → 0 < B → Nat.Coprime A B → A + B = C →
    |(((freyAB (A : ℚ) (B : ℚ)).Δ : ℚ) : ℝ)| ≤ K * (radical (A * B * C) : ℝ) ^ (6 + ε) := by
  obtain ⟨K, hK⟩ := freySzpiro ε hε
  refine ⟨K / 108, fun A B C hA hB hAB hs => ?_⟩
  have hb := hK A B C hA hB hAB hs
  have hlo := (c₄_cube_bounds A B).1
  have hCr : ((A : ℝ) + B) = C := by exact_mod_cast hs
  rw [freyAB_Δ]
  push_cast
  rw [abs_of_nonneg (by positivity)]
  have hA : (A : ℝ) ≤ C := by rw [← hCr]; linarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)]
  have hB : (B : ℝ) ≤ C := by rw [← hCr]; linarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
  have hABC : ((A : ℝ) * B * (A + B)) ^ 2 ≤ (C : ℝ) ^ 6 := by
    rw [hCr]
    have : (A : ℝ) * B * C ≤ C * C * C := by gcongr
    calc ((A : ℝ) * B * C) ^ 2 ≤ (C * C * C) ^ 2 := by gcongr
      _ = (C : ℝ) ^ 6 := by ring
  rw [hCr] at hlo
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
  nlinarith

/-! ## Frey packages -/

/-- **With abc, the FLT tree's Frey packages exist only for bounded `p`.** On the Frey stitch: a Frey package is a
solution of `aᵖ + bᵖ = cᵖ` in nonzero integers, and Mathlib's `FermatLastTheoremFor p` holds for every large `p`
(`RH.AbcRow.fermatLastTheoremFor_eventually`). -/
theorem freyPackage_p_bounded : ∃ N : ℕ, ∀ P : FreyPackage, P.p < N := by
  obtain ⟨N, hN⟩ := RH.AbcRow.fermatLastTheoremFor_eventually
  refine ⟨N, fun P => ?_⟩
  by_contra hp
  push Not at hp
  exact fermatLastTheoremFor_iff_int.mp (hN P.p hp) P.a P.b P.c P.ha0 P.hb0 P.hc0 P.hFLT

/-! ## The supersingular locus: Hasse invariant and Deuring's polynomial -/

/-- The two-torsion polynomial of `E_{A,B}` is `4x(x − A)(x + B)`. -/
theorem twoTorsion_freyAB {R : Type*} [CommRing R] (A B : R) :
    (freyAB A B).twoTorsionPolynomial.toPoly = C 4 * X * ((X + C (-A)) * (X + C B)) := by
  simp only [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, freyAB, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, map_pow, C_0]
  ring_nf

/-- Deuring's polynomial in two variables: `Σ_{i ≤ m} C(m,i)² (−A)^{m−i} Bⁱ`. -/
def deuring {R : Type*} [CommRing R] (m : ℕ) (A B : R) : R :=
  ∑ i ∈ Finset.range (m + 1), ((m.choose i ^ 2 : ℕ) : R) * (-A) ^ (m - i) * B ^ i

/-- **The Hasse invariant of the Frey curve is Deuring's polynomial.** For odd `q`, the FLT tree's
`hasseInvariant q (E_{A,B}) = 4ᵐ deuring m A B`, `m = (q − 1)/2`. On the Frey stitch: where a Frey triple meets the
supersingular locus. -/
theorem hasse_freyAB {R : Type*} [CommRing R] (A B : R) {q : ℕ} (hq : Odd q) :
    (freyAB A B).hasseInvariant q = 4 ^ ((q - 1) / 2) * deuring ((q - 1) / 2) A B := by
  obtain ⟨m, rfl⟩ := hq
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  have hq1 : 2 * m + 1 - 1 = m + m := by omega
  rw [WeierstrassCurve.hasseInvariant, twoTorsion_freyAB, hm, hq1, mul_pow, mul_pow, ← C_pow, mul_assoc,
    coeff_C_mul, coeff_X_pow_mul', if_pos le_self_add, Nat.add_sub_cancel, mul_pow, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, deuring]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_X_add_C_pow, coeff_X_add_C_pow, Nat.sub_sub_self hi, Nat.choose_symm hi]
  push_cast
  ring

/-- For Legendre's curve: `hasseInvariant q (y² = x(x − 1)(x − t)) = (−4)ᵐ Σ C(m,i)² tⁱ`, `m = (q − 1)/2`, the
classical Deuring polynomial. -/
theorem hasse_legendre {R : Type*} [CommRing R] (t : R) {q : ℕ} (hq : Odd q) :
    (WeierstrassCurve.legendreCurve t).hasseInvariant q =
      (-4) ^ ((q - 1) / 2) *
        ∑ i ∈ Finset.range ((q - 1) / 2 + 1), (((((q - 1) / 2).choose i) ^ 2 : ℕ) : R) * t ^ i := by
  rw [legendreCurve_eq_freyAB, hasse_freyAB _ _ hq, deuring, neg_pow (4 : R), mul_comm ((-1 : R) ^ _) _,
    mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi : i ≤ (q - 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsplit : ((-1 : R)) ^ ((q - 1) / 2) = (-1) ^ ((q - 1) / 2 - i) * (-1) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  rw [hsplit, neg_pow t i]
  ring

/-- Deuring's polynomial commutes with the reduction `ℤ → ZMod ℓ`. -/
theorem deuring_intCast {ℓ : ℕ} (m : ℕ) (A B : ℤ) :
    deuring m (A : ZMod ℓ) (B : ZMod ℓ) = ((deuring m A B : ℤ) : ZMod ℓ) := by
  simp only [deuring]
  push_cast
  rfl

/-- **A Frey triple on the supersingular locus mod `ℓ`.** For an odd prime `ℓ` and integers `A, B`, the Frey curve
`E_{A,B}` over `ZMod ℓ` has Hasse invariant zero exactly when `ℓ ∣ deuring ((ℓ − 1)/2) A B`. On the Frey stitch: which
primes put a Frey triple in the FLT tree's `ssJSetHasse` sense of supersingular. -/
theorem freyAB_hasse_eq_zero_iff {ℓ : ℕ} [hℓp : Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (A B : ℤ) :
    (freyAB (A : ZMod ℓ) (B : ZMod ℓ)).hasseInvariant ℓ = 0 ↔ (ℓ : ℤ) ∣ deuring ((ℓ - 1) / 2) A B := by
  have hodd : Odd ℓ := hℓp.out.odd_of_ne_two hℓ
  rw [hasse_freyAB _ _ hodd]
  have h4 : (4 : ZMod ℓ) ^ ((ℓ - 1) / 2) ≠ 0 := by
    apply pow_ne_zero
    intro h4
    have h4' : ((4 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h4
    rw [ZMod.natCast_eq_zero_iff] at h4'
    have h2 : ℓ ∣ 2 := hℓp.out.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 2 by simpa using h4')
    exact hℓ ((Nat.prime_dvd_prime_iff_eq hℓp.out Nat.prime_two).mp h2)
  rw [mul_eq_zero, or_iff_right h4, deuring_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]

end RH.FreyStitch
