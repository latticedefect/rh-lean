import Vendor.Whole.Dec14.FreyStitch.FreyStitch
import Vendor.FLT.Definitions.Def_ModularCurve_SupersingularModuli

/-!
# Deuring's side: point counts, the Hasse invariant and rational `p`-torsion

Over a finite field `K` of odd characteristic `p` with `q` elements, every elliptic curve `W` has
`#W(K) ≡ 1 − H_q(W)` in `K` (`natCard_points`), where `H_q` is the FLT tree's `hasseInvariant q`, the coefficient of
`x^{q−1}` in `f(x)^{(q−1)/2}`. The proof:
- complete the square: `y² + a₁xy + a₃y = …` is `(2y + a₁x + a₃)² = f(x)`, with `f` the two-torsion polynomial;
- count square roots by Euler's criterion: `#{z : z² = c} = 1 + c^{(q−1)/2}` in `K`;
- sum powers over `K`: `Σ_x xⁱ = −1` when `0 < i` and `q − 1 ∣ i`, and `0` otherwise.

Consequences:
- `noTorsion_of_hasse_eq_zero`: Hasse invariant zero ⇒ no nonzero `K`-rational point of order `p` (Lagrange);
- `ssJSetHasse_subset_ssJSet`: the FLT tree's `ssJSetHasse q K ⊆ ssJSet p K` over finite `K`;
- `freyAB_trace_dvd_iff`: for the Frey curve over `𝔽_ℓ`, `ℓ ∣ a_ℓ = ℓ + 1 − #E(𝔽_ℓ)` ⇔ `ℓ ∣ deuring`;
- `freyAB_noTorsion_of_dvd_deuring`: then `E(𝔽_ℓ)` has no point of order `ℓ`.
-/

set_option autoImplicit false

open Finset Polynomial

namespace RH.FreyStitch

/-! ## Sums over a finite field -/

/-- `Σ_{x ∈ K} xⁱ = −1` if `0 < i` and `q − 1 ∣ i`, else `0`. -/
theorem sum_pow_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K] (i : ℕ) :
    ∑ x : K, x ^ i = if 0 < i ∧ Fintype.card K - 1 ∣ i then -1 else 0 := by
  by_cases hi : i = 0
  · simp only [hi, pow_zero, sum_const, card_univ, nsmul_eq_mul, mul_one, FiniteField.cast_card_eq_zero,
      lt_irrefl, false_and, if_false]
  · let φ : Kˣ ↪ K := ⟨fun x ↦ x, Units.val_injective⟩
    have hmap : univ.map φ = univ \ {0} := by
      ext x
      simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
        mem_singleton, φ] using! isUnit_iff_ne_zero
    calc
      ∑ x : K, x ^ i = ∑ x ∈ univ \ {(0 : K)}, x ^ i := by
        rw [← sum_sdiff ({0} : Finset K).subset_univ, sum_singleton, zero_pow hi, add_zero]
      _ = ∑ x : Kˣ, (x ^ i : K) := by simp [φ, ← hmap, univ.sum_map φ]
      _ = _ := by rw [FiniteField.sum_pow_units K i]; simp [Nat.pos_of_ne_zero hi]

/-- For `g` of degree `< 2(q − 1)`: `Σ_{x ∈ K} g(x) = −g_{q−1}`. -/
theorem sum_eval_eq_neg_coeff {K : Type*} [Field K] [Fintype K] [DecidableEq K] (g : Polynomial K)
    (hg : g.natDegree < 2 * (Fintype.card K - 1)) :
    ∑ x : K, g.eval x = -g.coeff (Fintype.card K - 1) := by
  have hq : 1 ≤ Fintype.card K - 1 := by
    have := Fintype.one_lt_card (α := K); omega
  set N := 2 * (Fintype.card K - 1) with hN
  have hev : ∀ x : K, g.eval x = ∑ i ∈ range N, g.coeff i * x ^ i := by
    intro x
    rw [Polynomial.eval_eq_sum_range' hg]
  simp_rw [hev]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_pow_eq]
  rw [Finset.sum_eq_single (Fintype.card K - 1)]
  · simp [show 0 < Fintype.card K - 1 by omega]
  · intro i hi hne
    have hi' : i < N := mem_range.mp hi
    split_ifs with h
    · exfalso
      obtain ⟨hpos, k, hk⟩ := h
      rcases k with _ | _ | k
      · omega
      · simp at hk; omega
      · have : (Fintype.card K - 1) * (k + 1 + 1) ≥ (Fintype.card K - 1) * 2 :=
          Nat.mul_le_mul_left _ (by omega)
        omega
    · simp
  · intro h; exact absurd (mem_range.mpr (by omega)) h

/-! ## Counting points -/

/-- The two-torsion polynomial at `x`: `4x³ + b₂x² + 2b₄x + b₆`. -/
theorem twoTorsion_eval {K : Type*} [Field K] (W : WeierstrassCurve K) (x : K) :
    W.twoTorsionPolynomial.toPoly.eval x = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
  simp [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly]

/-- Completing the square, `2 ≠ 0`: `(x, y)` is on `W` iff `(2y + a₁x + a₃)² = f(x)`. -/
theorem equation_iff_sq {K : Type*} [Field K] (W : WeierstrassCurve K) (h2 : (2 : K) ≠ 0) (x y : K) :
    W.toAffine.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 = W.twoTorsionPolynomial.toPoly.eval x := by
  rw [WeierstrassCurve.Affine.equation_iff, twoTorsion_eval]
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  constructor
  · intro h
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    linear_combination 4 * h
  · intro h
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h
    have : 4 * (W.a₁ * x * y + W.a₃ * y + y ^ 2 - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = 0 := by
      linear_combination h
    have := (mul_eq_zero.mp this).resolve_left h4
    linear_combination this

/-- `y ↦ 2y + c`, an equivalence of `K` when `2 ≠ 0`. -/
noncomputable def affineShift {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (c : K) : K ≃ K where
  toFun y := 2 * y + c
  invFun z := (z - c) / 2
  left_inv y := by field_simp; ring
  right_inv z := by field_simp; ring

/-- The points of `W` over `x` are the square roots of `f(x)`. -/
theorem natCard_y {K : Type*} [Field K] (W : WeierstrassCurve K) (h2 : (2 : K) ≠ 0) (x : K) :
    Nat.card {y : K // W.toAffine.Equation x y} =
      Nat.card {z : K // z ^ 2 = W.twoTorsionPolynomial.toPoly.eval x} :=
  Nat.card_congr ((affineShift h2 (W.a₁ * x + W.a₃)).subtypeEquiv fun y => by
    rw [equation_iff_sq W h2]; simp [affineShift, add_assoc])

/-- Euler's criterion as a count: `#{z : z² = c} = 1 + c^{⌊q/2⌋}` in `K`. -/
theorem natCard_sqrts {K : Type*} [Field K] [Fintype K] (h2 : ringChar K ≠ 2) (c : K) :
    ((Nat.card {z : K // z ^ 2 = c} : ℕ) : K) = 1 + c ^ (Fintype.card K / 2) := by
  classical
  have h := quadraticChar_card_sqrts h2 c
  have h' := quadraticChar_eq_pow_of_char_ne_two' h2 c
  have hc : Nat.card {z : K // z ^ 2 = c} = ({z : K | z ^ 2 = c}.toFinset.card) := by
    rw [← Nat.card_eq_card_toFinset]; rfl
  rw [hc, ← Int.cast_natCast, h, Int.cast_add, h', Int.cast_one]
  ring

/-- The points of an elliptic curve: the point at infinity and the affine solutions. -/
noncomputable def pointEquiv {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] :
    W.toAffine.Point ≃ Option {xy : K × K // W.toAffine.Equation xy.1 xy.2} where
  toFun P := match P with
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  invFun o := match o with
    | none => .zero
    | some ⟨(x, y), h⟩ => .some x y (WeierstrassCurve.Affine.equation_iff_nonsingular.mp h)
  left_inv P := by cases P <;> rfl
  right_inv o := by rcases o with _ | ⟨⟨x, y⟩, h⟩ <;> rfl

/-- **`#W(K) = 1 − H_q(W)` in `K`.** For an elliptic curve over a finite field of odd characteristic with `q`
elements, the number of points is `1 − hasseInvariant q W` in `K`. On the Frey stitch: the Hasse invariant read as
a point count. -/
theorem natCard_points {K : Type*} [Field K] [Fintype K] (h2 : ringChar K ≠ 2)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ((Nat.card W.toAffine.Point : ℕ) : K) = 1 - W.hasseInvariant (Fintype.card K) := by
  classical
  have h2' : (2 : K) ≠ 0 := Ring.two_ne_zero h2
  have hodd := FiniteField.odd_card_of_char_ne_two h2
  have hq3 : 3 ≤ Fintype.card K := by
    have := Fintype.one_lt_card (α := K); omega
  have hhalf : Fintype.card K / 2 = (Fintype.card K - 1) / 2 := by omega
  rw [Nat.card_congr (pointEquiv W), Finite.card_option,
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun x y => W.toAffine.Equation x y), Nat.card_sigma]
  simp_rw [natCard_y W h2']
  push_cast
  simp_rw [natCard_sqrts h2, Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, FiniteField.cast_card_eq_zero, zero_add]
  have hdeg : ((W.twoTorsionPolynomial.toPoly) ^ (Fintype.card K / 2)).natDegree < 2 * (Fintype.card K - 1) := by
    have h1 := Polynomial.natDegree_pow_le (p := W.twoTorsionPolynomial.toPoly) (n := Fintype.card K / 2)
    have h3 : W.twoTorsionPolynomial.toPoly.natDegree ≤ 3 := Polynomial.natDegree_cubic_le
    have : Fintype.card K / 2 * W.twoTorsionPolynomial.toPoly.natDegree ≤ Fintype.card K / 2 * 3 :=
      Nat.mul_le_mul_left _ h3
    omega
  have hsum := sum_eval_eq_neg_coeff _ hdeg
  simp_rw [Polynomial.eval_pow] at hsum
  rw [hsum, WeierstrassCurve.hasseInvariant, hhalf]
  ring

/-! ## Hasse invariant zero: no rational `p`-torsion -/

/-- **Hasse invariant zero ⇒ no `K`-rational point of order `p`.** Over a finite field of characteristic `p ≠ 2` with `q`
elements: `#W(K) ≡ 1 mod p`, so by Lagrange no point has order `p`. On the Frey stitch: one direction of Deuring. -/
theorem noTorsion_of_hasse_eq_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    (hp2 : p ≠ 2) (W : WeierstrassCurve K) [W.IsElliptic]
    (hH : W.hasseInvariant (Fintype.card K) = 0) :
    ∀ P : W.toAffine.Point, p • P = 0 → P = 0 := by
  have hc : ringChar K ≠ 2 := by rw [ringChar.eq K p]; exact hp2
  have hN := natCard_points hc W
  rw [hH, sub_zero] at hN
  have hndvd : ¬ p ∣ Nat.card W.toAffine.Point := by
    intro hdvd
    rw [(CharP.cast_eq_zero_iff K p _).mpr hdvd] at hN
    exact zero_ne_one hN
  intro P hP
  have hdvd : addOrderOf P ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hP
  rcases (Nat.dvd_prime hp.out).mp hdvd with h1 | hpP
  · exact AddMonoid.addOrderOf_eq_one_iff.mp h1
  · exfalso
    apply hndvd
    rw [← hpP]
    exact addOrderOf_dvd_natCard P

/-- **The FLT tree's two supersingular sets.** Over a finite field `K` of characteristic `p ≠ 2` with `q` elements,
`ssJSetHasse q K ⊆ ssJSet p K`: a `j` at which every curve has Hasse invariant zero is a `j` at which no curve has a
nonzero `K`-rational point of order `p`. -/
theorem ssJSetHasse_subset_ssJSet {K : Type*} [Field K] [Fintype K] [DecidableEq K] {p : ℕ} [Fact p.Prime]
    [CharP K p] (hp2 : p ≠ 2) :
    ModularCurve.ssJSetHasse (Fintype.card K) K ⊆ ModularCurve.ssJSet p K := by
  intro j hj W _ hWj
  exact noTorsion_of_hasse_eq_zero hp2 W (hj W hWj)

/-! ## The Frey curve over `𝔽_ℓ` -/

/-- `4` is nonzero in `ZMod ℓ` for an odd prime `ℓ`. -/
theorem four_ne_zero_zmod {ℓ : ℕ} [hℓp : Fact ℓ.Prime] (hℓ : ℓ ≠ 2) : (4 : ZMod ℓ) ≠ 0 := by
  intro h4
  have h4' : ((4 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h4
  rw [ZMod.natCast_eq_zero_iff] at h4'
  have h2 : ℓ ∣ 2 := hℓp.out.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 2 by simpa using h4')
  exact hℓ ((Nat.prime_dvd_prime_iff_eq hℓp.out Nat.prime_two).mp h2)

/-- **The Frey curve's point count over `𝔽_ℓ`.** For an odd prime `ℓ` and integers `A, B` with `Δ(E_{A,B}) ≠ 0` in
`𝔽_ℓ`: `#E_{A,B}(𝔽_ℓ) = 1 − 4ᵐ deuring m A B` in `𝔽_ℓ`, `m = (ℓ − 1)/2`. -/
theorem freyAB_natCard {ℓ : ℕ} [hℓp : Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (A B : ℤ)
    (hΔ : (freyAB (A : ZMod ℓ) (B : ZMod ℓ)).Δ ≠ 0) :
    ((Nat.card (freyAB (A : ZMod ℓ) (B : ZMod ℓ)).toAffine.Point : ℕ) : ZMod ℓ) =
      1 - 4 ^ ((ℓ - 1) / 2) * ((deuring ((ℓ - 1) / 2) A B : ℤ) : ZMod ℓ) := by
  have : (freyAB (A : ZMod ℓ) (B : ZMod ℓ)).IsElliptic :=
    (WeierstrassCurve.isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hΔ)
  have hc : ringChar (ZMod ℓ) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hℓ
  have hodd : Odd ℓ := hℓp.out.odd_of_ne_two hℓ
  rw [natCard_points hc, ZMod.card, hasse_freyAB _ _ hodd, deuring_intCast]

/-- **When the Frey curve is supersingular over `𝔽_ℓ`.** For an odd prime `ℓ` with `Δ(E_{A,B}) ≠ 0` in `𝔽_ℓ`, the
trace `a_ℓ = ℓ + 1 − #E_{A,B}(𝔽_ℓ)` is divisible by `ℓ` exactly when `ℓ ∣ deuring ((ℓ − 1)/2) A B`. On the Frey stitch:
Deuring's polynomial decides supersingularity in the trace sense. -/
theorem freyAB_trace_dvd_iff {ℓ : ℕ} [hℓp : Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (A B : ℤ)
    (hΔ : (freyAB (A : ZMod ℓ) (B : ZMod ℓ)).Δ ≠ 0) :
    (ℓ : ℤ) ∣ ((ℓ : ℤ) + 1 - (Nat.card (freyAB (A : ZMod ℓ) (B : ZMod ℓ)).toAffine.Point : ℤ)) ↔
      (ℓ : ℤ) ∣ deuring ((ℓ - 1) / 2) A B := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [freyAB_natCard hℓ A B hΔ, ZMod.natCast_self, zero_add, sub_sub_cancel]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (four_ne_zero_zmod hℓ)),
    fun h => by rw [h, mul_zero]⟩

/-- **A Frey triple dividing Deuring's polynomial has no `ℓ`-torsion over `𝔽_ℓ`.** -/
theorem freyAB_noTorsion_of_dvd_deuring {ℓ : ℕ} [hℓp : Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (A B : ℤ)
    (hΔ : (freyAB (A : ZMod ℓ) (B : ZMod ℓ)).Δ ≠ 0) (hD : (ℓ : ℤ) ∣ deuring ((ℓ - 1) / 2) A B) :
    ∀ P : (freyAB (A : ZMod ℓ) (B : ZMod ℓ)).toAffine.Point, ℓ • P = 0 → P = 0 := by
  have : (freyAB (A : ZMod ℓ) (B : ZMod ℓ)).IsElliptic :=
    (WeierstrassCurve.isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hΔ)
  apply noTorsion_of_hasse_eq_zero hℓ
  rw [ZMod.card]
  exact (freyAB_hasse_eq_zero_iff hℓ A B).mpr hD

end RH.FreyStitch
