-- MOVED from intake/raw/plans_2026-12-12/von_koch/FFLefschetz.lean@b75b7a677 (whole file, raw).
import Mathlib

/-!
# Lefschetz from the `L`-polynomial

For a curve over `F_q` the record proves two facts about the counts `A_n` of effective divisors of degree `n` and
`N_r = Σ_{d ∣ r} d · #{places of degree d}`:
* the divisor recursion `n A_n = Σ_{r=1}^n N_r A_{n−r}` (`AlgebraicCurve.card_effectiveDivisors_mul_eq_sum`);
* the `L`-polynomial: `(1 − T)(1 − qT) Σ A_n T^n = L(T)` with `deg L ≤ 2g`, `L(0) = 1` and the functional equation
  `L_{2g−i} q^i = q^g L_i` (`AlgebraicCurve.exists_LPolynomial_of_finite`).

From these alone this file derives the Lefschetz formula: `L` has `2g` reciprocal roots `α` over `ℂ`, with product `q^g`,
and `N_r = q^r + 1 − Σ α^r` for every `r ≥ 1` (`lefschetz_of_LPolynomial`). The route: `L(T) = Π (1 − αT)`; the
log-derivative of `A = Π(1 − αT)/((1 − T)(1 − qT))` gives `n A_n = Σ_r (q^r + 1 − Σ α^r) A_{n−r}`
(`recursion_of_product`); with `A_0 = 1` the two recursions determine the same `N_r`.
-/

set_option autoImplicit false

namespace RH.FFLefschetz

open Finset

/-- The reciprocal roots of an integer polynomial over `ℂ`: the roots of its reverse. -/
noncomputable def recRoots (L : Polynomial ℤ) : Multiset ℂ :=
  ((L.map (Int.castRingHom ℂ)).reverse).roots

section Reverse

variable (q g : ℕ) (hq : 1 ≤ q) (L : Polynomial ℤ) (hdeg : L.natDegree ≤ 2 * g)
    (h0 : L.coeff 0 = 1)
    (hfe : ∀ i ≤ 2 * g, L.coeff (2 * g - i) * (q : ℤ) ^ i = (q : ℤ) ^ g * L.coeff i)

include hq h0 hfe in
/-- The functional equation at `i = 2g` with `L(0) = 1`: the top coefficient `L_{2g}` is `q^g`. -/
lemma coeff_two_g : L.coeff (2 * g) = (q : ℤ) ^ g := by
  have h := hfe (2 * g) le_rfl
  rw [Nat.sub_self, h0, one_mul] at h
  have hq0 : (q : ℤ) ^ g ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : q ≠ 0))
  apply mul_left_cancel₀ hq0
  rw [← h, ← pow_add, two_mul]

include hq hdeg h0 hfe in
/-- Over `ℂ`, `L` has degree exactly `2g`. -/
lemma natDegree_map_eq : (L.map (Int.castRingHom ℂ)).natDegree = 2 * g := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · exact (Polynomial.natDegree_map_le).trans hdeg
  · rw [Polynomial.coeff_map, coeff_two_g q g hq L h0 hfe]
    simp only [map_pow, eq_intCast, Int.cast_natCast]
    exact pow_ne_zero _ (by exact_mod_cast (by omega : q ≠ 0))

include h0 in
/-- Over `ℂ`, `L(0) = 1`. -/
lemma coeff_zero_map : (L.map (Int.castRingHom ℂ)).coeff 0 = 1 := by
  rw [Polynomial.coeff_map, h0, map_one]

include hq hdeg h0 hfe in
/-- Over `ℂ`, the leading coefficient of `L` is `q^g`. -/
lemma leadingCoeff_map_eq : (L.map (Int.castRingHom ℂ)).leadingCoeff = (q : ℂ) ^ g := by
  rw [Polynomial.leadingCoeff, natDegree_map_eq q g hq L hdeg h0 hfe, Polynomial.coeff_map,
    coeff_two_g q g hq L h0 hfe]
  simp

include h0 in
/-- Over `ℂ`, `L` has trailing degree `0`. -/
lemma natTrailingDegree_map_eq : (L.map (Int.castRingHom ℂ)).natTrailingDegree = 0 := by
  rw [Polynomial.natTrailingDegree_eq_zero]
  right
  rw [coeff_zero_map L h0]
  exact one_ne_zero

include h0 in
/-- The reverse of `L` over `ℂ` is monic. -/
lemma reverse_monic : (L.map (Int.castRingHom ℂ)).reverse.Monic := by
  rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff,
    natTrailingDegree_map_eq L h0, coeff_zero_map L h0]

include hq hdeg h0 hfe in
/-- The reverse of `L` over `ℂ` has degree `2g`. -/
lemma reverse_natDegree_eq : (L.map (Int.castRingHom ℂ)).reverse.natDegree = 2 * g := by
  rw [Polynomial.reverse_natDegree, natTrailingDegree_map_eq L h0,
    natDegree_map_eq q g hq L hdeg h0 hfe, Nat.sub_zero]

end Reverse

/-- With `deg L ≤ 2g`, `L(0) = 1` and the functional equation, `L` has exactly `2g` reciprocal roots. -/
theorem recRoots_card (q g : ℕ) (hq : 1 ≤ q) (L : Polynomial ℤ) (hdeg : L.natDegree ≤ 2 * g)
    (h0 : L.coeff 0 = 1)
    (hfe : ∀ i ≤ 2 * g, L.coeff (2 * g - i) * (q : ℤ) ^ i = (q : ℤ) ^ g * L.coeff i) :
    (recRoots L).card = 2 * g := by
  rw [recRoots, IsAlgClosed.card_roots_eq_natDegree, reverse_natDegree_eq q g hq L hdeg h0 hfe]

/-- Their product is `q^g`. -/
theorem recRoots_prod (q g : ℕ) (hq : 1 ≤ q) (L : Polynomial ℤ) (hdeg : L.natDegree ≤ 2 * g)
    (h0 : L.coeff 0 = 1)
    (hfe : ∀ i ≤ 2 * g, L.coeff (2 * g - i) * (q : ℤ) ^ i = (q : ℤ) ^ g * L.coeff i) :
    (recRoots L).prod = (q : ℂ) ^ g := by
  have h := (IsAlgClosed.splits (L.map (Int.castRingHom ℂ)).reverse).coeff_zero_eq_prod_roots_of_monic
    (reverse_monic L h0)
  rw [Polynomial.coeff_zero_reverse, leadingCoeff_map_eq q g hq L hdeg h0 hfe,
    reverse_natDegree_eq q g hq L hdeg h0 hfe, pow_mul] at h
  rw [recRoots, h]
  simp

/-- The reverse of `X − α` is `1 − αX`. -/
lemma reverse_X_sub_C (α : ℂ) :
    (Polynomial.X - Polynomial.C α : Polynomial ℂ).reverse = 1 - Polynomial.C α * Polynomial.X := by
  ext n
  rw [Polynomial.coeff_reverse, Polynomial.natDegree_X_sub_C]
  rcases n with _ | _ | m
  · simp
  · simp [Polynomial.coeff_one]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
    simp [Polynomial.coeff_X, Polynomial.coeff_one]

/-- The reverse of `Π (X − α)` is `Π (1 − αX)`. -/
lemma reverse_prod_X_sub_C (S : Multiset ℂ) :
    (S.map fun α => (Polynomial.X - Polynomial.C α : Polynomial ℂ)).prod.reverse =
      (S.map fun α => (1 - Polynomial.C α * Polynomial.X : Polynomial ℂ)).prod := by
  induction S using Multiset.induction_on with
  | empty => simpa using Polynomial.reverse_C (1 : ℂ)
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul_of_domain, ih,
      reverse_X_sub_C, Multiset.map_cons, Multiset.prod_cons]

/-- Reversing twice returns a polynomial with nonzero constant coefficient. -/
lemma reverse_reverse_of_coeff_zero (p : Polynomial ℂ) (hp : p.coeff 0 ≠ 0) :
    p.reverse.reverse = p := by
  have ht : p.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hp)
  have hn : p.reverse.natDegree = p.natDegree := by
    rw [Polynomial.reverse_natDegree, ht, Nat.sub_zero]
  conv_lhs => rw [Polynomial.reverse, hn]
  rw [Polynomial.reverse, Polynomial.reflect_reflect]

set_option linter.unusedVariables false in
/-- `L(T) = Π_α (1 − α T)` over `ℂ`, as power series. -/
theorem coe_eq_prod (q g : ℕ) (hq : 1 ≤ q) (L : Polynomial ℤ) (hdeg : L.natDegree ≤ 2 * g)
    (h0 : L.coeff 0 = 1)
    (hfe : ∀ i ≤ 2 * g, L.coeff (2 * g - i) * (q : ℤ) ^ i = (q : ℤ) ^ g * L.coeff i) :
    (((L.map (Int.castRingHom ℂ) : Polynomial ℂ)) : PowerSeries ℂ) =
      ((recRoots L).map fun α => (1 - PowerSeries.C α * PowerSeries.X : PowerSeries ℂ)).prod := by
  have hsplit := (IsAlgClosed.splits (L.map (Int.castRingHom ℂ)).reverse).eq_prod_roots_of_monic
    (reverse_monic L h0)
  have hp : L.map (Int.castRingHom ℂ) =
      ((recRoots L).map fun α => (1 - Polynomial.C α * Polynomial.X : Polynomial ℂ)).prod := by
    rw [← reverse_prod_X_sub_C, recRoots, ← hsplit, reverse_reverse_of_coeff_zero]
    rw [coeff_zero_map L h0]; exact one_ne_zero
  rw [hp]
  have := map_multiset_prod (Polynomial.coeToPowerSeries.ringHom (R := ℂ))
    ((recRoots L).map fun α => (1 - Polynomial.C α * Polynomial.X : Polynomial ℂ))
  rw [Polynomial.coeToPowerSeries.ringHom_apply] at this
  rw [this, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro α _
  simp

section LogDerivative

open PowerSeries

/-- The series `−Σ_{r≥1} β^r X^r`, the log-derivative `X E'/E` of `E = 1 − βX`. -/
noncomputable def logSer (β : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun r => if r = 0 then 0 else -β ^ r

lemma coeff_logSer (β : ℂ) (r : ℕ) : coeff r (logSer β) = if r = 0 then 0 else -β ^ r := by
  simp [logSer]

/-- `θ = X · d/dX` is a derivation. -/
lemma theta_mul (f g : PowerSeries ℂ) :
    X * d⁄dX ℂ (f * g) = (X * d⁄dX ℂ f) * g + f * (X * d⁄dX ℂ g) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

/-- `θ(1 − βX) = (1 − βX) · logSer β`. -/
lemma theta_lin (β : ℂ) :
    X * d⁄dX ℂ (1 - C β * X : PowerSeries ℂ) = (1 - C β * X) * logSer β := by
  have h : d⁄dX ℂ (1 - C β * X : PowerSeries ℂ) = - C β := by
    rw [map_sub, derivative_one, Derivation.leibniz, derivative_C, derivative_X]
    simp
  rw [h]
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul]
  rcases n with _ | _ | m
  · simp [coeff_logSer]
  · simp [coeff_logSer, coeff_succ_X_mul]
  · simp [coeff_logSer, coeff_succ_X_mul, pow_succ, coeff_X]
    ring

/-- `θ Π(1 − αX) = Π(1 − αX) · Σ_α logSer α`. -/
lemma theta_prod (S : Multiset ℂ) :
    X * d⁄dX ℂ (S.map fun α => (1 - C α * X : PowerSeries ℂ)).prod =
      (S.map fun α => (1 - C α * X : PowerSeries ℂ)).prod * (S.map logSer).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, theta_mul, theta_lin, ih, Multiset.map_cons,
      Multiset.sum_cons]
    ring

lemma coeff_sum_logSer (S : Multiset ℂ) (r : ℕ) :
    coeff r (S.map logSer).sum = if r = 0 then 0 else -(S.map (· ^ r)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, map_add, ih, coeff_logSer, Multiset.map_cons,
      Multiset.sum_cons]
    split_ifs <;> ring

lemma coeff_theta (f : PowerSeries ℂ) (n : ℕ) : coeff n (X * d⁄dX ℂ f) = n * coeff n f := by
  rcases n with _ | m
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

/-- **The log-derivative.** If `A · (1 − T)(1 − qT) = Π_α (1 − αT)` as power series over `ℂ`, then
`n A_n = Σ_{r=1}^n (q^r + 1 − Σ_α α^r) A_{n−r}` for every `n`. -/
theorem recursion_of_product (q : ℂ) (S : Multiset ℂ) (A : ℕ → ℂ)
    (hA : PowerSeries.mk A * ((1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X)) =
      (S.map fun α => (1 - PowerSeries.C α * PowerSeries.X : PowerSeries ℂ)).prod)
    (n : ℕ) :
    (n : ℂ) * A n = ∑ r ∈ Icc 1 n, (q ^ r + 1 - (S.map (· ^ r)).sum) * A (n - r) := by
  set Q : PowerSeries ℂ := (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) with hQ
  set B : PowerSeries ℂ := (S.map logSer).sum - logSer 1 - logSer q with hB
  have hQθ : X * d⁄dX ℂ Q = Q * (logSer 1 + logSer q) := by
    have h1 : (1 - X : PowerSeries ℂ) = 1 - C (1 : ℂ) * X := by simp
    rw [hQ, theta_mul, h1, theta_lin, theta_lin]; ring
  have hQ0 : Q ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    simp [hQ] at this
  have key : X * d⁄dX ℂ (PowerSeries.mk A) = PowerSeries.mk A * B := by
    have h := congrArg (fun f => X * d⁄dX ℂ f) hA
    rw [theta_mul, theta_prod, ← hA, hQθ] at h
    apply mul_right_cancel₀ hQ0
    rw [hB]
    linear_combination h
  have hc := congrArg (coeff n) key
  rw [coeff_theta, coeff_mul, coeff_mk] at hc
  rw [hc]
  have hBc : ∀ r, coeff r B = if r = 0 then 0 else q ^ r + 1 - (S.map (· ^ r)).sum := by
    intro r
    rw [hB, map_sub, map_sub, coeff_sum_logSer, coeff_logSer, coeff_logSer]
    split_ifs <;> simp; ring
  simp_rw [coeff_mk, hBc]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => A j * (if i = 0 then 0 else
    q ^ i + 1 - (S.map (· ^ i)).sum)), Finset.sum_range_succ']
  simp only [Nat.succ_ne_zero, if_false, if_true, mul_zero, add_zero]
  rw [Finset.range_eq_Ico,
    Finset.sum_Ico_add' (fun i => A (n - i) * (q ^ i + 1 - (S.map (· ^ i)).sum)),
    zero_add, Finset.Ico_add_one_right_eq_Icc]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

end LogDerivative

/-- **Lefschetz from the `L`-polynomial.** The divisor recursion and the `L`-polynomial give `2g` reciprocal roots with
product `q^g` and `N_r = q^r + 1 − Σ α^r` for every `r ≥ 1`. -/
theorem lefschetz_of_LPolynomial (q g : ℕ) (hq : 1 ≤ q) (A N : ℕ → ℕ)
    (hrec : ∀ n, n * A n = ∑ r ∈ Icc 1 n, N r * A (n - r))
    (L : Polynomial ℤ) (hdeg : L.natDegree ≤ 2 * g) (h0 : L.coeff 0 = 1)
    (hfe : ∀ i ≤ 2 * g, L.coeff (2 * g - i) * (q : ℤ) ^ i = (q : ℤ) ^ g * L.coeff i)
    (hA : (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℤ) * PowerSeries.X) *
        PowerSeries.mk (fun n => (A n : ℤ)) = (L : PowerSeries ℤ)) :
    ∃ S : Multiset ℂ, S.card = 2 * g ∧ S.prod = (q : ℂ) ^ g ∧
      ∀ m, 1 ≤ m → (N m : ℂ) = (q : ℂ) ^ m + 1 - (S.map (· ^ m)).sum := by
  refine ⟨recRoots L, recRoots_card q g hq L hdeg h0 hfe, recRoots_prod q g hq L hdeg h0 hfe, ?_⟩
  have hAC : PowerSeries.mk (fun n => (A n : ℂ)) *
      ((1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℂ) * PowerSeries.X)) =
      ((recRoots L).map fun α => (1 - PowerSeries.C α * PowerSeries.X : PowerSeries ℂ)).prod := by
    rw [← coe_eq_prod q g hq L hdeg h0 hfe, Polynomial.polynomial_map_coe, ← hA]
    rw [map_mul, map_mul, map_sub, map_sub, map_one, map_mul, PowerSeries.map_X, PowerSeries.map_C]
    have hmk : PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.mk fun n => (A n : ℤ)) =
        PowerSeries.mk fun n => (A n : ℂ) := by
      ext n; simp
    rw [hmk]
    simp only [eq_intCast, Int.cast_natCast]
    ring
  have hrecC := recursion_of_product (q : ℂ) (recRoots L) (fun n => (A n : ℂ)) hAC
  have hA0 : A 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hA
    simp [h0] at h
    exact_mod_cast h
  intro m hm
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 := hrecC (k + 1)
    have h2 := congrArg (Nat.cast : ℕ → ℂ) (hrec (k + 1))
    push_cast at h1 h2
    rw [h2, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)] at h1
    have hs : ∑ r ∈ Icc 1 k, (N r : ℂ) * (A (k + 1 - r) : ℂ) =
        ∑ r ∈ Icc 1 k, ((q : ℂ) ^ r + 1 - ((recRoots L).map (· ^ r)).sum) * (A (k + 1 - r) : ℂ) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_Icc] at hr
      rw [ih r (by omega) hr.1]
    rw [hs, Nat.sub_self, hA0] at h1
    simpa using h1

end RH.FFLefschetz
