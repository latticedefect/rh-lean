import FullConvolutionArithmetic
import MixedCellIdentities

/-! Actual zeta normalization and the prime-product identification of V295's F. -/

noncomputable section
open Finset ArithmeticFunction

namespace DesertTargetAudit.V295

theorem Z3_eq_tsum : Z3 = ∑' n : ℕ, 1 / (n : ℝ)^3 := by
  have hz := zeta_nat_eq_tsum_of_gt_one (by norm_num : 1 < (3 : ℕ))
  have hc : ((∑' n : ℕ, 1 / (n : ℝ)^3 : ℝ) : ℂ) = riemannZeta 3 := by
    rw [Complex.ofReal_tsum]
    push_cast
    exact hz.symm
  simpa [Z3] using congrArg Complex.re hc.symm

theorem ofReal_Z3 : (Z3 : ℂ) = riemannZeta 3 := by
  rw [Z3_eq_tsum, Complex.ofReal_tsum]
  push_cast
  exact (zeta_nat_eq_tsum_of_gt_one (by norm_num : 1 < (3 : ℕ))).symm

theorem r_prod (T : Finset ℕ) : r (∏ p ∈ T, p) = ∏ p ∈ T, r p := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih => rw [Finset.prod_insert hp, Finset.prod_insert hp, r_mul, ih]

theorem P_eq_divisor_sum (n : ℕ) :
    P n = ∑ d ∈ n.divisors, muAF d * r d := by
  simpa [P, u, zetaAF] using
    (ArithmeticFunction.coe_mul_zeta_apply (f := u) (x := n))

theorem P_eq_powerset {n : ℕ} (hn : n ≠ 0) :
    P n = ∑ T ∈ n.primeFactors.powerset, (-1 : ℝ)^T.card * r (∏ p ∈ T, p) := by
  rw [P_eq_divisor_sum]
  have ht := V251.sum_divisors_moebius_eq_sum_powerset hn (fun d => (r d : ℂ))
  change (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * r d) = _
  exact_mod_cast ht

/-- The product is over all distinct prime divisors of any positive n;
there is no squarefree hypothesis on n. -/
theorem P_eq_prime_product {n : ℕ} (hn : n ≠ 0) :
    P n = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)^2) := by
  rw [P_eq_powerset hn]
  have ht := Finset.prod_add (fun p : ℕ => -r p) (fun _ => (1 : ℝ)) n.primeFactors
  simp only [Finset.prod_const_one, mul_one, Finset.prod_neg] at ht
  calc
    (∑ T ∈ n.primeFactors.powerset, (-1 : ℝ)^T.card * r (∏ p ∈ T, p)) =
        ∑ T ∈ n.primeFactors.powerset, (-1 : ℝ)^T.card * ∏ p ∈ T, r p := by
      apply Finset.sum_congr rfl
      intro T _
      rw [r_prod]
    _ = ∏ p ∈ n.primeFactors, (-r p + 1) := ht.symm
    _ = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)^2) := by
      apply Finset.prod_congr rfl
      intro p _
      simp only [r_apply]
      ring

theorem F_eq_prime_product {n : ℕ} (hn : n ≠ 0) :
    F n = K * (∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)^2)) - (K - 1) := by
  change K * P n - lambda * zetaAF n = _
  rw [P_eq_prime_product hn, zetaAF_apply hn]
  simp [lambda]

end DesertTargetAudit.V295
