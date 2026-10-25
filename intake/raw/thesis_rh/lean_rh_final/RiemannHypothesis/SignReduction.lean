import RiemannHypothesis.PaymentFG
import Mathlib.NumberTheory.Chebyshev

open ArithmeticFunction Real
open RiemannHypothesis.PaymentFG

namespace RiemannHypothesis.SignReduction

/-- **Fact 1 (exact).** `cosh((log n)/2) = (√n + 1/√n)/2`. -/
lemma cosh_half_log (n : ℕ) (hn : 1 ≤ n) :
    Real.cosh (Real.log n / 2) = (Real.sqrt n + (Real.sqrt n)⁻¹) / 2 := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hexp : Real.exp (Real.log n / 2) = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnpos]; ring_nf
  rw [Real.cosh_eq, hexp, Real.exp_neg, hexp]

/-- **Fact 2 (sound bound).** For `log n ≤ L`: `cosh((L − log n)/2) ≤ (e^{L/2}/√n + 1)/2`. -/
lemma cosh_half_shift_le (n : ℕ) (L : ℝ) (hn : 1 ≤ n) (hlog : Real.log n ≤ L) :
    Real.cosh ((L - Real.log n) / 2) ≤ (Real.exp (L/2) * (Real.sqrt n)⁻¹ + 1) / 2 := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hexp : Real.exp (Real.log n / 2) = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnpos]; ring_nf
  rw [Real.cosh_eq]
  have h1 : Real.exp ((L - Real.log n) / 2) = Real.exp (L/2) * (Real.sqrt n)⁻¹ := by
    rw [← hexp, ← Real.exp_neg, ← Real.exp_add]; ring_nf
  have h2 : Real.exp (-((L - Real.log n) / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  rw [h1] at *; linarith [h2]

/-- **Per-tooth bound (sound).** -/
lemma tooth_le (n : ℕ) (L : ℝ) (hn : 2 ≤ n) (hlog : Real.log n ≤ L) :
    2 * combW n * ((1 / 2) * Real.cosh ((L - Real.log n) / 2)
        + (1 / 2) * Real.cosh (Real.log n / 2))
      ≤ (1/2) * Real.exp (L/2) * (Λ n / n) + (1/2) * (Λ n / Real.sqrt n)
        + (1/2) * Λ n + (1/2) * (Λ n / n) := by
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
  have hsq : (0:ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hsvne : Real.sqrt (n:ℝ) ≠ 0 := ne_of_gt hsq
  have hsq2 : Real.sqrt n * Real.sqrt n = (n:ℝ) := Real.mul_self_sqrt (le_of_lt hnpos)
  have hinv2 : (Real.sqrt (n:ℝ))⁻¹ * (Real.sqrt (n:ℝ))⁻¹ = (n:ℝ)⁻¹ := by rw [← mul_inv, hsq2]
  have hmul1 : (Real.sqrt (n:ℝ))⁻¹ * Real.sqrt (n:ℝ) = 1 := inv_mul_cancel₀ hsvne
  have hLam : (0:ℝ) ≤ Λ n := vonMangoldt_nonneg
  have hwnn : (0:ℝ) ≤ Λ n / Real.sqrt n := by positivity
  have hcomb : combW n = Λ n / Real.sqrt n := rfl
  have hA := cosh_half_shift_le n L hn1 hlog
  have hB := cosh_half_log n hn1
  have hAw : combW n * Real.cosh ((L - Real.log n) / 2)
      ≤ (1/2) * Real.exp (L/2) * (Λ n / n) + (1/2) * (Λ n / Real.sqrt n) := by
    rw [hcomb]
    refine le_trans (mul_le_mul_of_nonneg_left hA hwnn) (le_of_eq ?_)
    rw [div_eq_mul_inv (Λ n) (Real.sqrt (n:ℝ)), div_eq_mul_inv (Λ n) (n:ℝ), ← hinv2]
    ring
  have hBw : combW n * Real.cosh (Real.log n / 2)
      = (1/2) * Λ n + (1/2) * (Λ n / n) := by
    rw [hcomb, hB, div_eq_mul_inv (Λ n) (Real.sqrt (n:ℝ)), div_eq_mul_inv (Λ n) (n:ℝ), ← hinv2]
    linear_combination (Λ n / 2) * hmul1
  have hexpand : 2 * combW n * ((1 / 2) * Real.cosh ((L - Real.log n) / 2)
        + (1 / 2) * Real.cosh (Real.log n / 2))
      = combW n * Real.cosh ((L - Real.log n) / 2) + combW n * Real.cosh (Real.log n / 2) := by
    ring
  rw [hexpand]; linarith [hAw, hBw]

end RiemannHypothesis.SignReduction

namespace RiemannHypothesis.SignReduction

/-- **Comb-block decomposition (sound).** The full comb block is dominated by the four
explicit Chebyshev-controlled sums. -/
lemma comb_block_le (T : Finset ℕ) (L : ℝ)
    (hteeth : ∀ n ∈ T, (2:ℕ) ≤ n ∧ Real.log n ≤ L) :
    2 * ∑ n ∈ T, combW n * ((1 / 2) * Real.cosh ((L - Real.log n) / 2)
        + (1 / 2) * Real.cosh (Real.log n / 2))
      ≤ (1/2) * Real.exp (L/2) * (∑ n ∈ T, Λ n / n)
        + (1/2) * (∑ n ∈ T, Λ n / Real.sqrt n)
        + (1/2) * (∑ n ∈ T, Λ n)
        + (1/2) * (∑ n ∈ T, Λ n / n) := by
  rw [Finset.mul_sum]
  have hle : ∑ n ∈ T, 2 * (combW n * ((1/2)*Real.cosh ((L - Real.log n)/2)
        + (1/2)*Real.cosh (Real.log n/2)))
      ≤ ∑ n ∈ T, ((1/2)*Real.exp (L/2)*(Λ n/n) + (1/2)*(Λ n/Real.sqrt n)
        + (1/2)*Λ n + (1/2)*(Λ n/n)) := by
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hn2, hnL⟩ := hteeth n hn
    have ht := tooth_le n L hn2 hnL
    calc 2 * (combW n * ((1/2)*Real.cosh ((L - Real.log n)/2)
            + (1/2)*Real.cosh (Real.log n/2)))
        = 2 * combW n * ((1/2)*Real.cosh ((L - Real.log n)/2)
            + (1/2)*Real.cosh (Real.log n/2)) := by ring
      _ ≤ _ := ht
  refine le_trans hle (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Conditional reduction of `sign_ineq` (PROVED, modulo one scalar inequality).**
Given the single scalar inequality `pole_dominates` — that the pole growth block
dominates the four Chebyshev comb sums — `sign_ineq` follows. This isolates the ENTIRE
remaining difficulty into `pole_dominates`. -/
theorem sign_ineq_of_pole_dominates (T : Finset ℕ) (L : ℝ)
    (hteeth : ∀ n ∈ T, (2:ℕ) ≤ n ∧ Real.log n ≤ L)
    (pole_dominates :
      (1/2) * Real.exp (L/2) * (∑ n ∈ T, Λ n / n)
        + (1/2) * (∑ n ∈ T, Λ n / Real.sqrt n)
        + (1/2) * (∑ n ∈ T, Λ n)
        + (1/2) * (∑ n ∈ T, Λ n / n)
      ≤ 4 * poleSharp L * ((1/2) * Real.cosh (L/2) + 1/2)) :
    0 ≤ MsharpDeriv T combW L := by
  unfold MsharpDeriv
  have hdecomp := comb_block_le T L hteeth
  linarith [hdecomp, pole_dominates]

end RiemannHypothesis.SignReduction

namespace RiemannHypothesis.SignReduction

/-!
## The obstruction: `pole_dominates` is NOT reachable from the corpus bricks

The reduction above is exact/sound: `sign_ineq ⇐ pole_dominates`, where (writing `x = e^L`,
so `√x = e^{L/2}` and `log x = L`)

  LHS(pole_dominates) = ½·e^{L/2}·S₁ + ½·S_½ + ½·S₀ + ½·S₁,
    with  S₀ = ∑_{n∈T} Λn ,  S₁ = ∑_{n∈T} Λn/n ,  S_½ = ∑_{n∈T} Λn/√n ,
  RHS(pole_dominates) = 4·(sinh(L/2)+L/2)·(½cosh(L/2)+½).

Exact expansion of the RHS gives leading term **½·e^L** (the `sinh L` term):
  RHS = ½e^L + (1 + L/2)·e^{L/2} + L − ½e^{-L}.

The **dominant** LHS term is `½·S₀ = ½·∑_{n∈T}Λn`.  For the worst-case (full) comb this is
`½·ψ(e^L)`.  The ONLY upper bound on ψ in the corpus is the Chebyshev bound
`Chebyshev.psi_le : ψ x ≤ log 4·x + 2√x·log x` (leading constant **log 4 ≈ 1.386**), giving

  ½·S₀ ≤ ½·log 4·e^L + e^{L/2}·L.

So the brick-bounded LHS has leading term **½·log 4·e^L**, versus the pole's **½·e^L**.
Since `log 4 > 1` (`log_four_gt_one`), the brick-bounded LHS EXCEEDS the RHS at leading
order by `½(log 4 − 1)·e^L ≈ 0.193·e^L → +∞`.  The race is lost.

Numerical receipts (exact sums, full comb up to L=14) confirm both facts:
  • the TRUE margin `RHS − LHS` is positive and grows (≈ 0.7·√x): `sign_ineq` is TRUE;
  • the BRICK-bounded margin is negative and diverges: L=2 → −16.9, L=6 → −277,
    L=10 → −6341, L=14 → −252119  (≈ −½(log4−1)·e^L).

Two independent bricks are quantitatively too weak, each at its own scale:
  • S₀ (= ∑Λn): available `log 4·x`; need `x + o(x)` (PNT). Loss factor log 4 ≈ 1.386, fatal
    at the `x`-scale.
  • S_½ (= ∑Λn/√n): available `2(log 4+4)√x ≈ 10.8√x` (`CombFloor.sum_vonMangoldt_div_sqrt_le`);
    need the sharp `≈ 2√x` (Rosser–Schoenfeld c ≈ 1.039). Loss factor ≈ 5.4, fatal at the
    `√x`-scale — which is the scale of the true margin.

Hence `pole_dominates` (and therefore `sign_ineq`) requires PNT-with-error-term /
Rosser–Schoenfeld control of `ψ(x) − x` at the `√x` scale, which is NOT in the vendored
corpus (searched: `Chebyshev.*`, no `psi.IsEquivalent`/`theta.IsEquivalent`/PNT present).
The task's suggested estimate `LHS ≤ ¼·log4·e^L` carries a **factor-2 slip**: the `cosh(u/2)`
piece contributes `½·∑Λn` (exact, see `tooth_le`), not `¼`, so the leading LHS coefficient is
`½·log 4`, not `¼·log 4`, and the honest race is `½·log4·e^L` vs `½·e^L` — LOST, not won.
-/

/-- **Obstruction certificate.**  `log 4 > 1`: the sharpest corpus main term for `∑Λn`
(`log 4·x`) strictly exceeds the pole's main term (`1·x`) after the common `½·e^L` scale,
so any brick-bounded proof of `pole_dominates` fails at leading order. -/
theorem log_four_gt_one : (1:ℝ) < Real.log 4 := by
  have h : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
  calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) h

end RiemannHypothesis.SignReduction
