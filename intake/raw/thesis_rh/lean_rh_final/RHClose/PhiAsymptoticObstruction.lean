import RHClose.RealRootedClosed
import RHClose.BudgetProductLimit

/-!
# A two-sided envelope for the actual Pólya kernel

The upper estimate is `PolyaKernelSchwartz.polya_decay_right`; the lower estimate
retains the first positive term. These bounds are inputs to an obstruction to
direct de Bruijn budget representations, not a proof of RH or of that obstruction.
No asymptotic expansion or numerical estimate is assumed.
-/

namespace RHClose.PhiAsymptoticObstruction

open RiemannHypothesis.PolyaKernel
open scoped BigOperators

noncomputable section

/-- The explicit coefficient in the lower envelope is positive. -/
theorem lower_coefficient_pos : 0 < 2 * Real.pi ^ 2 - 3 * Real.pi := by
  nlinarith [Real.pi_gt_three, Real.pi_pos]

/-- The first term gives a lower bound with the same exponential scales as the
existing upper bound, uniformly on the whole nonnegative half-line. -/
theorem phi_lower_envelope {u : ℝ} (hu : 0 ≤ u) :
    (2 * Real.pi ^ 2 - 3 * Real.pi) *
        (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))) ≤ Phi u := by
  let term : ℕ → ℝ := fun n =>
    (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
      - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)) *
      Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))
  have hs : Summable term := by
    by_contra hn
    have hz : Phi u = 0 := tsum_eq_zero_of_not_summable hn
    exact (RHClose.RealRootedClosed.phi_pos_of_nonneg hu).ne' hz
  have hfirst : term 1 ≤ Phi u :=
    hs.le_tsum 1 (fun n _ => RHClose.PhiPositivity.term_nonneg hu n)
  have hexp : Real.exp (5 * u / 2) ≤ Real.exp (9 * u / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hcoeff : (2 * Real.pi ^ 2 - 3 * Real.pi) * Real.exp (9 * u / 2) ≤
      2 * Real.pi ^ 2 * Real.exp (9 * u / 2) -
        3 * Real.pi * Real.exp (5 * u / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 3 * Real.pi)]
  calc
    (2 * Real.pi ^ 2 - 3 * Real.pi) *
        (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u)))
      = ((2 * Real.pi ^ 2 - 3 * Real.pi) * Real.exp (9 * u / 2)) *
          Real.exp (-Real.pi * Real.exp (2 * u)) := by ring
    _ ≤ term 1 := by
      simpa only [term, Nat.cast_one, one_pow, mul_one, neg_mul] using
        mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos (-Real.pi * Real.exp (2 * u))).le
    _ ≤ Phi u := hfirst

/-- The kernel has matching upper and lower exponential envelopes. -/
theorem phi_two_sided_envelope :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, 0 ≤ u →
      (2 * Real.pi ^ 2 - 3 * Real.pi) *
          (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))) ≤ Phi u ∧
      Phi u ≤ B *
          (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))) := by
  obtain ⟨C, hC⟩ := polya_decay_right
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u hu => ?_⟩
  refine ⟨phi_lower_envelope hu, ?_⟩
  exact (le_abs_self (Phi u)).trans ((hC u hu).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)))

/-! The following identities expose the residual growth after the only plausible
quadratic cosh decay is removed. -/

theorem budget_exponent_identity (u : ℝ) :
    4 * Real.pi * Real.cosh u ^ 2 - Real.pi * Real.exp (2 * u) =
      2 * Real.pi + Real.pi * Real.exp (-(2 * u)) := by
  have hc : 4 * Real.cosh u ^ 2 =
      Real.exp (2 * u) + Real.exp (-(2 * u)) + 2 := by
    nlinarith [Real.cosh_two_mul u, Real.cosh_sq_sub_sinh_sq u, Real.cosh_eq (2 * u)]
  have hp := congrArg (fun x : ℝ => Real.pi * x) hc
  nlinarith [hp]

private theorem envelope_multiplier_identity (u : ℝ) :
    Real.exp (4 * Real.pi * Real.cosh u ^ 2) *
        (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))) =
      Real.exp (9 * u / 2) *
        Real.exp (2 * Real.pi + Real.pi * Real.exp (-(2 * u))) := by
  simp only [← Real.exp_add]
  congr 1
  nlinarith [budget_exponent_identity u]

/-- At lambda = 4 pi, the residual lies between positive constant multiples of
exp(9u/2). This is an envelope, not an asserted asymptotic equivalence. -/
theorem phi_budget_residual_envelope :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ u : ℝ, 0 ≤ u →
      A * Real.exp (9 * u / 2) ≤ Real.exp (4 * Real.pi * Real.cosh u ^ 2) * Phi u ∧
      Real.exp (4 * Real.pi * Real.cosh u ^ 2) * Phi u ≤ B * Real.exp (9 * u / 2) := by
  obtain ⟨C, hC, hbounds⟩ := phi_two_sided_envelope
  refine ⟨(2 * Real.pi ^ 2 - 3 * Real.pi) * Real.exp (2 * Real.pi),
    C * Real.exp (3 * Real.pi), mul_pos lower_coefficient_pos (Real.exp_pos _),
    mul_pos hC (Real.exp_pos _), fun u hu => ?_⟩
  obtain ⟨hlower, hupper⟩ := hbounds u hu
  have he0 : 0 ≤ Real.exp (-(2 * u)) := (Real.exp_pos _).le
  have he1 : Real.exp (-(2 * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hlo : Real.exp (2 * Real.pi) ≤
      Real.exp (2 * Real.pi + Real.pi * Real.exp (-(2 * u))) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg Real.pi_pos.le he0])
  have hhi : Real.exp (2 * Real.pi + Real.pi * Real.exp (-(2 * u))) ≤
      Real.exp (3 * Real.pi) := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hl := mul_le_mul_of_nonneg_left hlower
    (Real.exp_pos (4 * Real.pi * Real.cosh u ^ 2)).le
  have hh := mul_le_mul_of_nonneg_left hupper
    (Real.exp_pos (4 * Real.pi * Real.cosh u ^ 2)).le
  have hiden := envelope_multiplier_identity u
  constructor
  · calc
      ((2 * Real.pi ^ 2 - 3 * Real.pi) * Real.exp (2 * Real.pi)) * Real.exp (9 * u / 2)
          ≤ (2 * Real.pi ^ 2 - 3 * Real.pi) *
            (Real.exp (9 * u / 2) * Real.exp (2 * Real.pi + Real.pi * Real.exp (-(2 * u)))) := by
              nlinarith [mul_le_mul_of_nonneg_left hlo
                (mul_pos lower_coefficient_pos (Real.exp_pos (9 * u / 2))).le]
      _ ≤ Real.exp (4 * Real.pi * Real.cosh u ^ 2) * Phi u := by
        rw [← hiden]
        nlinarith [hl]
  · calc
      Real.exp (4 * Real.pi * Real.cosh u ^ 2) * Phi u
          ≤ C * (Real.exp (9 * u / 2) *
            Real.exp (2 * Real.pi + Real.pi * Real.exp (-(2 * u)))) := by
              rw [← hiden]
              nlinarith [hh]
      _ ≤ (C * Real.exp (3 * Real.pi)) * Real.exp (9 * u / 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hhi (mul_pos hC (Real.exp_pos (9 * u / 2))).le]

/-- The residual cannot dominate a positive multiple of exp(5u) on the entire
nonnegative half-line. Five positive cosh factors would supply exactly such a bound. -/
theorem no_fifth_exponential_lower {D : ℝ} (hD : 0 < D) :
    ¬ ∀ u : ℝ, 0 ≤ u → D * Real.exp (5 * u) ≤
      Real.exp (4 * Real.pi * Real.cosh u ^ 2) * Phi u := by
  intro hlower
  obtain ⟨A, B, hA, hB, hbounds⟩ := phi_budget_residual_envelope
  have hlin (u : ℝ) (hu : 0 ≤ u) : D * (1 + u / 2) ≤ B := by
    have h := (hlower u hu).trans (hbounds u hu).2
    have hsplit : Real.exp (5 * u) = Real.exp (u / 2) * Real.exp (9 * u / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit, ← mul_assoc] at h
    have hc := (mul_le_mul_iff_left₀ (Real.exp_pos (9 * u / 2))).mp h
    have he : 1 + u / 2 ≤ Real.exp (u / 2) := by
      simpa [add_comm] using Real.add_one_le_exp (u / 2)
    exact (mul_le_mul_of_nonneg_left he hD.le).trans hc
  have hu : 0 ≤ 2 * (B / D + 1) := by positivity
  have h := hlin (2 * (B / D + 1)) hu
  have hdiv : D * (B / D) = B := by field_simp
  nlinarith [hdiv]

/-- Five positive cosh factors cannot all be bounded above by the actual
lambda = 4 pi residual, even after multiplying their product by any positive scalar. -/
theorem no_five_cosh_factors_lower (c : Fin 5 → ℝ) (hc : ∀ i, 0 < c i)
    {D : ℝ} (hD : 0 < D) :
    ¬ ∀ u : ℝ, 0 ≤ u → D * (∏ i, (1 + c i * Real.cosh u)) ≤
      Real.exp (4 * Real.pi * Real.cosh u ^ 2) * Phi u := by
  intro hbound
  have hp : 0 < ∏ i, c i / 2 := Finset.prod_pos (fun i _ => div_pos (hc i) (by norm_num))
  apply no_fifth_exponential_lower (mul_pos hD hp)
  intro u hu
  have hprod : (∏ i, c i / 2 * Real.exp u) ≤ ∏ i, (1 + c i * Real.cosh u) := by
    apply Finset.prod_le_prod
    · intro i _
      have hi := hc i
      positivity
    · intro i _
      rw [Real.cosh_eq]
      nlinarith [mul_pos (hc i) (Real.exp_pos (-u))]
  have hid : (∏ i : Fin 5, c i / 2 * Real.exp u) =
      (∏ i, c i / 2) * Real.exp (5 * u) := by
    rw [Finset.prod_mul_distrib]
    have he : Real.exp (5 * u) = Real.exp u ^ 5 := by
      simpa using Real.exp_nat_mul u 5
    simp [he]
  rw [hid] at hprod
  have hscaled := mul_le_mul_of_nonneg_left hprod hD.le
  calc
    (D * ∏ i, c i / 2) * Real.exp (5 * u)
        = D * ((∏ i, c i / 2) * Real.exp (5 * u)) := by ring
    _ ≤ D * (∏ i, (1 + c i * Real.cosh u)) := hscaled
    _ ≤ Real.exp (4 * Real.pi * Real.cosh u ^ 2) * Phi u := hbound u hu

/-- At lambda = 4 pi the actual kernel has no representation by a positive
summable infinite budget product, even with a positive scalar. No budget
inequality is needed for this obstruction. -/
theorem no_positive_product_representation_at_four_pi (c : ℕ → ℝ)
    (hc : ∀ n, 0 < c n) (hsum : Summable c) {D : ℝ} (hD : 0 < D) :
    ¬ ∀ u : ℝ, 0 ≤ u → Phi u =
      D * Real.exp (-(4 * Real.pi * Real.cosh u ^ 2)) *
        ∏' n, (1 + c n * Real.cosh u) := by
  intro hrep
  apply no_five_cosh_factors_lower (fun i : Fin 5 => c i) (fun i => hc i) hD
  intro u hu
  have hpartial : (∏ i : Fin 5, (1 + c i * Real.cosh u)) ≤
      ∏' n, (1 + c n * Real.cosh u) := by
    rw [Fin.prod_univ_eq_prod_range
      (fun n : ℕ => 1 + c n * Real.cosh u) 5]
    have hpos : ∀ n, 0 < 1 + c n * Real.cosh u := by
      intro n
      exact add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (le_of_lt (hc n)) (Real.cosh_pos u).le)
    have hlogs : Summable (fun n => Real.log (1 + c n * Real.cosh u)) :=
      Real.summable_log_one_add_of_summable (hsum.mul_right (Real.cosh u))
    have hsumle : (∑ n ∈ Finset.range 5, Real.log (1 + c n * Real.cosh u)) ≤
        ∑' n, Real.log (1 + c n * Real.cosh u) :=
      hlogs.sum_le_tsum (Finset.range 5) (fun n _ => by
        apply Real.log_nonneg
        exact le_add_of_nonneg_right
          (mul_nonneg (le_of_lt (hc n)) (Real.cosh_pos u).le))
    calc
      (∏ n ∈ Finset.range 5, (1 + c n * Real.cosh u)) =
          Real.exp (∑ n ∈ Finset.range 5, Real.log (1 + c n * Real.cosh u)) := by
            rw [Real.exp_sum]
            apply Finset.prod_congr rfl
            intro n hn
            rw [Real.exp_log (hpos n)]
      _ ≤ Real.exp (∑' n, Real.log (1 + c n * Real.cosh u)) :=
        Real.exp_le_exp.mpr hsumle
      _ = ∏' n, (1 + c n * Real.cosh u) :=
        Real.rexp_tsum_eq_tprod hpos hlogs
  have hex : Real.exp (4 * Real.pi * Real.cosh u ^ 2) *
      Real.exp (-(4 * Real.pi * Real.cosh u ^ 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hres : Real.exp (4 * Real.pi * Real.cosh u ^ 2) * Phi u =
      D * ∏' n, (1 + c n * Real.cosh u) := by
    rw [hrep u hu]
    calc
      Real.exp (4 * Real.pi * Real.cosh u ^ 2) *
          (D * Real.exp (-(4 * Real.pi * Real.cosh u ^ 2)) *
            ∏' n, (1 + c n * Real.cosh u))
          = (D * ∏' n, (1 + c n * Real.cosh u)) *
            (Real.exp (4 * Real.pi * Real.cosh u ^ 2) *
              Real.exp (-(4 * Real.pi * Real.cosh u ^ 2))) := by ring
      _ = D * ∏' n, (1 + c n * Real.cosh u) := by rw [hex, mul_one]
  rw [hres]
  exact mul_le_mul_of_nonneg_left hpartial hD.le

end

end RHClose.PhiAsymptoticObstruction
