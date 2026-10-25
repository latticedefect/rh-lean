import RHClose.BudgetMellin
import RHClose.BudgetZeroFree
import RHClose.HadamardStripGeneral
import RHClose.TransformGrowth

/-!
# RHClose.BudgetInitialStrip — de Bruijn's Lemma 3, and his Theorems 26 and 27

**de Bruijn's Lemma 3** (N. G. de Bruijn, *The roots of trigonometric integrals*, Duke Math. J. 17 (1950), p. 219;
the paper omits its proof). For fixed `λ > 0` and degree `n` there is `Δ` such that for every real polynomial `f`
of degree `n` with only negative roots, every zero of `∫ e^{−λcosh²u} f(cosh u) cos(zu) du` has `|Im z| ≤ Δ`.
Here it is proved for the budget class, `Δ = 2A₀(λ/4, n)`, in the `StripApprox` form `BudgetLeastStrip` consumes:

* `B_ne_zero_right` — `B_f(−2is) ≠ 0` for `Re s ≥ A₀(λ/4, m) − m/2`
  (`BudgetMellin.B_eq_sum_J` + `BudgetZeroFree.sum_J_ne_zero`);
* `B_zero_im_le` — every zero of `B_f` has `|Im z| ≤ 2A₀(λ/4, m)` (with evenness `B_neg`);
* `growthB` — `B_f` is an order-one entire function (`TransformGrowth.growth_of_doubleExp` with the kernel bound
  `K_f(u) ≤ A e^{S²/2λ} e^{−(λ/8)e^{2u}}`), real on the real axis (`B_conj`);
* **`initialStripClass`** — `InitialStripClass λ n`, through the Laguerre–Pólya bridge
  `HadamardStripGeneral.stripApprox_of_zeros_in_strip`;
* **`deBruijn_budget_poly_closed`**, **`deBruijn_budget_prod_closed`** — de Bruijn's Theorems 26 and 27 with no
  hypothesis (`BudgetLeastStrip.deBruijn_budget_poly_of_initialStrip`, `deBruijn_budget_prod_of_initialStrip`).

The chain is `GammaHalfStep` (stage A), `BesselGamma` (B), `BudgetMellin` (C), `BudgetQuadratic` and `BudgetZeroFree` (D).
The `sorry`-bearing statements `DeBruijnBudget.deBruijn_budget_poly` / `deBruijn_budget_prod` sit upstream of this
file (`BudgetLeastStrip` imports `DeBruijnBudget`), so they cannot be filled in place; these are their proved forms,
with identical hypotheses and conclusions.
-/

namespace RHClose.BudgetInitialStrip

open Complex Polynomial Finset MeasureTheory
open RHClose.BudgetMellin RHClose.BudgetZeroFree RHClose.BudgetQuadratic RHClose.BesselGamma
open RHClose.BudgetLeastStrip RHClose.BudgetKernel RHClose.DeBruijnBudget RHClose.BudgetNormalization
open RHClose.HadamardGeneral RHClose.HadamardStripGeneral RHClose.DeBruijnGeneral

noncomputable section

/-! ## The zero strip -/

/-- No zeros far out: `B_f(−2is) ≠ 0` for `Re s ≥ A₀(λ/4, m) − m/2`, every `A > 0`, every `c_ν > 0`. -/
theorem B_ne_zero_right {lam : ℝ} (hlam : 0 < lam) {A : ℝ} (hA : 0 < A) {c : ℕ → ℝ}
    (hc : ∀ ν, 0 < c ν) (m : ℕ) {s : ℂ} (hs : A0 (lam / 4) m - m / 2 ≤ s.re) :
    B lam (C A * budgetPolynomial c (range m)) (-2 * I * s) ≠ 0 := by
  rw [B_eq_sum_J hlam]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) ?_
  exact sum_J_ne_zero (a := lam / 4) (by positivity) hc m (ν := s + (m : ℂ) / 2)
    (by simp; linarith)

theorem B_neg (lam : ℝ) (f : ℝ[X]) (z : ℂ) : B lam f (-z) = B lam f z := by
  rw [B_apply, B_apply]
  congr 1; ext u
  rw [neg_mul, Complex.cos_neg]

theorem A0_nonneg {a : ℝ} (ha : 0 ≤ a) (m : ℕ) : 0 ≤ A0 a m := by
  unfold A0
  have h : (0 : ℝ) ≤ 2 ^ m * (64 * (m : ℝ) ^ 2 + 2 * a ^ 2 + 1) := by positivity
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- **The zero strip.** Every zero of `B_f` has `|Im z| ≤ 2 A₀(λ/4, m)`. -/
theorem B_zero_im_le {lam : ℝ} (hlam : 0 < lam) {A : ℝ} (hA : 0 < A) {c : ℕ → ℝ}
    (hc : ∀ ν, 0 < c ν) (m : ℕ) {z : ℂ} (hz : B lam (C A * budgetPolynomial c (range m)) z = 0) :
    |z.im| ≤ 2 * A0 (lam / 4) m := by
  have key : ∀ w : ℂ, B lam (C A * budgetPolynomial c (range m)) w = 0 →
      -w.im < 2 * A0 (lam / 4) m - m := by
    intro w hw
    by_contra hcon
    push_neg at hcon
    have hs : A0 (lam / 4) m - m / 2 ≤ (I * w / 2).re := by simp; linarith
    have h := B_ne_zero_right hlam hA hc m hs
    rw [show -2 * I * (I * w / 2) = -(I * I) * w by ring, I_mul_I, neg_neg, one_mul] at h
    exact h hw
  have h1 := key z hz
  have h2 := key (-z) (by rw [B_neg]; exact hz)
  rw [Complex.neg_im, neg_neg] at h2
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [abs_le]; constructor <;> linarith

/-! ## `B_f` as an order-one entire function -/

theorem natDegree_budgetPolynomial {c : ℕ → ℝ} (hc : ∀ ν, 0 < c ν) (m : ℕ) :
    (budgetPolynomial c (range m)).natDegree = m := by
  induction m with
  | zero => simp [budgetPolynomial]
  | succ m ih =>
    have hne : budgetPolynomial c (range m) ≠ 0 := by
      intro h
      have := congrArg (eval 0) h
      simp [budgetPolynomial_eval] at this
    have hlin : (1 + C (c m) * X : ℝ[X]).natDegree = 1 := by
      rw [show (1 : ℝ[X]) + C (c m) * X = C (c m) * X + C 1 by rw [C_1]; ring,
        natDegree_linear (hc m).ne']
    have hne2 : (1 + C (c m) * X : ℝ[X]) ≠ 0 := by
      intro h; rw [h] at hlin; simp at hlin
    have hsplit : budgetPolynomial c (range (m + 1)) =
        budgetPolynomial c (range m) * (1 + C (c m) * X) := by
      simp [budgetPolynomial, prod_range_succ]
    rw [hsplit, natDegree_mul hne hne2, ih, hlin]

theorem kernel_le_doubleExp {lam : ℝ} (hlam : 0 < lam) {A : ℝ} (hA : 0 < A) {c : ℕ → ℝ}
    (hc : ∀ ν, 0 < c ν) (m : ℕ) (u : ℝ) :
    |kernel lam (C A * budgetPolynomial c (range m)) u| ≤
      A * Real.exp ((∑ ν ∈ range m, c ν) ^ 2 / (2 * lam)) *
        Real.exp (0 * u - lam / 8 * Real.exp (2 * u)) := by
  set S := ∑ ν ∈ range m, c ν with hS
  have hy : 0 ≤ Real.cosh u := (Real.cosh_pos u).le
  have hp := budgetPolynomial_eval_pos c (range m) (fun ν _ => hc ν) hy
  have hb := budgetPolynomial_eval_le_exp c (range m) (fun ν _ => hc ν) hy
  have hk : 0 < kernel lam (C A * budgetPolynomial c (range m)) u := by
    unfold kernel; simp only [eval_mul, eval_C]
    exact mul_pos (Real.exp_pos _) (mul_pos hA hp)
  rw [abs_of_pos hk]
  unfold kernel; simp only [eval_mul, eval_C]
  have hcosh : Real.exp u / 2 ≤ Real.cosh u := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
  have hcosh2 : Real.exp (2 * u) / 4 ≤ Real.cosh u ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hcosh 2
    rw [div_pow, ← Real.exp_nat_mul] at h
    norm_num at h ⊢
    linarith
  have hexp : -lam * Real.cosh u ^ 2 + S * Real.cosh u ≤
      S ^ 2 / (2 * lam) + (0 * u - lam / 8 * Real.exp (2 * u)) := by
    have h1 : S * Real.cosh u ≤ S ^ 2 / (2 * lam) + lam / 2 * Real.cosh u ^ 2 := by
      have h := sq_nonneg (lam * Real.cosh u - S)
      rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hcosh2 hlam.le]
  calc Real.exp (-lam * Real.cosh u ^ 2) * (A * (budgetPolynomial c (range m)).eval (Real.cosh u))
      ≤ Real.exp (-lam * Real.cosh u ^ 2) * (A * Real.exp (S * Real.cosh u)) := by gcongr
    _ = A * Real.exp (-lam * Real.cosh u ^ 2 + S * Real.cosh u) := by rw [Real.exp_add]; ring
    _ ≤ A * Real.exp (S ^ 2 / (2 * lam) + (0 * u - lam / 8 * Real.exp (2 * u))) := by gcongr
    _ = A * Real.exp (S ^ 2 / (2 * lam)) * Real.exp (0 * u - lam / 8 * Real.exp (2 * u)) := by
        rw [Real.exp_add]; ring

theorem B_growth {lam : ℝ} (hlam : 0 < lam) {n : ℕ} {g : ℝ[X]} (hg : Admissible lam n g) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ → ‖B lam g s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖) := by
  obtain ⟨c, m, A, hA, hc, hgeq⟩ := exists_positive_normalization g hg.pos hg.roots
  have hKc : Continuous (kernel lam g) := by unfold kernel; fun_prop
  obtain ⟨C', hC', hgr⟩ := RHClose.TransformGrowth.growth_of_doubleExp hKc
    (C := A * Real.exp ((∑ ν ∈ range m, c ν) ^ 2 / (2 * lam))) (by positivity)
    (by positivity : (0 : ℝ) < lam / 8) le_rfl
    (fun u _ => by rw [hgeq]; exact kernel_le_doubleExp hlam hA hc m u)
  refine ⟨C' + 1, by positivity, fun s hs => ?_⟩
  have hB : B lam g s = 2 * transform (kernel lam g) s :=
    budgetTransform_eq_two_transform g hg.pos hg.roots lam hlam s
  rw [hB, norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hls : Real.log 2 ≤ Real.log ‖s‖ := Real.log_le_log (by norm_num) hs
  have hX : Real.log 2 ≤ ‖s‖ * Real.log ‖s‖ := by nlinarith
  calc 2 * ‖transform (kernel lam g) s‖ ≤ 2 * Real.exp (C' * ‖s‖ * Real.log ‖s‖) := by
        gcongr; exact hgr s hs
    _ = Real.exp (Real.log 2 + C' * ‖s‖ * Real.log ‖s‖) := by
        rw [Real.exp_add, Real.exp_log two_pos]
    _ ≤ Real.exp ((C' + 1) * ‖s‖ * Real.log ‖s‖) := Real.exp_le_exp.mpr (by nlinarith)

/-- The budget transform of an admissible polynomial, as an order-one entire function. -/
def growthB {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (g : ℝ[X]) (hg : Admissible lam n g) :
    GrowthEntire where
  F := B lam g
  differentiable := B_differentiable hlam hg
  ne_zero := by
    intro h
    have := budgetTransform_zero_re_pos g hg.pos hg.roots lam hlam
    rw [show budgetTransform lam (fun u => g.eval (Real.cosh u)) 0 = B lam g 0 from rfl, h] at this
    simp at this
  growth := B_growth hlam hg

theorem B_conj (lam : ℝ) (g : ℝ[X]) (s : ℂ) :
    B lam g ((starRingEnd ℂ) s) = (starRingEnd ℂ) (B lam g s) := by
  rw [B_apply, B_apply, ← integral_conj]
  congr 1
  funext u
  rw [map_mul, Complex.conj_ofReal, ← Complex.cos_conj, map_mul, Complex.conj_ofReal]

/-! ## Lemma 3 -/

/-- **de Bruijn's Lemma 3** (the uniform initial strip), for the budget class. For every `λ > 0`
and degree `n`, the transforms of all admissible polynomials of degree `n` lie in `StripApprox Δ`
with `Δ = 2 A₀(λ/4, n)`. -/
theorem initialStripClass {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : InitialStripClass lam n := by
  refine ⟨2 * A0 (lam / 4) n, fun g hg => ?_⟩
  obtain ⟨c, m, A, hA, hc, hgeq⟩ := exists_positive_normalization g hg.pos hg.roots
  have hm : m = n := by
    rw [← hg.degree, hgeq, natDegree_C_mul hA.ne', natDegree_budgetPolynomial hc]
  subst hm
  have hΔ : 0 ≤ 2 * A0 (lam / 4) m := by
    have := A0_nonneg (by positivity : (0 : ℝ) ≤ lam / 4) m; linarith
  exact stripApprox_of_zeros_in_strip (E := growthB hlam g hg) (fun s => B_conj lam g s) hΔ
    (fun u hu => by
      change B lam g u = 0 at hu
      rw [hgeq] at hu
      exact B_zero_im_le hlam hA hc m hu)

/-! ## de Bruijn's Theorems 26 and 27 -/

/-- **de Bruijn's Theorem 26.** A real polynomial `f` with only negative roots, `f(1) > 0`, and
`f'(1)/f(1) ≤ 2λ`: `∫ e^{−λ cosh²u} f(cosh u) cos(zu) du` has only real zeros. -/
theorem deBruijn_budget_poly_closed (f : ℝ[X]) (hf0 : 0 < f.eval 1)
    (hroots : ∀ x : ℂ, aeval x f = 0 → x.im = 0 ∧ x.re < 0) (lam : ℝ) (hlam : 0 < lam)
    (hbudget : (derivative f).eval 1 / f.eval 1 ≤ 2 * lam) :
    ∀ z : ℂ, budgetTransform lam (fun u => f.eval (Real.cosh u)) z = 0 → z.im = 0 :=
  deBruijn_budget_poly_of_initialStrip hlam f hf0 hroots hbudget (initialStripClass hlam _)

/-- **de Bruijn's Theorem 27.** `c_ν > 0`, `Σ c_ν < ∞`, `Σ c_ν/(1 + c_ν) ≤ 2λ`:
`∫ e^{−λ cosh²u} ∏(1 + c_ν cosh u) cos(zu) du` has only real zeros. -/
theorem deBruijn_budget_prod_closed (c : ℕ → ℝ) (hc : ∀ ν, 0 < c ν) (hsum : Summable c) (lam : ℝ)
    (hlam : 0 < lam) (hbudget : ∑' ν, c ν / (1 + c ν) ≤ 2 * lam) :
    ∀ z : ℂ, budgetTransform lam (fun u => ∏' ν, (1 + c ν * Real.cosh u)) z = 0 → z.im = 0 :=
  deBruijn_budget_prod_of_initialStrip (fun _ hl n => initialStripClass hl n) c hc hsum lam hlam
    hbudget

end

end RHClose.BudgetInitialStrip
