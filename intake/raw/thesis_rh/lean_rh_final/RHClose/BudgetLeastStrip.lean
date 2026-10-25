import RHClose.PhaseDoor
import RHClose.BudgetDifferential
import RHClose.BudgetNormalization
import RHClose.BudgetTransformLimit
import RiemannHypothesis.HurwitzZeros

/-!
# RHClose.BudgetLeastStrip — de Bruijn's Theorems 26 and 27 from Lemma 3

de Bruijn, *The roots of trigonometric integrals*, Duke Math. J. 17 (1950), printed pp. 219–220
(`Refs/papers/debruijn1950.pdf`, PDF pp. 24–25, read 2026-09-23). His proof of Theorem 26 takes the
least common strip `Δ₀(λ, n)` of the admissible class and shows a positive minimum shrinks. Here the
shrink is iterated instead, so no infimum is attained:

* `four_z_B` — the operator identity: with `(X − a) g = 2λ X f − f'`, the `cosh`-shift
  `S(w) = B_g(w+i) + B_g(w−i) − 2a B_g(w)` followed by the phase step `i S(z+i) − i S(z−i)` is
  exactly `4 z B_f(z)` (integration by parts `BudgetDifferential.budgetTransform_reduction_ibp_of_integrable`,
  all three integrability hypotheses discharged here from `BudgetKernel.budget_integrable`).
* `step_four` — `PhaseDoor.stripApprox_coshShift` (spends `1/2`) then `PhaseDoor.stripApprox_sinhShift`
  (spends `1`): squared strip `D ≥ 3/2` goes to `D − 3/2` for `4 z B_f`.
* `stripApprox_div_z` — the zero at the origin is divided out inside `StripApprox`: each approximant is
  divided by the real quadratic through its root nearest `0` (`exists_quadratic_dvd`), with Hurwitz
  (`HurwitzZeros.zero_in_closedBall_eventually`) for the root and maximum modulus on a circle for the limit.
* `iterate_strip` — after `k` steps the squared strip is `max (D₀ − 3k/2) 0`.
* `deBruijn_budget_poly_of_initialStrip` — **Theorem 26**, from `InitialStripClass` (Lemma 3 in class form).
* `deBruijn_budget_prod_of_initialStrip` — **Theorem 27**, via `BudgetTransformLimit.deBruijn_budget_prod_of_poly`.

The one input is `InitialStripClass λ n`: some uniform strip for the admissible class of degree `n`.
De Bruijn omits its proof (p. 219); `BUDGET-INITIAL-STRIP.md` records the proposed Gamma-asymptotic route.

Corpus (rebuild rule): the reduction stands on `BudgetNormalization.exists_budget_reduction_general`,
`BudgetDifferential`, `PhaseDoor`, `StripApproxAlgebra`, `BudgetTransformLimit`, and
`RiemannHypothesis/HurwitzZeros.lean`; Mathlib supplies `modByMonic`, `Complex.norm_le_of_forall_mem_frontier_norm_le`
and `monicity!`. Searched (2026-09-23, five trees): `least strip`, `divByMonic` with `StripApprox`,
`div_z`, `origin` in `RHClose`, `RiemannHypothesis`, `ClassicalRH`, `PrimeNumberTheoremAnd`, SpherePacking:
no division lemma for the strip class existed.
-/

namespace RHClose.BudgetLeastStrip

open Polynomial MeasureTheory Complex Filter Topology
open RHClose.DeBruijnBudget RHClose.BudgetKernel RHClose.BudgetDifferential
open RHClose.WaveDoor RHClose.StripApproxAlgebra RHClose.PhaseDoor

noncomputable section

/-- The budget transform of a polynomial, as a function of `z`. -/
abbrev B (lam : ℝ) (f : ℝ[X]) : ℂ → ℂ := budgetTransform lam (fun u => f.eval (Real.cosh u))

theorem B_apply (lam : ℝ) (f : ℝ[X]) (z : ℂ) :
    B lam f z = ∫ u : ℝ, (kernel lam f u : ℂ) * Complex.cos (z * u) := rfl

theorem cos_mul_cosh (w : ℂ) (u : ℝ) :
    Complex.cos (w * u) * (Real.cosh u : ℂ) =
      (Complex.cos ((w + I) * u) + Complex.cos ((w - I) * u)) / 2 := by
  have h1 : (w + I) * u = w * u + (u : ℂ) * I := by ring
  have h2 : (w - I) * u = w * u - (u : ℂ) * I := by ring
  rw [h1, h2, Complex.cos_add, Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I]
  push_cast
  ring

theorem cos_shift_sub (w : ℂ) (u : ℝ) :
    I * Complex.cos ((w + I) * u) - I * Complex.cos ((w - I) * u) =
      2 * (Real.sinh u : ℂ) * Complex.sin (w * u) := by
  have h1 : (w + I) * u = w * u + (u : ℂ) * I := by ring
  have h2 : (w - I) * u = w * u - (u : ℂ) * I := by ring
  rw [h1, h2, Complex.cos_add, Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem norm_sin_le (w : ℂ) : ‖Complex.sin w‖ ≤ ‖Complex.cos ((w.im : ℂ) * I)‖ := by
  rw [Complex.cos_mul_I, ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos _)]
  have hs : Complex.sin w = (Complex.exp (-w * I) - Complex.exp (w * I)) * I / 2 := by
    rw [Complex.sin]
  rw [hs, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have h1 : ‖Complex.exp (-w * I)‖ = Real.exp w.im := by
    rw [Complex.norm_exp]; congr 1; simp
  have h2 : ‖Complex.exp (w * I)‖ = Real.exp (-w.im) := by
    rw [Complex.norm_exp]; congr 1; simp
  calc ‖Complex.exp (-w * I) - Complex.exp (w * I)‖ / 2
      ≤ (‖Complex.exp (-w * I)‖ + ‖Complex.exp (w * I)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ = Real.cosh w.im := by rw [h1, h2, Real.cosh_eq]

section Integrability

variable {lam : ℝ} (hlam : 0 < lam) {f : ℝ[X]} (hf1 : 0 < f.eval 1)
  (hroots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re < 0)
include hlam hf1 hroots

theorem int_cos (w : ℂ) :
    Integrable (fun u : ℝ => (kernel lam f u : ℂ) * Complex.cos (w * u)) :=
  budget_integrable f hf1 hroots lam hlam w

theorem kernel_continuous : Continuous (kernel lam f) :=
  (kernel_superGaussian f hf1 hroots lam hlam).cont

theorem int_cosh_cos (w : ℂ) :
    Integrable (fun u : ℝ => (kernel lam f u : ℂ) * (Real.cosh u : ℂ) * Complex.cos (w * u)) := by
  have h := ((int_cos hlam hf1 hroots (w + I)).add (int_cos hlam hf1 hroots (w - I))).div_const 2
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp only [Pi.add_apply]
  rw [mul_assoc, mul_comm (Real.cosh u : ℂ), cos_mul_cosh]
  ring

theorem int_shift_cos (a : ℝ) (w : ℂ) :
    Integrable (fun u : ℝ =>
      (((kernel lam f u * (Real.cosh u - a)) : ℝ) : ℂ) * Complex.cos (w * u)) := by
  have h := (int_cosh_cos hlam hf1 hroots w).sub ((int_cos hlam hf1 hroots w).const_mul (a : ℂ))
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp only [Pi.sub_apply]
  push_cast
  ring

theorem int_sin (z : ℂ) :
    Integrable (fun u : ℝ => (kernel lam f u : ℂ) * Complex.sin (z * u)) := by
  have hdom := (int_cos hlam hf1 hroots ((z.im : ℂ) * I)).norm
  refine hdom.mono' ?_ (Eventually.of_forall fun u => ?_)
  · exact ((Complex.continuous_ofReal.comp (kernel_continuous hlam hf1 hroots)).mul
      (Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  · rw [norm_mul, norm_mul]
    gcongr
    have := norm_sin_le (z * u)
    have him : (z * (u : ℂ)).im = z.im * u := by simp
    rw [him] at this
    convert this using 3
    push_cast
    ring

end Integrability

/-- The `cosh`-shift combination of transforms is twice the transform of the shifted kernel. -/
theorem coshShift_eq {lam : ℝ} (hlam : 0 < lam) {g : ℝ[X]} (hg1 : 0 < g.eval 1)
    (hgroots : ∀ z : ℂ, aeval z g = 0 → z.im = 0 ∧ z.re < 0) (a : ℝ) (w : ℂ) :
    B lam g (w + I) + B lam g (w - I) + 2 * ((-a : ℝ) : ℂ) * B lam g w =
      2 * ∫ u : ℝ, (((kernel lam g u * (Real.cosh u - a)) : ℝ) : ℂ) * Complex.cos (w * u) := by
  have h1 : Integrable (fun u : ℝ => (kernel lam g u : ℂ) * Complex.cos ((w + I) * u)) :=
    int_cos hlam hg1 hgroots _
  have h2 : Integrable (fun u : ℝ => (kernel lam g u : ℂ) * Complex.cos ((w - I) * u)) :=
    int_cos hlam hg1 hgroots _
  have h3 : Integrable (fun u : ℝ =>
      2 * ((-a : ℝ) : ℂ) * ((kernel lam g u : ℂ) * Complex.cos (w * u))) :=
    (int_cos hlam hg1 hgroots _).const_mul _
  have h12 : Integrable (fun u : ℝ => (kernel lam g u : ℂ) * Complex.cos ((w + I) * u) +
      (kernel lam g u : ℂ) * Complex.cos ((w - I) * u)) := h1.add h2
  rw [B_apply, B_apply, B_apply, ← integral_add h1 h2, ← integral_const_mul,
    ← integral_add h12 h3, ← integral_const_mul]
  congr 1
  funext u
  have h := cos_mul_cosh w u
  push_cast at h ⊢
  linear_combination (-(2 : ℂ) * (kernel lam g u : ℂ)) * h

/-- The phase step on the shifted kernel gives the sine transform with the `sinh` factor. -/
theorem sinhShift_eq {lam : ℝ} (hlam : 0 < lam) {g : ℝ[X]} (hg1 : 0 < g.eval 1)
    (hgroots : ∀ z : ℂ, aeval z g = 0 → z.im = 0 ∧ z.re < 0) (a : ℝ) (z : ℂ) :
    let C1 : ℂ → ℂ := fun w =>
      ∫ u : ℝ, (((kernel lam g u * (Real.cosh u - a)) : ℝ) : ℂ) * Complex.cos (w * u)
    I * C1 (z + I) - I * C1 (z - I) =
      2 * ∫ u : ℝ, ((((Real.cosh u - a) * Real.sinh u * kernel lam g u) : ℝ) : ℂ) *
        Complex.sin (z * u) := by
  intro C1
  simp only [C1]
  have hA : Integrable (fun u : ℝ => I * ((((kernel lam g u * (Real.cosh u - a)) : ℝ) : ℂ) *
      Complex.cos ((z + I) * u))) := (int_shift_cos hlam hg1 hgroots a _).const_mul _
  have hB : Integrable (fun u : ℝ => I * ((((kernel lam g u * (Real.cosh u - a)) : ℝ) : ℂ) *
      Complex.cos ((z - I) * u))) := (int_shift_cos hlam hg1 hgroots a _).const_mul _
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hA hB, ← integral_const_mul]
  congr 1
  funext u
  have h := cos_shift_sub z u
  push_cast at h ⊢
  linear_combination ((kernel lam g u : ℂ) * (Complex.cosh (u : ℂ) - a)) * h

theorem int_rhs {lam : ℝ} (hlam : 0 < lam) {g : ℝ[X]} (hg1 : 0 < g.eval 1)
    (hgroots : ∀ z : ℂ, aeval z g = 0 → z.im = 0 ∧ z.re < 0) (a : ℝ) (z : ℂ) :
    Integrable (fun u : ℝ => ((((Real.cosh u - a) * Real.sinh u * kernel lam g u) : ℝ) : ℂ) *
      Complex.sin (z * u)) := by
  have hA : Integrable (fun u : ℝ => I * ((((kernel lam g u * (Real.cosh u - a)) : ℝ) : ℂ) *
      Complex.cos ((z + I) * u))) := (int_shift_cos hlam hg1 hgroots a _).const_mul _
  have hB : Integrable (fun u : ℝ => I * ((((kernel lam g u * (Real.cosh u - a)) : ℝ) : ℂ) *
      Complex.cos ((z - I) * u))) := (int_shift_cos hlam hg1 hgroots a _).const_mul _
  have h := (hA.sub hB).div_const 2
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp only [Pi.sub_apply]
  have hc := cos_shift_sub z u
  push_cast at hc ⊢
  linear_combination ((kernel lam g u : ℂ) * (Complex.cosh (u : ℂ) - a)) * hc / 2

/-- **The operator identity.** The `cosh`-shift followed by the `sinh`-phase step on `B g` is
`4 z B f`, when `(X − a) g = 2λ X f − f'`. -/
theorem four_z_B {lam : ℝ} (hlam : 0 < lam) {f g : ℝ[X]} (hf1 : 0 < f.eval 1)
    (hfroots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re < 0) (hg1 : 0 < g.eval 1)
    (hgroots : ∀ z : ℂ, aeval z g = 0 → z.im = 0 ∧ z.re < 0) (a : ℝ)
    (hfactor : (X - C a) * g = C (2 * lam) * X * f - derivative f) (z : ℂ) :
    I * (B lam g (z + ((1 : ℝ) : ℂ) * I + ((1 : ℝ) : ℂ) * I) +
          B lam g (z + ((1 : ℝ) : ℂ) * I - ((1 : ℝ) : ℂ) * I) +
          2 * ((-a : ℝ) : ℂ) * B lam g (z + ((1 : ℝ) : ℂ) * I)) -
      I * (B lam g (z - ((1 : ℝ) : ℂ) * I + ((1 : ℝ) : ℂ) * I) +
          B lam g (z - ((1 : ℝ) : ℂ) * I - ((1 : ℝ) : ℂ) * I) +
          2 * ((-a : ℝ) : ℂ) * B lam g (z - ((1 : ℝ) : ℂ) * I)) =
      4 * (z * B lam f z) := by
  simp only [Complex.ofReal_one, one_mul]
  rw [coshShift_eq hlam hg1 hgroots a (z + I), coshShift_eq hlam hg1 hgroots a (z - I)]
  have hs := sinhShift_eq hlam hg1 hgroots a z
  simp only at hs
  rw [budgetTransform_reduction_ibp_of_integrable lam a f g hfactor z (int_cos hlam hf1 hfroots z)
    (int_sin hlam hf1 hfroots z) (int_rhs hlam hg1 hgroots a z)]
  linear_combination 2 * hs

/-- The admissible class of Theorem 26 at degree `n`. -/
structure Admissible (lam : ℝ) (n : ℕ) (f : ℝ[X]) : Prop where
  pos : 0 < f.eval 1
  roots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re < 0
  budget : (derivative f).eval 1 / f.eval 1 ≤ 2 * lam
  degree : f.natDegree = n

theorem B_differentiable {lam : ℝ} (hlam : 0 < lam) {n : ℕ} {f : ℝ[X]} (hf : Admissible lam n f) :
    Differentiable ℂ (B lam f) :=
  budgetTransform_differentiable f hf.pos hf.roots lam hlam

/-- **One least-strip step.** If every admissible transform of degree `n` lies in the class with
squared strip `D ≥ 3/2`, then every `4 z B f` lies in the class with squared strip `D − 3/2`. -/
theorem step_four {lam : ℝ} (hlam : 0 < lam) {n : ℕ} {D : ℝ} (hD : 3 / 2 ≤ D)
    (h : ∀ g, Admissible lam n g → StripApprox (Real.sqrt D) (B lam g))
    {f : ℝ[X]} (hf : Admissible lam n f) :
    StripApprox (Real.sqrt (D - 3 / 2)) (fun z => 4 * (z * B lam f z)) := by
  obtain ⟨a, ha, g, hfactor, hdeg, hpos, hreal, _hlog, hbound⟩ :=
    RHClose.BudgetNormalization.exists_budget_reduction_general f hf.pos hf.roots lam hlam hf.budget
  have hg : Admissible lam n g := ⟨hpos 1 zero_le_one, hreal, hbound, hdeg.trans hf.degree⟩
  have hBg := h g hg
  have hdg := B_differentiable hlam hg
  have hc : |(-a)| ≤ 1 := by rw [abs_neg, abs_of_nonneg ha.1]; exact ha.2
  have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt (by linarith)
  have h1 := stripApprox_coshShift (-a) hc (a := 1) one_pos
    (by rw [hsqD]; linarith) hdg hBg
  have hD1 : Real.sqrt (Real.sqrt D ^ 2 - (1 : ℝ) ^ 2 / 2) = Real.sqrt (D - 1 / 2) := by
    rw [hsqD]; norm_num
  rw [hD1] at h1
  have hSd : Differentiable ℂ (fun z => B lam g (z + ((1 : ℝ) : ℂ) * I) +
      B lam g (z - ((1 : ℝ) : ℂ) * I) + 2 * ((-a : ℝ) : ℂ) * B lam g z) :=
    ((hdg.comp (differentiable_id.add_const _)).add (hdg.comp (differentiable_id.sub_const _))).add
      (hdg.const_mul _)
  have hle : (1 : ℝ) ≤ Real.sqrt (D - 1 / 2) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 := stripApprox_sinhShift (a := 1) one_pos hle hSd h1
  have hD2 : Real.sqrt (Real.sqrt (D - 1 / 2) ^ 2 - (1 : ℝ) ^ 2) = Real.sqrt (D - 3 / 2) := by
    rw [Real.sq_sqrt (by linarith)]; congr 1; ring
  rw [hD2] at h2
  convert h2 using 1
  funext z
  exact (four_z_B hlam hf.pos hf.roots hg.pos hg.roots a hfactor z).symm

/-! ## Dividing out the origin -/


theorem quad_monic (b c : ℝ) : (X ^ 2 - C b * X + C c : ℝ[X]).Monic := by
  monicity!

theorem quad_natDegree (b c : ℝ) : (X ^ 2 - C b * X + C c : ℝ[X]).natDegree = 2 := by
  compute_degree!

theorem aeval_quad (b c : ℝ) (z : ℂ) :
    aeval z (X ^ 2 - C b * X + C c : ℝ[X]) = z ^ 2 - (b : ℂ) * z + (c : ℂ) := by
  simp [aeval_C, Complex.coe_algebraMap]

/-- A root `w` of a real polynomial gives a monic real quadratic dividing `X * p`, whose
coefficients are controlled by `‖w‖`: roots `{0, w}` if `w` is real, `{w, w̄}` otherwise. -/
theorem exists_quadratic_dvd {p : ℝ[X]} {w : ℂ} (hw : aeval w p = 0) :
    ∃ b c : ℝ, |b| ≤ 2 * ‖w‖ ∧ |c| ≤ ‖w‖ ^ 2 ∧ (X ^ 2 - C b * X + C c) ∣ X * p := by
  have hre := Complex.abs_re_le_norm w
  by_cases him : w.im = 0
  · have hw' : w = algebraMap ℝ ℂ w.re := Complex.ext (by simp) (by simp [him])
    have h1 : algebraMap ℝ ℂ (p.eval w.re) = 0 := by
      rw [← Polynomial.eval₂_at_apply, ← aeval_def, ← hw']; exact hw
    have hroot : p.IsRoot w.re := by
      simpa [Polynomial.IsRoot] using h1
    refine ⟨w.re, 0, by nlinarith [norm_nonneg w], by simp, ?_⟩
    have hd : X - C w.re ∣ p := dvd_iff_isRoot.mpr hroot
    have : (X ^ 2 - C w.re * X + C 0 : ℝ[X]) = X * (X - C w.re) := by simp; ring
    rw [this]; exact mul_dvd_mul_left X hd
  · set q : ℝ[X] := X ^ 2 - C (2 * w.re) * X + C (w.re ^ 2 + w.im ^ 2) with hqdef
    have hmon : q.Monic := quad_monic _ _
    have hq1 : q ≠ 1 := by
      intro h; have := quad_natDegree (2 * w.re) (w.re ^ 2 + w.im ^ 2)
      rw [← hqdef, h, natDegree_one] at this; norm_num at this
    have hrdeg : (p %ₘ q).natDegree ≤ 1 := by
      have := natDegree_modByMonic_lt p hmon hq1
      rw [quad_natDegree] at this; omega
    have hqw : aeval w q = 0 := by
      rw [hqdef, aeval_quad]; push_cast
      apply Complex.ext <;> simp [sq] <;> ring
    have hrw : aeval w (p %ₘ q) = 0 := by
      have h := congrArg (aeval w) (modByMonic_add_div p hmon)
      rw [map_add, map_mul, hqw, zero_mul, add_zero, hw] at h
      exact h
    have hr0 : p %ₘ q = 0 := by
      rw [eq_X_add_C_of_natDegree_le_one hrdeg] at hrw ⊢
      simp only [map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap] at hrw
      have him' := congrArg Complex.im hrw
      have hre' := congrArg Complex.re hrw
      simp at him' hre'
      have h1 : (p %ₘ q).coeff 1 = 0 := by
        rcases him' with h | h
        · exact h
        · exact absurd h him
      rw [h1] at hre'
      simp at hre'
      rw [h1, hre']; simp
    refine ⟨2 * w.re, w.re ^ 2 + w.im ^ 2, ?_, ?_, ?_⟩
    · rw [abs_mul, abs_two]; linarith
    · have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hn, abs_of_nonneg (by positivity)]
    · exact ((modByMonic_eq_zero_iff_dvd hmon).mp hr0).mul_left X

theorem aeval_differentiable (q : ℝ[X]) : Differentiable ℂ (fun z : ℂ => aeval z q) := by
  have heq : (fun z : ℂ => aeval z q) = fun z => (q.map (algebraMap ℝ ℂ)).eval z := by
    funext z
    rw [Polynomial.aeval_def, Polynomial.eval_map]
  rw [heq]
  exact (q.map (algebraMap ℝ ℂ)).differentiable

/-- **Dividing out the zero at the origin inside the strip class.** If `z ↦ z·F z` is a locally
uniform limit of real polynomials with roots in `|Im| ≤ Δ`, and `F 0 ≠ 0`, so is `F`. Each
approximant is divided by the real quadratic through its root nearest the origin; the maximum
modulus principle on a circle gives the convergence. -/
theorem stripApprox_div_z {Δ : ℝ} (hΔ : 0 ≤ Δ) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF0 : F 0 ≠ 0) (h : RHClose.WaveDoor.StripApprox Δ (fun z => z * F z)) :
    RHClose.WaveDoor.StripApprox Δ F := by
  classical
  obtain ⟨p, hroots, hconv⟩ := h
  have hpk : ∀ k, p k ≠ 0 := by
    intro k hpk0
    have hzero : aeval (((Δ + 1 : ℝ) : ℂ) * I) (p k) = 0 := by rw [hpk0]; simp
    have hbound := hroots k _ hzero
    have him : (((Δ + 1 : ℝ) : ℂ) * I).im = Δ + 1 := by simp [Complex.mul_im]
    rw [him, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Δ + 1)] at hbound
    linarith
  set G : ℂ → ℂ := fun z => z * F z with hGdef
  have hG : Differentiable ℂ G := differentiable_id.mul hF
  have hGz : G 0 = 0 := by simp [G]
  have hG0 : G ≠ 0 := by
    intro hG0
    have hd : HasDerivAt G (F 0) 0 := by
      have := (hasDerivAt_id (0 : ℂ)).mul (hF 0).hasDerivAt
      simpa [G] using this
    rw [hG0] at hd
    exact hF0 (hd.unique (hasDerivAt_const (0 : ℂ) (0 : ℂ)))
  obtain ⟨r₀, hr₀, hnz⟩ := RiemannHypothesis.HurwitzZeros.isolatedZero_radius hG hG0 hGz
  have hfk : ∀ k, Differentiable ℂ (fun z => aeval z (p k)) := fun k => aeval_differentiable (p k)
  have hnear : ∀ ε > 0, ∀ᶠ k in atTop, ∃ v : ℂ, ‖v‖ ≤ ε ∧ aeval v (p k) = 0 := by
    intro ε hε
    have hr : 0 < min ε (r₀ / 2) := lt_min hε (half_pos hr₀)
    have hrr : min ε (r₀ / 2) < r₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀)
    filter_upwards [RiemannHypothesis.HurwitzZeros.zero_in_closedBall_eventually hfk hG hconv hr hrr
      hGz hnz] with k hk
    obtain ⟨v, hv, hv0⟩ := hk
    refine ⟨v, ?_, hv0⟩
    rw [dist_zero_right] at hv
    exact hv.trans (min_le_left _ _)
  have hfin : ∀ k, {v : ℂ | aeval v (p k) = 0}.Finite := by
    intro k
    have hmap : (p k).map (algebraMap ℝ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr (hpk k)
    refine (Polynomial.finite_setOf_isRoot hmap).subset ?_
    intro v hv
    simpa [IsRoot, eval_map, aeval_def] using hv
  let S : ℕ → Set ℂ := fun k => {v : ℂ | aeval v (p k) = 0}
  have hmin : ∀ k, (S k).Nonempty → ∃ w ∈ S k, ∀ v ∈ S k, ‖w‖ ≤ ‖v‖ :=
    fun k hne => Set.exists_min_image (S k) (fun v => ‖v‖) (hfin k) hne
  choose! w hwS hwmin using hmin
  have hwlim : ∀ ε > 0, ∀ᶠ k in atTop, (S k).Nonempty ∧ ‖w k‖ ≤ ε := by
    intro ε hε
    filter_upwards [hnear ε hε] with k hk
    obtain ⟨v, hvε, hv⟩ := hk
    exact ⟨⟨v, hv⟩, (hwmin k ⟨v, hv⟩ v hv).trans hvε⟩
  have hquad : ∀ k, ∃ b c : ℝ, (S k).Nonempty →
      (|b| ≤ 2 * ‖w k‖ ∧ |c| ≤ ‖w k‖ ^ 2 ∧ (X ^ 2 - C b * X + C c) ∣ X * p k) := by
    intro k
    by_cases hne : (S k).Nonempty
    · obtain ⟨b, c, h1, h2, h3⟩ := exists_quadratic_dvd (hwS k hne)
      exact ⟨b, c, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, 0, fun h => absurd h hne⟩
  choose b c hbc using hquad
  let d : ℕ → ℝ[X] := fun k => X ^ 2 - C (b k) * X + C (c k)
  let q : ℕ → ℝ[X] := fun k => if (S k).Nonempty then (X * p k) /ₘ d k else 1
  have hmul : ∀ k, (S k).Nonempty → d k * q k = X * p k := by
    intro k hne
    have hqk : q k = (X * p k) /ₘ d k := if_pos hne
    obtain ⟨_, _, hdvd⟩ := hbc k hne
    have := modByMonic_add_div (X * p k) (quad_monic (b k) (c k))
    rw [(modByMonic_eq_zero_iff_dvd (quad_monic _ _)).mpr hdvd, zero_add] at this
    rw [hqk]
    exact this
  refine ⟨q, ?_, ?_⟩
  · intro k z hz
    by_cases hne : (S k).Nonempty
    · have h2 := congrArg (aeval z) (hmul k hne)
      rw [map_mul, hz, mul_zero, map_mul, aeval_X] at h2
      rcases mul_eq_zero.mp h2.symm with h0 | h0
      · rw [h0]; simpa using hΔ
      · exact hroots k z h0
    · have hqk : q k = 1 := if_neg hne
      rw [hqk, map_one] at hz
      exact absurd hz one_ne_zero
  · rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    set R : ℝ := max R₀ 1 with hRdef
    have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hKR : K ⊆ Metric.closedBall 0 R :=
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    refine TendstoUniformlyOn.mono ?_ hKR
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      hF.continuous.continuousOn
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self hR.le))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set η : ℝ := ε * R / 16 with hηdef
    have hη : 0 < η := by positivity
    set δ : ℝ := min 1 (min (R / 4) (ε * R ^ 2 / (16 * (2 * R + 1) * (M + 1)))) with hδdef
    have hδ : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδR : δ ≤ R / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ3 : δ ≤ ε * R ^ 2 / (16 * (2 * R + 1) * (M + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hunif := tendstoLocallyUniformly_iff_forall_isCompact.mp hconv _
      (isCompact_closedBall (0 : ℂ) R)
    have hpG := Metric.tendstoUniformlyOn_iff.mp hunif η hη
    filter_upwards [hpG, hwlim δ hδ] with k hk hwk
    obtain ⟨hne, hwk⟩ := hwk
    obtain ⟨hb, hc, _⟩ := hbc k hne
    have hid : ∀ z : ℂ, aeval z (d k) * aeval z (q k) = z * aeval z (p k) := by
      intro z
      have h2 := congrArg (aeval z) (hmul k hne)
      rw [map_mul, map_mul, aeval_X] at h2
      exact h2
    have hsphere : ∀ z ∈ frontier (Metric.ball (0 : ℂ) R), ‖F z - aeval z (q k)‖ ≤ ε / 2 := by
      rw [frontier_ball (0 : ℂ) hR.ne']
      intro z hz
      have hzR : ‖z‖ = R := by simpa using hz
      have hzball : z ∈ Metric.closedBall (0 : ℂ) R := Metric.sphere_subset_closedBall hz
      have hpz : ‖G z - aeval z (p k)‖ < η := by
        have := hk z hzball
        rwa [dist_eq_norm] at this
      have hFz := hM z hzball
      have hb' : |b k| ≤ 2 * δ := hb.trans (by linarith)
      have hc' : |c k| ≤ δ ^ 2 := hc.trans (pow_le_pow_left₀ (norm_nonneg _) hwk 2)
      have hdz : aeval z (d k) = z ^ 2 - (b k : ℂ) * z + (c k : ℂ) := aeval_quad _ _ z
      set e : ℂ := (b k : ℂ) * z - (c k : ℂ) with hedef
      have he : ‖e‖ ≤ 2 * δ * R + δ ^ 2 := by
        calc ‖e‖ ≤ ‖(b k : ℂ) * z‖ + ‖(c k : ℂ)‖ := norm_sub_le _ _
          _ = |b k| * R + |c k| := by
              rw [norm_mul, hzR, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs]
          _ ≤ 2 * δ * R + δ ^ 2 := by gcongr
      have hdlow : R ^ 2 / 4 ≤ ‖aeval z (d k)‖ := by
        have hde : aeval z (d k) = z ^ 2 - e := by rw [hdz, hedef]; ring
        rw [hde]
        have h1 : ‖z ^ 2‖ = R ^ 2 := by rw [norm_pow, hzR]
        have h2 := norm_sub_norm_le (z ^ 2) e
        rw [h1] at h2
        nlinarith [he, hδR, hδ, hR]
      have hkey : aeval z (d k) * (F z - aeval z (q k)) = z * (G z - aeval z (p k)) - e * F z := by
        rw [mul_sub, hid, hdz, hedef]
        simp only [G]
        ring
      have hnum : ‖z * (G z - aeval z (p k)) - e * F z‖ ≤ R * η + (2 * δ * R + δ ^ 2) * M := by
        calc ‖z * (G z - aeval z (p k)) - e * F z‖
            ≤ ‖z * (G z - aeval z (p k))‖ + ‖e * F z‖ := norm_sub_le _ _
          _ = R * ‖G z - aeval z (p k)‖ + ‖e‖ * ‖F z‖ := by rw [norm_mul, norm_mul, hzR]
          _ ≤ R * η + (2 * δ * R + δ ^ 2) * M := by
              gcongr
      have hA : (2 * δ * R + δ ^ 2) * M ≤ ε * R ^ 2 / 16 := by
        have h1 : 2 * δ * R + δ ^ 2 ≤ δ * (2 * R + 1) := by nlinarith
        have h2 : δ * (2 * R + 1) * M ≤ ε * R ^ 2 / (16 * (2 * R + 1) * (M + 1)) * (2 * R + 1) * M := by
          gcongr
        have h3 : ε * R ^ 2 / (16 * (2 * R + 1) * (M + 1)) * (2 * R + 1) * M ≤ ε * R ^ 2 / 16 := by
          have hpos : 0 < 16 * (2 * R + 1) * (M + 1) := by positivity
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num)]
          have : 0 ≤ ε * R ^ 2 * (2 * R + 1) := by positivity
          nlinarith
        calc (2 * δ * R + δ ^ 2) * M ≤ δ * (2 * R + 1) * M := by gcongr
          _ ≤ _ := h2
          _ ≤ _ := h3
      have hdpos : 0 < ‖aeval z (d k)‖ := lt_of_lt_of_le (by positivity) hdlow
      have heq : ‖F z - aeval z (q k)‖ =
          ‖z * (G z - aeval z (p k)) - e * F z‖ / ‖aeval z (d k)‖ := by
        rw [← hkey, norm_mul]
        field_simp
      rw [heq, div_le_iff₀ hdpos]
      calc ‖z * (G z - aeval z (p k)) - e * F z‖ ≤ R * η + (2 * δ * R + δ ^ 2) * M := hnum
        _ ≤ ε * R ^ 2 / 16 + ε * R ^ 2 / 16 := by
            have : R * η = ε * R ^ 2 / 16 := by rw [hηdef]; ring
            linarith
        _ = ε / 2 * (R ^ 2 / 4) := by ring
        _ ≤ ε / 2 * ‖aeval z (d k)‖ := by gcongr
    intro z hz
    have hdiff : Differentiable ℂ (fun z => F z - aeval z (q k)) :=
      hF.sub (aeval_differentiable (q k))
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball)
      hdiff.diffContOnCl hsphere (by rw [closure_ball (0 : ℂ) hR.ne']; exact hz)
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hle (half_lt_self hε)


/-! ## The least-strip iteration -/

/-- **One full step.** Squared strip `D ≥ 3/2` for the class gives squared strip `D − 3/2`. -/
theorem step {lam : ℝ} (hlam : 0 < lam) {n : ℕ} {D : ℝ} (hD : 3 / 2 ≤ D)
    (h : ∀ g, Admissible lam n g → StripApprox (Real.sqrt D) (B lam g))
    {f : ℝ[X]} (hf : Admissible lam n f) :
    StripApprox (Real.sqrt (D - 3 / 2)) (B lam f) := by
  have hΔ : 0 ≤ Real.sqrt (D - 3 / 2) := Real.sqrt_nonneg _
  have h4 := step_four hlam hD h hf
  have h1 := stripApprox_mul (stripApprox_const _ hΔ (1 / 4)) h4
  have h1' : StripApprox (Real.sqrt (D - 3 / 2)) (fun z => z * B lam f z) := by
    convert h1 using 1
    funext z
    push_cast
    ring
  have hB0 : B lam f 0 ≠ 0 := by
    intro h0
    have := budgetTransform_zero_re_pos f hf.pos hf.roots lam hlam
    rw [show budgetTransform lam (fun u => f.eval (Real.cosh u)) 0 = B lam f 0 from rfl, h0] at this
    simp at this
  exact stripApprox_div_z hΔ (B_differentiable hlam hf) hB0 h1'

/-- **The iteration.** After `k` steps the squared strip is `max (D₀ − 3k/2) 0`. -/
theorem iterate_strip {lam : ℝ} (hlam : 0 < lam) {n : ℕ} {D₀ : ℝ} (hD₀ : 0 ≤ D₀)
    (h0 : ∀ g, Admissible lam n g → StripApprox (Real.sqrt D₀) (B lam g)) (k : ℕ) :
    ∀ g, Admissible lam n g → StripApprox (Real.sqrt (max (D₀ - 3 / 2 * k) 0)) (B lam g) := by
  induction k with
  | zero => simpa [max_eq_left hD₀] using h0
  | succ k ih =>
    intro f hf
    by_cases hD : 3 / 2 ≤ max (D₀ - 3 / 2 * k) 0
    · have hs := step hlam hD ih hf
      have hpos : 0 < max (D₀ - 3 / 2 * k) 0 := by linarith
      have hmax : max (D₀ - 3 / 2 * k) 0 = D₀ - 3 / 2 * k := by
        rcases max_cases (D₀ - 3 / 2 * k) 0 with h | h
        · exact h.1
        · rw [h.1] at hpos; exact absurd hpos (lt_irrefl 0)
      have heq : max (D₀ - 3 / 2 * ((k + 1 : ℕ) : ℝ)) 0 = max (D₀ - 3 / 2 * k) 0 - 3 / 2 := by
        rw [hmax]; push_cast
        rw [max_eq_left (by rw [hmax] at hD; linarith)]
        ring
      rw [heq]
      exact hs
    · push_neg at hD
      have ih' : ∀ g, Admissible lam n g → StripApprox (Real.sqrt (3 / 2)) (B lam g) :=
        fun g hg => stripApprox_mono (Real.sqrt_le_sqrt hD.le) (ih g hg)
      have hs := step hlam le_rfl ih' hf
      have heq : max (D₀ - 3 / 2 * ((k + 1 : ℕ) : ℝ)) 0 = 3 / 2 - 3 / 2 := by
        rw [sub_self]
        apply max_eq_right
        push_cast
        have := le_max_left (D₀ - 3 / 2 * k) 0
        linarith
      rw [heq]
      exact hs

/-- **Lemma 3 of de Bruijn (1950, p. 219), in class form.** A uniform strip for the whole
admissible class of degree `n`. De Bruijn omits its proof; it is the single input below. -/
def InitialStripClass (lam : ℝ) (n : ℕ) : Prop :=
  ∃ Δ : ℝ, ∀ g, Admissible lam n g → StripApprox Δ (B lam g)

/-- **de Bruijn's Theorem 26 from Lemma 3.** A real polynomial with negative roots and
`f'(1)/f(1) ≤ 2λ` gives `∫ e^{−λ cosh² u} f(cosh u) cos(zu) du` with only real zeros, once the
admissible class of its degree has some uniform strip. -/
theorem deBruijn_budget_poly_of_initialStrip {lam : ℝ} (hlam : 0 < lam) (f : ℝ[X])
    (hf0 : 0 < f.eval 1) (hroots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re < 0)
    (hbudget : (derivative f).eval 1 / f.eval 1 ≤ 2 * lam)
    (hL3 : InitialStripClass lam f.natDegree) :
    ∀ z : ℂ, budgetTransform lam (fun u => f.eval (Real.cosh u)) z = 0 → z.im = 0 := by
  obtain ⟨Δ, hΔ⟩ := hL3
  have hf : Admissible lam f.natDegree f := ⟨hf0, hroots, hbudget, rfl⟩
  have h0 : ∀ g, Admissible lam f.natDegree g → StripApprox (Real.sqrt (Δ ^ 2)) (B lam g) :=
    fun g hg => by rw [Real.sqrt_sq_eq_abs]; exact stripApprox_mono (le_abs_self Δ) (hΔ g hg)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Δ ^ 2 ≤ 3 / 2 * k := by
    refine ⟨⌈Δ ^ 2⌉₊, ?_⟩
    have := Nat.le_ceil (Δ ^ 2)
    have h0' : (0 : ℝ) ≤ ⌈Δ ^ 2⌉₊ := Nat.cast_nonneg _
    linarith
  have hs := iterate_strip hlam (sq_nonneg Δ) h0 k f hf
  rw [max_eq_right (by linarith), Real.sqrt_zero] at hs
  obtain ⟨p, hp, hconv⟩ := hs
  have hB0 : B lam f ≠ 0 := by
    intro h0
    have := budgetTransform_zero_re_pos f hf0 hroots lam hlam
    rw [show budgetTransform lam (fun u => f.eval (Real.cosh u)) 0 = B lam f 0 from rfl, h0] at this
    simp at this
  intro z hz
  exact RiemannHypothesis.HurwitzZeros.im_eq_zero_of_limit (fun k => aeval_differentiable (p k))
    (B_differentiable hlam hf)
    (Eventually.of_forall fun k w hw => abs_nonpos_iff.mp (hp k w hw)) hconv hB0 hz

/-- **de Bruijn's Theorem 27 from Lemma 3.** The infinite-product budget theorem, through the
already-proved transform limit `BudgetTransformLimit.deBruijn_budget_prod_of_poly`. -/
theorem deBruijn_budget_prod_of_initialStrip
    (hL3 : ∀ lam : ℝ, 0 < lam → ∀ n : ℕ, InitialStripClass lam n)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hsum : Summable c)
    (lam : ℝ) (hlam : 0 < lam) (hbudget : ∑' n, c n / (1 + c n) ≤ 2 * lam) :
    ∀ z : ℂ, budgetTransform lam (fun u => ∏' n, (1 + c n * Real.cosh u)) z = 0 → z.im = 0 :=
  RHClose.BudgetTransformLimit.deBruijn_budget_prod_of_poly
    (fun f hf0 hroots lam hlam hb =>
      deBruijn_budget_poly_of_initialStrip hlam f hf0 hroots hb (hL3 lam hlam _))
    c hc hsum lam hlam hbudget

end

end RHClose.BudgetLeastStrip

#print axioms RHClose.BudgetLeastStrip.B_apply
#print axioms RHClose.BudgetLeastStrip.cos_mul_cosh
#print axioms RHClose.BudgetLeastStrip.cos_shift_sub
#print axioms RHClose.BudgetLeastStrip.norm_sin_le
#print axioms RHClose.BudgetLeastStrip.int_cos
#print axioms RHClose.BudgetLeastStrip.int_cosh_cos
#print axioms RHClose.BudgetLeastStrip.int_shift_cos
#print axioms RHClose.BudgetLeastStrip.int_sin
#print axioms RHClose.BudgetLeastStrip.coshShift_eq
#print axioms RHClose.BudgetLeastStrip.sinhShift_eq
#print axioms RHClose.BudgetLeastStrip.int_rhs
#print axioms RHClose.BudgetLeastStrip.four_z_B
#print axioms RHClose.BudgetLeastStrip.B_differentiable
#print axioms RHClose.BudgetLeastStrip.step_four
#print axioms RHClose.BudgetLeastStrip.quad_monic
#print axioms RHClose.BudgetLeastStrip.quad_natDegree
#print axioms RHClose.BudgetLeastStrip.aeval_quad
#print axioms RHClose.BudgetLeastStrip.exists_quadratic_dvd
#print axioms RHClose.BudgetLeastStrip.aeval_differentiable
#print axioms RHClose.BudgetLeastStrip.stripApprox_div_z
#print axioms RHClose.BudgetLeastStrip.step
#print axioms RHClose.BudgetLeastStrip.iterate_strip
#print axioms RHClose.BudgetLeastStrip.deBruijn_budget_poly_of_initialStrip
#print axioms RHClose.BudgetLeastStrip.deBruijn_budget_prod_of_initialStrip
