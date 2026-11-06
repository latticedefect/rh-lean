import RiemannHypothesis.MellinAtom
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Complex Real
open scoped ArithmeticFunction
open RiemannHypothesis RiemannHypothesis.ExplicitFormulaWindows RiemannHypothesis.GuinandWeil

namespace RiemannHypothesis.GuinandWeil

/-- Continuity of the window transform along a vertical line, as a function of the
imaginary part `τ`.  By `continuous_of_dominated`: the integrand is dominated by the
`τ`-independent envelope `‖g w‖·e^{(σ-½)w}` (the `τ` only contributes phase). -/
lemma mellinWindow_vert_continuous {x : ℝ} (g : ℝ → ℝ) (hg : IsWindow x g) (σ : ℝ) :
    Continuous (fun τ : ℝ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
  have hg_cont : Continuous g := hg.smooth.continuous
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc, ← abs_le]
    exact not_lt.mp (fun hlt => hw (hg.support w hlt))
  set F : ℝ → ℝ → ℂ :=
    fun τ w => (g w : ℂ) * Complex.exp (((σ:ℂ) + (τ:ℂ)*Complex.I - 1/2) * (w:ℂ)) with hF
  have hEq : (fun τ : ℝ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I))
      = fun τ => ∫ w : ℝ, F τ w := by
    funext τ; rfl
  rw [hEq]
  set bound : ℝ → ℝ := fun w => ‖g w‖ * Real.exp ((σ - 1/2) * w) with hbound
  have hre : ∀ (τ w : ℝ),
      (((σ:ℂ) + (τ:ℂ)*Complex.I - 1/2) * (w:ℂ)).re = (σ - 1/2) * w := by
    intro τ w
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re]
  apply continuous_of_dominated (bound := bound)
  · intro τ
    apply Continuous.aestronglyMeasurable
    exact (Complex.continuous_ofReal.comp hg_cont).mul
      (Complex.continuous_exp.comp (by fun_prop))
  · intro τ
    filter_upwards with w
    rw [hF]
    simp only
    rw [norm_mul, Complex.norm_real, Complex.norm_exp, hre τ w]
  · rw [hbound]
    exact ((hg_cont.norm).mul (Real.continuous_exp.comp (by fun_prop))).integrable_of_hasCompactSupport
      ((hgcs.norm).mul_right)
  · filter_upwards with w
    exact continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))

/-- Absolute convergence of the prime comb weights `Λ(n)·n^{-(1+ε)}` for `ε > 0`,
from `LSeriesSummable_vonMangoldt` on `Re s > 1`. -/
lemma comb_summable (ε : ℝ) (hε : 0 < ε) :
    Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)) := by
  have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (1 + ε : ℂ))
    (by simp; linarith)).norm
  refine h.congr ?_
  intro n
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · rw [LSeries.term_def]
    simp only [hn, if_false, norm_div]
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
    congr 1

/-- **W3 stage 3c — the right line becomes the comb.**  On the vertical line
`σ = 1+ε`, the vertical integral of the window transform `mellinWindow g` against
the log-derivative Dirichlet series `-ζ'/ζ = Σ Λ(n) n^{-s}` evaluates term by term
(via the right-line atom `mellinWindow_inversion`) to the prime comb.  The swap of
`∫` and `Σ` is `integral_tsum_of_summable_integral_norm`; its side conditions are
per-term integrability (window decay) and `Σ_n Λ(n) n^{-(1+ε)} < ∞`
(`LSeriesSummable_vonMangoldt`). -/
theorem rightLine_eq_comb {x : ℝ} (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε) :
    ∫ τ : ℝ, mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        (∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))
      = 2 * (Real.pi : ℂ) * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ)) *
          ((g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ)) := by
  classical
  have hcast : ((1 + ε : ℝ) : ℂ) = (1 + ε : ℂ) := by push_cast; ring
  have hΛ0 : ((Λ 0 : ℝ) : ℂ) = 0 := by rw [ArithmeticFunction.map_zero]; simp
  -- ‖(n)^{-(1+ε)-iτ}‖ = n^{-(1+ε)}, uniformly in τ and for every n (including 0).
  have hnormcpow : ∀ (n : ℕ) (τ : ℝ),
      ‖(n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))‖ = (n : ℝ) ^ (-(1 + ε) : ℝ) := by
    intro n τ
    have hre : (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)).re = -(1 + ε) := by simp
    rw [norm_natCast_cpow_of_re_ne_zero n (by rw [hre]; intro h; linarith), hre]
  -- continuity of the vertical window transform on this line
  have contMW : Continuous (fun τ : ℝ => mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I)) := by
    have := mellinWindow_vert_continuous g hg (1 + ε)
    simp only [hcast] at this
    exact this
  -- continuity of each summand
  have hContF : ∀ n : ℕ, Continuous (fun τ : ℝ =>
      mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [hΛ0, zero_mul, mul_zero]
      exact continuous_const
    · have hncne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      exact contMW.mul (continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hncne)))
  -- pointwise norm of the summand
  have hnormF : ∀ (n : ℕ) (τ : ℝ),
      ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))‖
      = (Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)) *
          ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I)‖ := by
    intro n τ
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, hnormcpow n τ]
    ring
  -- each summand is integrable
  have hFint : ∀ n : ℕ, Integrable (fun τ : ℝ =>
      mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))) := by
    intro n
    obtain ⟨Cd, hCd⟩ := mellinWindow_decay x hx g hg (1 + ε)
    simp only [hcast] at hCd
    apply Integrable.mono' (g := fun τ : ℝ => (Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)) * (Cd / (1 + τ ^ 2)))
    · apply Integrable.const_mul
      have he : (fun τ : ℝ => Cd / (1 + τ ^ 2)) = fun τ => Cd * (1 + τ ^ 2)⁻¹ := by
        funext τ; rw [div_eq_mul_inv]
      rw [he]; exact integrable_inv_one_add_sq.const_mul Cd
    · exact (hContF n).aestronglyMeasurable
    · filter_upwards with τ
      rw [hnormF n τ]
      apply mul_le_mul_of_nonneg_left (hCd τ)
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  -- the per-term integral norms are summable
  have hFsum : Summable (fun n : ℕ => ∫ τ : ℝ,
      ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))‖) := by
    have hB0 : ∀ n : ℕ, (∫ τ : ℝ,
        ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))‖)
        = (Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)) *
            (∫ τ : ℝ, ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I)‖) := by
      intro n
      simp_rw [hnormF n]
      rw [integral_const_mul]
    simp_rw [hB0]
    exact (comb_summable ε hε).mul_right _
  -- per-term evaluation via the right-line atom
  have hB : ∀ n : ℕ, (∫ τ : ℝ,
      mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))))
      = (Λ n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ)) *
          (2 * (Real.pi : ℂ) *
            ((g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ))) := by
    intro n
    rcases eq_or_ne n 0 with hn | hn
    · subst hn; simp
    · have hncne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hpt : ∀ τ : ℝ,
          mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
            ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))
          = ((Λ n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ))) *
              (mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
                Complex.exp (-(τ : ℂ) * (Real.log n : ℂ) * Complex.I)) := by
        intro τ
        have hcpow : (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))
            = (n : ℂ) ^ (-(1 + ε : ℂ)) *
                Complex.exp (-(τ : ℂ) * (Real.log n : ℂ) * Complex.I) := by
          rw [show -((1 + ε : ℂ) + (τ : ℂ) * Complex.I)
                = (-(1 + ε : ℂ)) + (-((τ : ℂ) * Complex.I)) from by ring,
            Complex.cpow_add _ _ hncne]
          congr 1
          rw [Complex.cpow_def_of_ne_zero hncne,
            show Complex.log (n : ℂ) = ((Real.log (n : ℝ)) : ℂ) from by
              rw [← Complex.ofReal_natCast n, ← Complex.ofReal_log (by positivity)]]
          congr 1
          push_cast; ring
        rw [hcpow]; ring
      simp_rw [hpt]
      rw [integral_const_mul]
      congr 1
      have hatom := mellinWindow_inversion x hx g hg (1 + ε) (Real.log n)
      simp only [hcast] at hatom
      have hne : (1 / (2 * (Real.pi : ℂ))) ≠ 0 :=
        one_div_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      rw [show ((1 : ℝ) / 2 + ε) = 1 + ε - 1 / 2 from by ring]
      apply mul_left_cancel₀ hne
      rw [hatom, ← mul_assoc,
        one_div_mul_cancel (show (2 : ℂ) * (Real.pi : ℂ) ≠ 0 from
          mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)), one_mul]
  -- assemble
  calc ∫ τ : ℝ, mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          (∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))
      = ∫ τ : ℝ, ∑' n : ℕ, mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))) := by
        apply MeasureTheory.integral_congr_ae; filter_upwards with τ; rw [← tsum_mul_left]
    _ = ∑' n : ℕ, ∫ τ : ℝ, mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))) :=
        (integral_tsum_of_summable_integral_norm hFint hFsum).symm
    _ = ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ)) *
          (2 * (Real.pi : ℂ) *
            ((g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ))) :=
        tsum_congr hB
    _ = 2 * (Real.pi : ℂ) * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ)) *
          ((g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ)) := by
        rw [← tsum_mul_left]; apply tsum_congr; intro n; ring

end RiemannHypothesis.GuinandWeil
