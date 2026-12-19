import YMCentre.Toy2D.AngleMoments

/-!
# Sign-only angle series for the 2D toy (`YMCentre/Toy2D/AngleSeries.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B2. See `DESIGN.md` §2.1.

`J β k = ∫₀^π e^{β cos θ} cos(kθ) dθ` (this is `π I_k(β)`, but no Bessel function is used).
Expand `e^{β a(θ)}` in its power series (nonnegative coefficients for `β ≥ 0`), interchange with
`∫₀^π` by dominated convergence, and use the moment signs of `AngleMoments`: `J_pos`, and
`J_succ_le : J β (j+1) ≤ J β j` (the `[STD] I_ν decreasing` input of `OPPOSING_BOUND_R2.md`,
now native).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

open Real intervalIntegral MeasureTheory


/-- `J β k = ∫₀^π e^{β cos θ} cos(kθ) dθ`. -/
def J (β : ℝ) (k : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, Real.exp (β * Real.cos θ) * Real.cos ((k : ℝ) * θ)

/-! ## 3. Series interchange (dominated convergence) -/

/-- `∫₀^π e^{β a} g = Σ_n β^n/n! ∫₀^π a^n g` for continuous, globally bounded `a`, `g`. -/
theorem hasSum_integral_exp_mul (β : ℝ) {a g : ℝ → ℝ} (ha : Continuous a) (hg : Continuous g)
    {A G : ℝ} (hA : ∀ θ, |a θ| ≤ A) (hG : ∀ θ, |g θ| ≤ G) :
    HasSum (fun n : ℕ => β ^ n / (n.factorial : ℝ) * ∫ θ in (0 : ℝ)..π, a θ ^ n * g θ)
      (∫ θ in (0 : ℝ)..π, Real.exp (β * a θ) * g θ) := by
  have hterm : ∀ n : ℕ, β ^ n / (n.factorial : ℝ) * ∫ θ in (0 : ℝ)..π, a θ ^ n * g θ =
      ∫ θ in (0 : ℝ)..π, (β * a θ) ^ n / (n.factorial : ℝ) * g θ := by
    intro n; rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ; rw [mul_pow]; ring
  simp_rw [hterm]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ => (|β| * A) ^ n / (n.factorial : ℝ) * G) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
  · exact ((((continuous_const.mul ha).pow n).div_const _).mul hg).aestronglyMeasurable
  · refine ae_of_all _ fun θ _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul, Nat.abs_cast]
    have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
    gcongr
    all_goals first
      | exact hA θ
      | exact hG θ
  · exact ae_of_all _ fun θ _ => (Real.summable_pow_div_factorial _).mul_right G
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun θ _ => ?_
    have h := (NormedSpace.expSeries_div_hasSum_exp (β * a θ)).mul_right (g θ)
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h

theorem hasSum_J (β : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => β ^ n / (n.factorial : ℝ) * M n k) (J β k) :=
  hasSum_integral_exp_mul β Real.continuous_cos (cont_cos_mul _) Real.abs_cos_le_one
    (fun _ => Real.abs_cos_le_one _)

theorem hasSum_J_sub (β : ℝ) (j : ℕ) :
    HasSum (fun n : ℕ => β ^ n / (n.factorial : ℝ) * D n j)
      (Real.exp (β / 2) * (J β j - J β (j + 1))) := by
  have h := hasSum_integral_exp_mul β (a := fun θ => Real.cos θ + 1 / 2)
    (g := fun θ => Real.cos ((j : ℝ) * θ) - Real.cos (((j + 1 : ℕ) : ℝ) * θ))
    (Real.continuous_cos.add continuous_const) ((cont_cos_mul _).sub (cont_cos_mul _))
    (A := 3 / 2) (G := 2)
    (fun θ => by rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos θ, Real.cos_le_one θ])
    (fun θ => by
      rw [abs_le]; constructor <;>
        linarith [Real.neg_one_le_cos ((j : ℝ) * θ), Real.cos_le_one ((j : ℝ) * θ),
          Real.neg_one_le_cos (((j + 1 : ℕ) : ℝ) * θ), Real.cos_le_one (((j + 1 : ℕ) : ℝ) * θ)])
  have hv : (∫ θ in (0 : ℝ)..π, Real.exp (β * (Real.cos θ + 1 / 2)) *
      (Real.cos ((j : ℝ) * θ) - Real.cos (((j + 1 : ℕ) : ℝ) * θ))) =
      Real.exp (β / 2) * (J β j - J β (j + 1)) := by
    have e : ∀ θ : ℝ, Real.exp (β * (Real.cos θ + 1 / 2)) *
        (Real.cos ((j : ℝ) * θ) - Real.cos (((j + 1 : ℕ) : ℝ) * θ)) =
        Real.exp (β / 2) * (Real.exp (β * Real.cos θ) * Real.cos ((j : ℝ) * θ) -
          Real.exp (β * Real.cos θ) * Real.cos (((j + 1 : ℕ) : ℝ) * θ)) := by
      intro θ
      rw [show β * (Real.cos θ + 1 / 2) = β * Real.cos θ + β / 2 by ring, Real.exp_add]; ring
    have hc : ∀ k : ℕ, Continuous fun θ : ℝ =>
        Real.exp (β * Real.cos θ) * Real.cos ((k : ℝ) * θ) := fun k => by fun_prop
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (iip _ (hc j))
      (iip _ (hc (j + 1)))]
    rfl
  rw [← hv]
  exact h

theorem J_nonneg {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) : 0 ≤ J β k :=
  (hasSum_J β k).nonneg fun n => by have := M_nonneg n k; positivity

theorem J_pos {β : ℝ} (hβ : 0 < β) (k : ℕ) : 0 < J β k := by
  have hk : 0 < β ^ k / (k.factorial : ℝ) * M k k := by have := M_self_pos k; positivity
  exact hk.trans_le (le_hasSum (hasSum_J β k) k fun n _ => by
    have := M_nonneg n k; have := hβ.le; positivity)

/-- **Consecutive monotonicity** `J β (j+1) ≤ J β j` (sign-only; `I_{ν+1} ≤ I_ν`). -/
theorem J_succ_le {β : ℝ} (hβ : 0 ≤ β) (j : ℕ) : J β (j + 1) ≤ J β j := by
  have h := (hasSum_J_sub β j).nonneg fun n => by have := D_nonneg n j; positivity
  have he := Real.exp_pos (β / 2)
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left he).mp h)


end YMCentre.Toy2D
