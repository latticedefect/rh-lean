import Development.AutomorphicArithmetic.MeanSquareBounds.GIntegral
import Formalism.SharpRestriction.GlobalSchurBounds.FirstClaimLemmaTwoFourOfLemmaTwoThree
import RH_ExplicitPull
import RH_TwistedPsi
import RH_GreenLadder

/-!
# The digest's analytic quantity against deep RH, and its finite fields on the ladder

The digest of the outside proof (`paper/riemann_hypothesis.pdf`) proves GRH from the regularized prime sum
`G_χ(y) = Σ_{n ≤ y} Λ(n)χ(n)(y/n − 1) + y L′/L(1, χ)` (its (1.1)), through the one-sided bound `H_ψ(y) ≤ y^{1/2+9ε}` on
windows (its (1.3)). The outside tree proves its identity (3.8), `G_χ(y) = −y ∫_y^∞ ψ₀(χ, u)/u² du` (`QH.g_integral`).

Joined here to the deep RH chain (`RH.ExplicitPull`, `RH.DeepEquiv`):
- deep RH for `χ` gives `G_χ(y) = o(√y log y)`; GRH for `χ` already gives `G_χ(y) = O(√y)`, so `‖G_χ(y)‖ ≤ y^{1/2+ε}` for
  every `ε > 0` at all large `y` (the digest's output in two-sided form) and `G_χ(y) = o(√y log y)` without deep RH;
- a bound `≤ x^{1/2+ε}` for every `ε > 0` holds for `√x log² x`, which is not `o(√x log x)`: the digest's form of output
  cannot see deep RH;
- the square root of its size bound is the balance `x/m + m ≥ 2√x` of the tower length `m`.

And to the dimension ladder (`RH.GreenLadder`): the photon's momentum `gⁱ − 1` is the order of `𝔽_{gⁱ}ˣ` and its energy
`gⁱ + 1` the number of `(gⁱ + 1)`-th roots of unity in `𝔽_{g²ⁱ}` (the norm-one torus, the unitary side); the digest's local
jet capacity `p/(p² − 1)` is `p` over the momentum at two touches.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DigestLinks

open Filter Topology MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory (psi0)

/-! ## The regularized prime sum and `ψ₀` -/

/-- The outside tree's `PI.psi0` is the `ψ₀` of the deep RH chain. -/
theorem psi0_eq {N : ℕ} (χ : DirichletCharacter ℂ N) (u : ℝ) : PI.psi0 χ u = psi0 χ u := rfl

/-- **The digest's (3.8)**: for primitive `χ` and `y ≥ 1`, `G_χ(y) = −y ∫_y^∞ ψ₀(χ, u)/u² du` (`QH.g_integral`). On the deep
RH route: the digest's quantity is `ψ₀` averaged over `[y, ∞)` with the weight `y/u²`. -/
theorem G_eq_tail {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) {y : ℝ} (hy : 1 ≤ y) :
    QH.G0 χ y = -(y : ℂ) * ∫ u in Set.Ioi y, psi0 χ u / (u : ℂ) ^ 2 :=
  QH.g_integral N χ hχ y hy

/-- A bound `‖ψ₀(χ, u)‖/u² ≤ w(u)` on `(y, ∞)` with `w` integrable gives `‖G_χ(y)‖ ≤ y ∫_y^∞ w`. -/
theorem norm_G_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) {y : ℝ} (hy : 1 ≤ y)
    {w : ℝ → ℝ} (hw : IntegrableOn w (Set.Ioi y)) (hb : ∀ u, y < u → ‖psi0 χ u‖ / u ^ 2 ≤ w u) :
    ‖QH.G0 χ y‖ ≤ y * ∫ u in Set.Ioi y, w u := by
  have hy0 : 0 ≤ y := by linarith
  rw [G_eq_tail χ hχ hy, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hy0]
  refine mul_le_mul_of_nonneg_left ?_ hy0
  refine norm_integral_le_of_norm_le hw ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
  have hu0 : 0 < u := lt_of_le_of_lt hy0 hu
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le]
  exact hb u hu

theorem tail_log {y : ℝ} (hy : 1 ≤ y) :
    IntegrableOn (fun u => Real.log u * u ^ (-(3 / 2 : ℝ))) (Set.Ioi y) ∧
      ∫ u in Set.Ioi y, Real.log u * u ^ (-(3 / 2 : ℝ)) = 2 * y ^ (-(1 / 2 : ℝ)) * (Real.log y + 2) := by
  have hy0 : 0 < y := by linarith
  set g : ℝ → ℝ := fun u => -2 * u ^ (-(1 / 2 : ℝ)) * (Real.log u + 2)
  have hd : ∀ x ∈ Set.Ioi y, HasDerivAt g (Real.log x * x ^ (-(3 / 2 : ℝ))) x := by
    intro x hx
    have hx0 : 0 < x := lt_trans hy0 hx
    have h1 := Real.hasDerivAt_rpow_const (x := x) (p := -(1 / 2 : ℝ)) (Or.inl hx0.ne')
    have h2 := (Real.hasDerivAt_log hx0.ne').add_const 2
    have h := (h1.const_mul (-2)).mul h2
    refine h.congr_deriv ?_
    have e1 : x ^ (-(1 / 2 : ℝ) - 1) = x ^ (-(3 / 2 : ℝ)) := by norm_num
    have e2 : x ^ (-(1 / 2 : ℝ)) * x⁻¹ = x ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx0]; norm_num
    rw [e1]
    linear_combination (-2 : ℝ) * e2
  have hc : ContinuousWithinAt g (Set.Ici y) y := by
    have : ContinuousAt g y := by
      refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) ?_
      · exact Real.continuousAt_rpow_const _ _ (Or.inl hy0.ne')
      · exact (Real.continuousAt_log hy0.ne').add continuousAt_const
    exact this.continuousWithinAt
  have hpos : ∀ x ∈ Set.Ioi y, 0 ≤ Real.log x * x ^ (-(3 / 2 : ℝ)) := by
    intro x hx
    have hx1 : 1 ≤ x := le_trans hy (le_of_lt hx)
    exact mul_nonneg (Real.log_nonneg hx1) (Real.rpow_nonneg (by linarith) _)
  have ht : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun u => Real.log u / u ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have h3 := (h1.add (h2.const_mul 2)).const_mul (-2)
    simp only [mul_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    simp only [g]
    rw [Real.rpow_neg hu.le]
    field_simp
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hpos ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hpos ht]
  simp only [g]; ring

theorem tail_log2 {y : ℝ} (hy : 1 ≤ y) :
    IntegrableOn (fun u => Real.log u ^ 2 * u ^ (-(3 / 2 : ℝ))) (Set.Ioi y) ∧
      ∫ u in Set.Ioi y, Real.log u ^ 2 * u ^ (-(3 / 2 : ℝ)) =
        2 * y ^ (-(1 / 2 : ℝ)) * (Real.log y ^ 2 + 4 * Real.log y + 8) := by
  have hy0 : 0 < y := by linarith
  set g : ℝ → ℝ := fun u => -2 * u ^ (-(1 / 2 : ℝ)) * (Real.log u ^ 2 + 4 * Real.log u + 8)
  have hd : ∀ x ∈ Set.Ioi y, HasDerivAt g (Real.log x ^ 2 * x ^ (-(3 / 2 : ℝ))) x := by
    intro x hx
    have hx0 : 0 < x := lt_trans hy0 hx
    have h1 := Real.hasDerivAt_rpow_const (x := x) (p := -(1 / 2 : ℝ)) (Or.inl hx0.ne')
    have hl := Real.hasDerivAt_log hx0.ne'
    have hsq : HasDerivAt (fun u => Real.log u ^ 2) (2 * Real.log x * x⁻¹) x :=
      ((hl.mul hl).congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun u => sq (Real.log u))
    have h2 : HasDerivAt (fun u => Real.log u ^ 2 + 4 * Real.log u + 8) (2 * Real.log x * x⁻¹ + 4 * x⁻¹) x :=
      (hsq.add (hl.const_mul 4)).add_const 8
    have h := (h1.const_mul (-2)).mul h2
    refine h.congr_deriv ?_
    have e1 : x ^ (-(1 / 2 : ℝ) - 1) = x ^ (-(3 / 2 : ℝ)) := by norm_num
    have e2 : x ^ (-(1 / 2 : ℝ)) * x⁻¹ = x ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx0]; norm_num
    rw [e1]
    linear_combination (-2 : ℝ) * (2 * Real.log x + 4) * e2
  have hc : ContinuousWithinAt g (Set.Ici y) y := by
    have : ContinuousAt g y := by
      refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) ?_
      · exact Real.continuousAt_rpow_const _ _ (Or.inl hy0.ne')
      · exact (((Real.continuousAt_log hy0.ne').pow 2).add
          (continuousAt_const.mul (Real.continuousAt_log hy0.ne'))).add continuousAt_const
    exact this.continuousWithinAt
  have hpos : ∀ x ∈ Set.Ioi y, 0 ≤ Real.log x ^ 2 * x ^ (-(3 / 2 : ℝ)) := by
    intro x hx
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith [lt_trans hy0 hx]) _)
  have ht : Tendsto g atTop (𝓝 0) := by
    have h0 : Tendsto (fun u => Real.log u ^ (2 : ℝ) / u ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h1 : Tendsto (fun u => Real.log u / u ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have h3 := ((h0.add (h1.const_mul 4)).add (h2.const_mul 8)).const_mul (-2)
    simp only [mul_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with u hu
    have hu0 : (0 : ℝ) < u := by linarith
    simp only [g]
    rw [Real.rpow_neg hu0.le, show Real.log u ^ (2 : ℝ) = Real.log u ^ 2 by norm_cast]
    field_simp
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hpos ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hpos ht]
  simp only [g]; ring

theorem sqrt_div_sq {u : ℝ} (hu : 0 < u) : Real.sqrt u / u ^ 2 = u ^ (-(3 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hu]; norm_num

theorem y_mul_rpow {y : ℝ} (hy : 0 < y) : y * y ^ (-(1 / 2 : ℝ)) = Real.sqrt y := by
  rw [Real.sqrt_eq_rpow]
  conv_lhs => arg 1; rw [← Real.rpow_one y]
  rw [← Real.rpow_add hy]; norm_num

/-- **Deep RH for `χ` gives the digest's quantity at deep RH's scale**: if `ψ₀(χ, u) = o(√u log u)` (`PsiLittleO`) then
`G_χ(y) = o(√y log y)`, for primitive `χ`. On the deep RH route: deep RH is upstream of the digest's `G_χ`. -/
theorem G_littleO_of_deepRH {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (h : RH.ExplicitPull.PsiLittleO χ) :
    Tendsto (fun y => ‖QH.G0 χ y‖ / (Real.sqrt y * Real.log y)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_gt_atTop 1] with y hy
    exact lt_of_lt_of_le ha (div_nonneg (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hy.le)))
  · set ε := a / 2 with hε
    have hε0 : 0 < ε := by positivity
    obtain ⟨U, hU⟩ := eventually_atTop.1 ((tendsto_order.1 h).2 (ε / 4) (by positivity))
    filter_upwards [eventually_ge_atTop (max U (Real.exp 2)), eventually_gt_atTop 1] with y hyU hy1
    have hyU' : U ≤ y := le_trans (le_max_left _ _) hyU
    have hy2 : 2 ≤ Real.log y := by
      rw [Real.le_log_iff_exp_le (by linarith)]; exact le_trans (le_max_right _ _) hyU
    have hy0 : 0 < y := by linarith
    obtain ⟨hint, hval⟩ := tail_log hy1.le
    have hb : ∀ u, y < u → ‖psi0 χ u‖ / u ^ 2 ≤ ε / 4 * (Real.log u * u ^ (-(3 / 2 : ℝ))) := by
      intro u hu
      have hu0 : 0 < u := by linarith
      have hu1 : 1 < u := by linarith
      have hL : 0 < Real.sqrt u * Real.log u := mul_pos (Real.sqrt_pos.2 hu0) (Real.log_pos hu1)
      have h1 := (hU u (le_trans hyU' hu.le)).le
      rw [div_le_iff₀ hL] at h1
      calc ‖psi0 χ u‖ / u ^ 2 ≤ ε / 4 * (Real.sqrt u * Real.log u) / u ^ 2 :=
            div_le_div_of_nonneg_right h1 (sq_nonneg _)
        _ = ε / 4 * (Real.log u * (Real.sqrt u / u ^ 2)) := by ring
        _ = ε / 4 * (Real.log u * u ^ (-(3 / 2 : ℝ))) := by rw [sqrt_div_sq hu0]
    have hG := norm_G_le χ hχ hy1.le (hint.const_mul (ε / 4)) hb
    rw [integral_const_mul, hval] at hG
    have hS : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
    have hden : 0 < Real.sqrt y * Real.log y := mul_pos hS (by linarith)
    rw [div_lt_iff₀ hden]
    have e : y * (ε / 4 * (2 * y ^ (-(1 / 2 : ℝ)) * (Real.log y + 2))) =
        ε / 2 * (y * y ^ (-(1 / 2 : ℝ))) * (Real.log y + 2) := by ring
    rw [e, y_mul_rpow hy0] at hG
    calc ‖QH.G0 χ y‖ ≤ ε / 2 * Real.sqrt y * (Real.log y + 2) := hG
      _ ≤ ε * (Real.sqrt y * Real.log y) := by nlinarith [mul_pos hε0 hS]
      _ < a * (Real.sqrt y * Real.log y) := by
          apply mul_lt_mul_of_pos_right _ hden; rw [hε]; linarith

/-- **GRH for `χ` gives `G_χ(y) = O(√y log² y)`**, for primitive `χ`, from the outside tree's explicit formula through
`RH.ExplicitPull.psi_grh_bound`. -/
theorem G_bigO_of_grh {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) :
    ∃ K : ℝ, ∀ᶠ y in atTop, ‖QH.G0 χ y‖ ≤ K * (Real.sqrt y * Real.log y ^ 2) := by
  obtain ⟨C, hC⟩ := RH.ExplicitPull.psi_grh_bound
  set Q : ℝ := (N : ℝ) ^ 2 * Real.log (3 * N) ^ 2 with hQ
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hQ0 : 0 ≤ Q := by positivity
  set K₀ : ℝ := |C| * (2 * Q + 15) with hK₀
  have hK0 : 0 ≤ K₀ := by positivity
  have hpsi : ∀ u : ℝ, max (N : ℝ) 3 ≤ u →
      ‖psi0 χ u‖ ≤ K₀ * (Real.sqrt u * Real.log u ^ 2) := by
    intro u hu
    have hNu : (N : ℝ) ≤ u := le_trans (le_max_left _ _) hu
    have h3u : (3 : ℝ) ≤ u := le_trans (le_max_right _ _) hu
    have hu0 : 0 < u := by linarith
    have hb := hC N χ hχ hG u (by linarith)
    have hL1 : 1 ≤ Real.log u := by
      rw [Real.le_log_iff_exp_le hu0]
      exact le_trans (le_of_lt (lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num))) h3u
    have hs1 : 1 ≤ Real.sqrt u := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    set L := Real.log u
    have hA : Real.log (N * u) ≤ 2 * L := by
      rw [Real.log_mul (by linarith) hu0.ne']
      linarith [Real.log_le_log (by linarith) hNu]
    have hA0 : 0 ≤ Real.log (N * u) := Real.log_nonneg (by nlinarith)
    have hB : Real.log (N * u * u) ≤ 3 * L := by
      rw [Real.log_mul (by positivity) hu0.ne', Real.log_mul (by linarith) hu0.ne']
      linarith [Real.log_le_log (by linarith) hNu]
    have hB0 : 0 ≤ Real.log (N * u * u) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN (by linarith)) (by linarith))
    set X := Real.sqrt u * (Q + Real.log (N * u) ^ 2) + Real.log (N * u * u) ^ 2 + Real.log (N * u) + Q
    have hX0 : 0 ≤ X := by positivity
    have hX : X ≤ (2 * Q + 15) * (Real.sqrt u * L ^ 2) := by
      have hA2 : Real.log (N * u) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
      have hB2 : Real.log (N * u * u) ^ 2 ≤ 9 * L ^ 2 := by nlinarith
      have hL2 : 1 ≤ L ^ 2 := by nlinarith
      have hsL : L ^ 2 ≤ Real.sqrt u * L ^ 2 := by nlinarith
      have h1 : 1 ≤ Real.sqrt u * L ^ 2 := le_trans hL2 hsL
      have hLL : L ≤ L ^ 2 := by nlinarith
      have hs0 : 0 ≤ Real.sqrt u := by linarith
      have t1 : Real.sqrt u * Q ≤ Q * (Real.sqrt u * L ^ 2) := by nlinarith [mul_le_mul_of_nonneg_left hL2 (mul_nonneg hs0 hQ0)]
      have t2 : Real.sqrt u * Real.log (N * u) ^ 2 ≤ 4 * (Real.sqrt u * L ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hA2 hs0]
      have t3 : Real.log (N * u * u) ^ 2 ≤ 9 * (Real.sqrt u * L ^ 2) := by linarith
      have t4 : Real.log (N * u) ≤ 2 * (Real.sqrt u * L ^ 2) := by linarith
      have t5 : Q ≤ Q * (Real.sqrt u * L ^ 2) := by nlinarith [mul_le_mul_of_nonneg_left h1 hQ0]
      have eX : X = Real.sqrt u * Q + Real.sqrt u * Real.log (N * u) ^ 2 + Real.log (N * u * u) ^ 2 +
          Real.log (N * u) + Q := by simp only [X]; ring
      rw [eX]; nlinarith [t1, t2, t3, t4, t5]
    calc ‖psi0 χ u‖ ≤ C * X := hb
      _ ≤ |C| * X := mul_le_mul_of_nonneg_right (le_abs_self _) hX0
      _ ≤ |C| * ((2 * Q + 15) * (Real.sqrt u * L ^ 2)) := mul_le_mul_of_nonneg_left hX (abs_nonneg _)
      _ = K₀ * (Real.sqrt u * L ^ 2) := by rw [hK₀]; ring
  refine ⟨26 * K₀, ?_⟩
  filter_upwards [eventually_ge_atTop (max (N : ℝ) 3)] with y hy
  have h3y : (3 : ℝ) ≤ y := le_trans (le_max_right _ _) hy
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hL1 : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    exact le_trans (le_of_lt (lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num))) h3y
  obtain ⟨hint, hval⟩ := tail_log2 hy1
  have hb : ∀ u, y < u → ‖psi0 χ u‖ / u ^ 2 ≤ K₀ * (Real.log u ^ 2 * u ^ (-(3 / 2 : ℝ))) := by
    intro u hu
    have hu0 : 0 < u := by linarith
    calc ‖psi0 χ u‖ / u ^ 2 ≤ K₀ * (Real.sqrt u * Real.log u ^ 2) / u ^ 2 :=
          div_le_div_of_nonneg_right (hpsi u (le_trans hy hu.le)) (sq_nonneg _)
      _ = K₀ * (Real.log u ^ 2 * (Real.sqrt u / u ^ 2)) := by ring
      _ = K₀ * (Real.log u ^ 2 * u ^ (-(3 / 2 : ℝ))) := by rw [sqrt_div_sq hu0]
  have hGb := norm_G_le χ hχ hy1 (hint.const_mul K₀) hb
  rw [integral_const_mul, hval] at hGb
  have e : y * (K₀ * (2 * y ^ (-(1 / 2 : ℝ)) * (Real.log y ^ 2 + 4 * Real.log y + 8))) =
      2 * K₀ * (y * y ^ (-(1 / 2 : ℝ))) * (Real.log y ^ 2 + 4 * Real.log y + 8) := by ring
  rw [e, y_mul_rpow hy0] at hGb
  have hS : 0 ≤ Real.sqrt y := Real.sqrt_nonneg _
  calc ‖QH.G0 χ y‖ ≤ 2 * K₀ * Real.sqrt y * (Real.log y ^ 2 + 4 * Real.log y + 8) := hGb
    _ ≤ 26 * K₀ * (Real.sqrt y * Real.log y ^ 2) := by
        have : Real.log y ^ 2 + 4 * Real.log y + 8 ≤ 13 * Real.log y ^ 2 := by nlinarith
        nlinarith [mul_nonneg hK0 hS]

/-- **GRH for `χ` gives the digest's output, two-sided and at every large `y`**: for every `ε > 0`,
`‖G_χ(y)‖ ≤ y^{1/2+ε}` for all large `y`, for primitive `χ`. With the digest's Landau window theorem (its Theorem 2.2) the
output `(1.3)` is GRH's strength, no more. -/
theorem G_rpow_of_grh {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ y in atTop, ‖QH.G0 χ y‖ ≤ y ^ (1 / 2 + ε) := by
  intro ε hε
  obtain ⟨K, hK⟩ := G_bigO_of_grh χ hχ hG
  have hc : 0 < 1 / (|K| + 1) := by positivity
  have h := (isLittleO_log_rpow_rpow_atTop 2 hε).bound hc
  filter_upwards [hK, h, eventually_gt_atTop 1] with y hy hl hy1
  have hy0 : (0 : ℝ) < y := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hy1.le) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _),
    show Real.log y ^ (2 : ℝ) = Real.log y ^ 2 by norm_cast] at hl
  have hS : 0 ≤ Real.sqrt y := Real.sqrt_nonneg _
  have hye : 0 ≤ y ^ ε := Real.rpow_nonneg hy0.le _
  have hK1 : |K| * (1 / (|K| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  calc ‖QH.G0 χ y‖ ≤ K * (Real.sqrt y * Real.log y ^ 2) := hy
    _ ≤ |K| * (Real.sqrt y * Real.log y ^ 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hS (sq_nonneg _))
    _ ≤ |K| * (Real.sqrt y * (1 / (|K| + 1) * y ^ ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hS) (abs_nonneg _)
    _ = (|K| * (1 / (|K| + 1))) * (Real.sqrt y * y ^ ε) := by ring
    _ ≤ 1 * (Real.sqrt y * y ^ ε) := mul_le_mul_of_nonneg_right hK1 (mul_nonneg hS hye)
    _ = y ^ (1 / 2 + ε) := by rw [one_mul, Real.rpow_add hy0, Real.sqrt_eq_rpow]

/-- `(u : ℂ)^{−2} = 1/u²`. -/
theorem cpow_neg_two (u : ℝ) : (u : ℂ) ^ (-2 : ℂ) = ((u : ℂ) ^ 2)⁻¹ := by
  rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]

/-- **GRH for `χ` gives `G_χ(y) = O(√y)`**: for primitive `χ` with GRH there is `K ≥ 0` with `‖G_χ(y)‖ ≤ K √y` for every
`y ≥ 1`. By parts in the digest's (3.8) against `Ψ₁(u) = ∫₁^u ψ₀ = O(u^{3/2})` (`RH.PsiOne.psiOne_bound`). On the deep RH
route: the digest's quantity is at `√y` from GRH alone, below deep RH's scale `√y log y`. -/
theorem G_sqrt_of_grh {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, 1 ≤ y → ‖QH.G0 χ y‖ ≤ K * Real.sqrt y := by
  obtain ⟨K, hK0, hK⟩ := RH.PsiOne.psiOne_bound χ hχ hG
  refine ⟨6 * K, by positivity, fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hint : IntegrableOn (fun u : ℝ => psi0 χ u / (u : ℂ) ^ 2) (Set.Ioi y) :=
    Formalism.MainNotions.ShortIntervalPrimes.Br.psi_zero_div_sq_integrable χ y hy
  have hyr : 0 ≤ y ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hy0.le _
  -- the boundary terms: `‖v^{−2} Ψ₁(v)‖ ≤ K v^{−1/2} ≤ K y^{−1/2}` for `v ≥ y`
  have hbd : ∀ v : ℝ, y ≤ v → ‖(v : ℂ) ^ (-2 : ℂ) * RH.PsiOne.psiOne χ v‖ ≤ K * y ^ (-(1 / 2 : ℝ)) := by
    intro v hv
    have hv0 : 0 < v := by linarith
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0]
    have hre : (-2 : ℂ).re = -2 := by norm_num
    rw [hre]
    calc v ^ (-2 : ℝ) * ‖RH.PsiOne.psiOne χ v‖ ≤ v ^ (-2 : ℝ) * (K * v ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (hK v (by linarith)) (Real.rpow_nonneg hv0.le _)
      _ = K * (v ^ (-2 : ℝ) * v ^ ((3 : ℝ) / 2)) := by ring
      _ = K * v ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hv0]; norm_num
      _ ≤ K * y ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy0 hv (by norm_num)) hK0
  -- each finite piece `∫_y^U ψ₀/u²` is at most `6K y^{−1/2}`
  have hpiece : ∀ U : ℝ, y ≤ U → ‖∫ u in y..U, psi0 χ u / (u : ℂ) ^ 2‖ ≤ 6 * K * y ^ (-(1 / 2 : ℝ)) := by
    intro U hU
    have e : ∫ u in y..U, psi0 χ u / (u : ℂ) ^ 2 = ∫ u in y..U, (u : ℂ) ^ (-2 : ℂ) * psi0 χ u := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [cpow_neg_two, div_eq_mul_inv, mul_comm]
    rw [e, RH.TwistedPsi.integral_cpow_mul_psi0 χ (-2) hy0 hU]
    have hI : ‖∫ u in y..U, ((-2 : ℂ) * (u : ℂ) ^ ((-2 : ℂ) - 1)) * RH.PsiOne.psiOne χ u‖ ≤
        4 * K * y ^ (-(1 / 2 : ℝ)) := by
      have hpt : ∀ᵐ u ∂volume, u ∈ Set.Ioc y U →
          ‖((-2 : ℂ) * (u : ℂ) ^ ((-2 : ℂ) - 1)) * RH.PsiOne.psiOne χ u‖ ≤ 2 * K * u ^ (-(3 / 2 : ℝ)) := by
        refine Eventually.of_forall fun u hu => ?_
        have hu0 : 0 < u := by linarith [hu.1]
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
        have hre : ((-2 : ℂ) - 1).re = -3 := by norm_num
        have h2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
        rw [hre, h2]
        calc 2 * u ^ (-3 : ℝ) * ‖RH.PsiOne.psiOne χ u‖ ≤ 2 * u ^ (-3 : ℝ) * (K * u ^ ((3 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left (hK u (by linarith [hu.1])) (by positivity)
          _ = 2 * K * (u ^ (-3 : ℝ) * u ^ ((3 : ℝ) / 2)) := by ring
          _ = 2 * K * u ^ (-(3 / 2 : ℝ)) := by rw [← Real.rpow_add hu0]; norm_num
      have h0 : (0 : ℝ) ∉ Set.uIcc y U := by
        rw [Set.uIcc_of_le hU]; exact fun h => by linarith [h.1]
      have hgi : IntervalIntegrable (fun u : ℝ => 2 * K * u ^ (-(3 / 2 : ℝ))) volume y U :=
        (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul _
      have hUr : 0 ≤ U ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
      calc ‖∫ u in y..U, ((-2 : ℂ) * (u : ℂ) ^ ((-2 : ℂ) - 1)) * RH.PsiOne.psiOne χ u‖
          ≤ ∫ u in y..U, 2 * K * u ^ (-(3 / 2 : ℝ)) := intervalIntegral.norm_integral_le_of_norm_le hU hpt hgi
        _ = 2 * K * ((U ^ (-(3 / 2 : ℝ) + 1) - y ^ (-(3 / 2 : ℝ) + 1)) / (-(3 / 2 : ℝ) + 1)) := by
            rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
        _ = 2 * K * (2 * (y ^ (-(1 / 2 : ℝ)) - U ^ (-(1 / 2 : ℝ)))) := by
            rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num]; ring
        _ ≤ 4 * K * y ^ (-(1 / 2 : ℝ)) := by nlinarith [mul_nonneg hK0 hUr]
    have hA := hbd U hU
    have hB := hbd y le_rfl
    set A := (U : ℂ) ^ (-2 : ℂ) * RH.PsiOne.psiOne χ U
    set B := (y : ℂ) ^ (-2 : ℂ) * RH.PsiOne.psiOne χ y
    set C := ∫ u in y..U, ((-2 : ℂ) * (u : ℂ) ^ ((-2 : ℂ) - 1)) * RH.PsiOne.psiOne χ u
    have h1 := norm_sub_le (A - B) C
    have h2 := norm_sub_le A B
    linarith
  have hlim := intervalIntegral_tendsto_integral_Ioi y hint tendsto_id
  have hIoi : ‖∫ u in Set.Ioi y, psi0 χ u / (u : ℂ) ^ 2‖ ≤ 6 * K * y ^ (-(1 / 2 : ℝ)) :=
    le_of_tendsto hlim.norm (eventually_ge_atTop y |>.mono fun U hU => hpiece U hU)
  rw [G_eq_tail χ hχ hy, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hy0.le]
  calc y * ‖∫ u in Set.Ioi y, psi0 χ u / (u : ℂ) ^ 2‖ ≤ y * (6 * K * y ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hIoi hy0.le
    _ = 6 * K * (y * y ^ (-(1 / 2 : ℝ))) := by ring
    _ = 6 * K * Real.sqrt y := by rw [y_mul_rpow hy0]

/-- **GRH alone gives the conclusion of `G_littleO_of_deepRH`**: for primitive `χ` with GRH, `G_χ(y) = o(√y log y)`. On the
deep RH route: the digest's quantity carries no information about deep RH. -/
theorem G_littleO_of_grh {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) :
    Tendsto (fun y => ‖QH.G0 χ y‖ / (Real.sqrt y * Real.log y)) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := G_sqrt_of_grh χ hχ hG
  have hinv : Tendsto (fun y : ℝ => K / Real.log y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  refine squeeze_zero' ((eventually_gt_atTop 1).mono fun y hy =>
    div_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hy.le))) ?_ hinv
  filter_upwards [eventually_gt_atTop 1] with y hy
  have hS : 0 < Real.sqrt y := Real.sqrt_pos.2 (by linarith)
  have hl : 0 < Real.log y := Real.log_pos hy
  rw [div_le_div_iff₀ (mul_pos hS hl) hl]
  nlinarith [hK y hy.le]

/-- **The digest's form of output cannot see deep RH**: `√x log² x ≤ x^{1/2+ε}` for every `ε > 0` at all large `x`, while
`√x log² x / (√x log x) → ∞`. A bound for every `ε` with power losses `x^{Cε}` is met by a function one `log x` above deep
RH's scale. -/
theorem budget_blind :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, Real.sqrt x * Real.log x ^ 2 ≤ x ^ (1 / 2 + ε)) ∧
      Tendsto (fun x => Real.sqrt x * Real.log x ^ 2 / (Real.sqrt x * Real.log x)) atTop atTop := by
  refine ⟨fun ε hε => ?_, ?_⟩
  · have h := (isLittleO_log_rpow_rpow_atTop 2 hε).bound one_pos
    filter_upwards [h, eventually_gt_atTop 1] with x hx hx1
    have hx0 : (0 : ℝ) < x := by linarith
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1.le) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),
      show Real.log x ^ (2 : ℝ) = Real.log x ^ 2 by norm_cast] at hx
    rw [Real.rpow_add hx0, Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hx0.le _)
  · refine Real.tendsto_log_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    have hl : 0 < Real.log x := Real.log_pos hx
    field_simp

/-! ## Where the digest's square root comes from -/

/-- **The tower length's balance**: `x/m + m ≥ 2√x` for `m > 0`, with equality exactly at `m = √x`. In the digest's size
bound (its Proposition 10.2) the cost `x/m` of the source slope per tower step and the cost `m` of the tower's
multiplicity balance at tower length `m ≈ x^{1/2}`. -/
theorem tower_half {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    2 * Real.sqrt x ≤ x / m + m ∧ (x / m + m = 2 * Real.sqrt x ↔ m = Real.sqrt x) := by
  have hs := Real.sq_sqrt hx
  have key : x / m + m - 2 * Real.sqrt x = (m - Real.sqrt x) ^ 2 / m := by
    field_simp; nlinarith [hs]
  refine ⟨?_, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have : 0 ≤ (m - Real.sqrt x) ^ 2 / m := div_nonneg (sq_nonneg _) hm.le
    linarith
  · have h0 : (m - Real.sqrt x) ^ 2 / m = 0 := by linarith
    rcases div_eq_zero_iff.mp h0 with h1 | h1
    · nlinarith [sq_nonneg (m - Real.sqrt x), pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp h1]
    · exact absurd h1 hm.ne'
  · have h0 : (m - Real.sqrt x) ^ 2 / m = 0 := by rw [h]; simp
    linarith

/-- **The exponent is forced to `½`**: for `x > 1` and a tower of length `x^a`, the larger of the two costs `x^{1−a}` and
`x^a` is at least `x^{1/2}`, with equality exactly at `a = ½`. -/
theorem tower_exponent_half {x : ℝ} (hx : 1 < x) (a : ℝ) :
    x ^ (1 / 2 : ℝ) ≤ max (x ^ (1 - a)) (x ^ a) ∧ (max (x ^ (1 - a)) (x ^ a) = x ^ (1 / 2 : ℝ) ↔ a = 1 / 2) := by
  have mono : ∀ b c : ℝ, x ^ b ≤ x ^ c ↔ b ≤ c := fun b c => Real.rpow_le_rpow_left_iff hx
  refine ⟨?_, ⟨fun h => ?_, fun h => by subst h; norm_num⟩⟩
  · rcases le_total (1 / 2) a with h | h
    · exact le_max_of_le_right ((mono _ _).2 h)
    · exact le_max_of_le_left ((mono _ _).2 (by linarith))
  · have h1 : x ^ (1 - a) ≤ x ^ (1 / 2 : ℝ) := h ▸ le_max_left _ _
    have h2 : x ^ a ≤ x ^ (1 / 2 : ℝ) := h ▸ le_max_right _ _
    rw [mono] at h1 h2
    linarith

/-! ## The digest's finite fields on the ladder -/

theorem card_units_galois (g : ℕ) [Fact g.Prime] (d : ℕ) (hd : d ≠ 0) :
    Nat.card (GaloisField g d)ˣ = g ^ d - 1 := by
  classical
  have := Fintype.ofFinite (GaloisField g d)
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card g d hd]

/-- **The momentum is the general linear side**: on the ladder of a prime `g` the photon's momentum at `d ≥ 1` touches,
`g^d − 1`, is the order of `GL₁(𝔽_{g^d}) = 𝔽_{g^d}ˣ`; it is the modulus of the digest's Frobenius-orbit congruence (its
Lemma 6.4) on an orbit of length `d`. -/
theorem momentum_card_units (g : ℕ) [Fact g.Prime] (d : ℕ) (hd : d ≠ 0) :
    RH.GreenLadder.momentum g d = (Nat.card (GaloisField g d)ˣ : ℝ) := by
  have hg : 1 ≤ g := (Fact.out : g.Prime).one_lt.le
  rw [card_units_galois g d hd, Nat.cast_sub (Nat.one_le_pow _ _ hg)]
  unfold RH.GreenLadder.momentum; push_cast; ring

/-- **The energy is the unitary side**: the photon's energy at `d ≥ 1` touches, `g^d + 1`, is the number of `(g^d + 1)`-th
roots of unity in `𝔽_{g^{2d}}`, the norm-one torus `U₁(𝔽_{g^d})` (the kernel of the norm `x ↦ x^{g^d + 1}`). The digest's
theta towers are on unitary groups; at a prime inert in its CM field the local unitary group of rank one is this torus. -/
theorem energy_card_rootsOfUnity (g : ℕ) [Fact g.Prime] (d : ℕ) (hd : d ≠ 0) :
    RH.GreenLadder.energy g d = (Nat.card (rootsOfUnity (g ^ d + 1) (GaloisField g (2 * d))) : ℝ) := by
  classical
  have := Fintype.ofFinite (GaloisField g (2 * d))
  have hg : 1 ≤ g := (Fact.out : g.Prime).one_lt.le
  have hcard : Nat.card (GaloisField g (2 * d))ˣ = (g ^ d + 1) * (g ^ d - 1) := by
    rw [card_units_galois g (2 * d) (by omega)]
    have h1 : 1 ≤ g ^ d := Nat.one_le_pow _ _ hg
    zify [h1, Nat.one_le_pow (2 * d) g hg]
    ring
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField g (2 * d))ˣ)
  have hdvd : (g ^ d - 1) ∣ orderOf ζ := by rw [hζ, hcard]; exact Dvd.intro_left _ rfl
  have hne : g ^ d - 1 ≠ 0 := by
    have : 2 ≤ g := (Fact.out : g.Prime).two_le
    have : 2 ≤ g ^ d := le_trans this (Nat.le_self_pow hd g)
    omega
  have hord : orderOf (ζ ^ (g ^ d - 1)) = g ^ d + 1 := by
    rw [orderOf_pow_of_dvd hne hdvd, hζ, hcard, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hne)]
  have : NeZero (g ^ d + 1) := ⟨by omega⟩
  have hprim : IsPrimitiveRoot (ζ ^ (g ^ d - 1)) (g ^ d + 1) := hord ▸ IsPrimitiveRoot.orderOf _
  rw [hprim.card_rootsOfUnity']
  unfold RH.GreenLadder.energy; push_cast; ring

/-- **Energy times momentum is the field two touches up**: `(g^d + 1)(g^d − 1) = |𝔽_{g^{2d}}ˣ|`, the norm sequence
`1 → U₁(𝔽_{g^d}) → 𝔽_{g^{2d}}ˣ → 𝔽_{g^d}ˣ → 1` in orders. -/
theorem energy_mul_momentum_card (g : ℕ) [Fact g.Prime] (d : ℕ) (hd : d ≠ 0) :
    RH.GreenLadder.energy g d * RH.GreenLadder.momentum g d = (Nat.card (GaloisField g (2 * d))ˣ : ℝ) := by
  rw [← momentum_card_units g (2 * d) (by omega)]
  unfold RH.GreenLadder.energy RH.GreenLadder.momentum; ring

/-- **The digest's local jet capacity on the ladder**: `Σ_{i odd} p^{−i} = p/(p² − 1)` (its (6.4), (6.7)), which is `p`
over the photon's momentum at two touches, the order of `𝔽_{p²}ˣ`, the residue field of a prime inert in a quadratic
field. -/
theorem jet_capacity {p : ℝ} (hp : 1 < p) :
    HasSum (fun k : ℕ => p⁻¹ ^ (2 * k + 1)) (p / (p ^ 2 - 1)) ∧
      p / (p ^ 2 - 1) = p / RH.GreenLadder.momentum p 2 := by
  refine ⟨?_, rfl⟩
  have hp0 : 0 < p := by linarith
  have hq : p⁻¹ ^ 2 < 1 := by
    rw [inv_pow]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have h := (hasSum_geometric_of_lt_one (by positivity) hq).mul_left p⁻¹
  have e : (fun k : ℕ => p⁻¹ ^ (2 * k + 1)) = fun k => p⁻¹ * (p⁻¹ ^ 2) ^ k := by
    funext k; rw [pow_succ, pow_mul]; ring
  have hne : p ^ 2 - 1 ≠ 0 := by nlinarith
  have v : p / (p ^ 2 - 1) = p⁻¹ * (1 - p⁻¹ ^ 2)⁻¹ := by
    have h1 : 1 - p⁻¹ ^ 2 = (p ^ 2 - 1) / p ^ 2 := by field_simp
    rw [h1, inv_div]; field_simp
  rw [e, v]; exact h

end RH.DigestLinks
