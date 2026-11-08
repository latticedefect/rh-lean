import Mathlib

/-!
# The pair bending law (V68c)

The touchdown law (`re_zeta_deriv2_div_deriv`) says that at a simple zero ON the critical line the bending
`b = ζ''/ζ'` has `Re b = -2 Re (Γ_ℝ'/Γ_ℝ)`. Here the same law is proved for the mirror pair `ρ, ρ* = 1 - conj ρ` of ANY
simple zero in the critical strip:

  `Re b(ρ) + Re b(ρ*) = -2 (Re (Γ_ℝ'/Γ_ℝ)(ρ) + Re (Γ_ℝ'/Γ_ℝ)(ρ*))`.

On the line `ρ* = ρ` and this is the touchdown law. Ingredients:
* `deriv_completed_one_sub`, `deriv2_completed_one_sub`: `Λ'(1 - w) = -Λ'(w)`, `Λ''(1 - w) = Λ''(w)` (from `Λ(1 - s) = Λ(s)`).
* `deriv_completed_conj`, `deriv2_completed_conj`: `Λ'(conj w) = conj Λ'(w)`, `Λ''(conj w) = conj Λ''(w)`.
* `completed_bend_split`: at a simple zero, `Λ''/Λ' = 2 Γ_ℝ'/Γ_ℝ + ζ''/ζ'`.
So `Λ''/Λ'` at `ρ*` is `-conj` of its value at `ρ`, its real parts cancel in the sum, and only the lens is left.

* **`pair_bending_law`**, and **`pair_bends_clockwise`**: from height 7 on the pair's total bending is negative (lens bound), so
  at least one member of every mirror pair bends clockwise.
-/

open Complex Real Set Filter Topology ComplexConjugate

namespace Generations

/-- `Λ'(1 - w) = -Λ'(w)` for every `w`. -/
lemma deriv_completed_one_sub (w : ℂ) :
    deriv completedRiemannZeta (1 - w) = -deriv completedRiemannZeta w := by
  have h : (fun s => completedRiemannZeta (1 - s)) = completedRiemannZeta := by
    funext s; exact completedRiemannZeta_one_sub s
  have e := deriv_comp_const_sub (f := completedRiemannZeta) (a := 1) (x := w)
  rw [h] at e
  rw [e, neg_neg]

/-- `Λ''(1 - w) = Λ''(w)` for every `w`. -/
lemma deriv2_completed_one_sub (w : ℂ) :
    deriv (deriv completedRiemannZeta) (1 - w) = deriv (deriv completedRiemannZeta) w := by
  have h : deriv completedRiemannZeta = fun s => -deriv completedRiemannZeta (1 - s) := by
    funext s; rw [deriv_completed_one_sub s, neg_neg]
  have e : deriv (deriv completedRiemannZeta) w = deriv (deriv completedRiemannZeta) (1 - w) := by
    conv_lhs => rw [h]
    rw [show (fun s => -deriv completedRiemannZeta (1 - s)) = -(fun s => deriv completedRiemannZeta (1 - s)) from rfl,
      deriv.neg, deriv_comp_const_sub, neg_neg]
  exact e.symm

/-- `Λ(conj s) = conj Λ(s)` on `Re s > 0`, `s ≠ 1`. -/
lemma completed_conj {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    completedRiemannZeta (conj s) = conj (completedRiemannZeta s) := by
  have hc : 0 < (conj s).re := by simpa using hs
  rw [completed_eq_Gammaℝ_mul hc, completed_eq_Gammaℝ_mul hs, Gammaℝ_conj, riemannZeta_conj h1, map_mul]

lemma pb_isOpen : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton

lemma pb_conj_mem {w : ℂ} (hw : 0 < w.re) (h1 : w ≠ 1) : conj w ∈ {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
  ⟨by simpa using hw, by intro h; apply h1; simpa using congrArg conj h⟩

lemma pb_ne_zero {w : ℂ} (hw : 0 < w.re) : w ≠ 0 := by intro h; rw [h] at hw; simp at hw

/-- `Λ'(conj w) = conj Λ'(w)`. -/
lemma deriv_completed_conj {w : ℂ} (hw : 0 < w.re) (h1 : w ≠ 1) :
    deriv completedRiemannZeta (conj w) = conj (deriv completedRiemannZeta w) := by
  have hcc := (differentiableAt_completedZeta (pb_ne_zero hw) h1).hasDerivAt.conj_conj
  have hev : (conj ∘ completedRiemannZeta ∘ conj) =ᶠ[𝓝 (conj w)] completedRiemannZeta := by
    filter_upwards [pb_isOpen.mem_nhds (pb_conj_mem hw h1)] with z hz
    simp only [Function.comp_apply]
    rw [completed_conj hz.1 hz.2, Complex.conj_conj]
  exact (hcc.congr_of_eventuallyEq hev.symm).deriv

/-- `Λ''(conj w) = conj Λ''(w)`. -/
lemma deriv2_completed_conj {w : ℂ} (hw : 0 < w.re) (h1 : w ≠ 1) :
    deriv (deriv completedRiemannZeta) (conj w) = conj (deriv (deriv completedRiemannZeta) w) := by
  have hcc := (loop_analyticAt_completed (pb_ne_zero hw) h1).deriv.differentiableAt.hasDerivAt.conj_conj
  have hev : (conj ∘ deriv completedRiemannZeta ∘ conj) =ᶠ[𝓝 (conj w)] deriv completedRiemannZeta := by
    filter_upwards [pb_isOpen.mem_nhds (pb_conj_mem hw h1)] with z hz
    simp only [Function.comp_apply]
    rw [deriv_completed_conj hz.1 hz.2, Complex.conj_conj]
  exact (hcc.congr_of_eventuallyEq hev.symm).deriv

/-- At a zero of ζ in `Re s > 0`: `Λ' = Γ_ℝ ζ'`. -/
lemma completed_deriv_at_zero {ρ : ℂ} (hs : 0 < ρ.re) (h1 : ρ ≠ 1) (hz : riemannZeta ρ = 0) :
    deriv completedRiemannZeta ρ = Gammaℝ ρ * deriv riemannZeta ρ := by
  rw [(loop_deriv_completed_eventuallyEq hs h1).eq_of_nhds, hz, mul_zero, zero_add]

/-- At a simple zero of ζ in `Re s > 0`: `Λ''/Λ' = 2 Γ_ℝ'/Γ_ℝ + ζ''/ζ'`. -/
lemma completed_bend_split {ρ : ℂ} (hs : 0 < ρ.re) (h1 : ρ ≠ 1) (hz : riemannZeta ρ = 0)
    (hz' : deriv riemannZeta ρ ≠ 0) :
    deriv (deriv completedRiemannZeta) ρ / deriv completedRiemannZeta ρ =
      2 * (deriv Gammaℝ ρ / Gammaℝ ρ) + deriv (deriv riemannZeta) ρ / deriv riemannZeta ρ := by
  have hG : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have aG := loop_analyticAt_Gammaℝ hs
  have aZ := loop_analyticAt_zeta h1
  have hΛ' := completed_deriv_at_zero hs h1 hz
  have hΛ'' : deriv (deriv completedRiemannZeta) ρ =
      deriv (deriv Gammaℝ) ρ * riemannZeta ρ + deriv Gammaℝ ρ * deriv riemannZeta ρ +
        (deriv Gammaℝ ρ * deriv riemannZeta ρ + Gammaℝ ρ * deriv (deriv riemannZeta) ρ) := by
    rw [(loop_deriv_completed_eventuallyEq hs h1).deriv_eq]
    have d1 : HasDerivAt (fun z => deriv Gammaℝ z * riemannZeta z)
        (deriv (deriv Gammaℝ) ρ * riemannZeta ρ + deriv Gammaℝ ρ * deriv riemannZeta ρ) ρ :=
      aG.deriv.differentiableAt.hasDerivAt.mul aZ.differentiableAt.hasDerivAt
    have d2 : HasDerivAt (fun z => Gammaℝ z * deriv riemannZeta z)
        (deriv Gammaℝ ρ * deriv riemannZeta ρ + Gammaℝ ρ * deriv (deriv riemannZeta) ρ) ρ :=
      aG.differentiableAt.hasDerivAt.mul aZ.deriv.differentiableAt.hasDerivAt
    exact (d1.add d2).deriv
  rw [hz, mul_zero, zero_add] at hΛ''
  rw [hΛ', hΛ'']
  field_simp
  ring

/-- **The pair bending law.** For a simple zero `ρ` in the critical strip, its mirror `ρ* = 1 - conj ρ` is a simple zero
too, and `Re b(ρ) + Re b(ρ*) = -2 (Re (Γ_ℝ'/Γ_ℝ)(ρ) + Re (Γ_ℝ'/Γ_ℝ)(ρ*))`, `b = ζ''/ζ'`. -/
theorem pair_bending_law {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hz' : deriv riemannZeta ρ ≠ 0) :
    riemannZeta (1 - conj ρ) = 0 ∧ deriv riemannZeta (1 - conj ρ) ≠ 0 ∧
      (deriv (deriv riemannZeta) ρ / deriv riemannZeta ρ).re +
        (deriv (deriv riemannZeta) (1 - conj ρ) / deriv riemannZeta (1 - conj ρ)).re =
      -2 * ((deriv Gammaℝ ρ / Gammaℝ ρ).re + (deriv Gammaℝ (1 - conj ρ) / Gammaℝ (1 - conj ρ)).re) := by
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h1; simp at h1
  have hs0 : 0 < (1 - conj ρ).re := by simp; linarith
  have hs1 : (1 - conj ρ) ≠ 1 := by
    intro h
    have : conj ρ = 0 := by linear_combination -h
    exact pb_ne_zero h0 (by simpa using congrArg conj this)
  have hzs : riemannZeta (1 - conj ρ) = 0 := zero_mirror hz h0 h1
  -- `Λ'` and `Λ''` at the mirror point
  have hd1 : deriv completedRiemannZeta (1 - conj ρ) = -conj (deriv completedRiemannZeta ρ) := by
    rw [deriv_completed_one_sub, deriv_completed_conj h0 hρ1]
  have hd2 : deriv (deriv completedRiemannZeta) (1 - conj ρ) = conj (deriv (deriv completedRiemannZeta) ρ) := by
    rw [deriv2_completed_one_sub, deriv2_completed_conj h0 hρ1]
  have hΛ'0 : deriv completedRiemannZeta ρ ≠ 0 := by
    rw [completed_deriv_at_zero h0 hρ1 hz]; exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos h0) hz'
  have hzs' : deriv riemannZeta (1 - conj ρ) ≠ 0 := by
    intro h
    have e := completed_deriv_at_zero hs0 hs1 hzs
    rw [h, mul_zero, hd1, neg_eq_zero, map_eq_zero] at e
    exact hΛ'0 e
  refine ⟨hzs, hzs', ?_⟩
  have sρ := completed_bend_split h0 hρ1 hz hz'
  have ss := completed_bend_split hs0 hs1 hzs hzs'
  have hmir : deriv (deriv completedRiemannZeta) (1 - conj ρ) / deriv completedRiemannZeta (1 - conj ρ) =
      -conj (deriv (deriv completedRiemannZeta) ρ / deriv completedRiemannZeta ρ) := by
    rw [hd1, hd2, map_div₀, div_neg]
  have eρ : (deriv (deriv riemannZeta) ρ / deriv riemannZeta ρ).re =
      (deriv (deriv completedRiemannZeta) ρ / deriv completedRiemannZeta ρ).re -
        2 * (deriv Gammaℝ ρ / Gammaℝ ρ).re := by
    rw [sρ]; simp [Complex.mul_re]
  have es : (deriv (deriv riemannZeta) (1 - conj ρ) / deriv riemannZeta (1 - conj ρ)).re =
      -(deriv (deriv completedRiemannZeta) ρ / deriv completedRiemannZeta ρ).re -
        2 * (deriv Gammaℝ (1 - conj ρ) / Gammaℝ (1 - conj ρ)).re := by
    have := congrArg Complex.re ss
    rw [hmir, Complex.neg_re, Complex.conj_re, Complex.add_re] at this
    have e2 : (2 * (deriv Gammaℝ (1 - conj ρ) / Gammaℝ (1 - conj ρ))).re =
        2 * (deriv Gammaℝ (1 - conj ρ) / Gammaℝ (1 - conj ρ)).re := by simp [Complex.mul_re]
    rw [e2] at this
    linarith
  rw [eρ, es]
  ring

/-- **Every mirror pair bends clockwise in total.** From height 7 on, the two bendings of a simple zero `ρ` in the strip
and of its mirror `1 - conj ρ` sum to at most `-2 log (t/2π) + 4/t² < 0`; so at least one of them bends clockwise
(`Re b < 0`). -/
theorem pair_bends_clockwise {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (ht : 7 ≤ ρ.im)
    (hz' : deriv riemannZeta ρ ≠ 0) :
    (deriv (deriv riemannZeta) ρ / deriv riemannZeta ρ).re +
        (deriv (deriv riemannZeta) (1 - conj ρ) / deriv riemannZeta (1 - conj ρ)).re ≤
      -2 * (Real.log (ρ.im / (2 * π)) - 2 / ρ.im ^ 2) ∧
    (deriv (deriv riemannZeta) ρ / deriv riemannZeta ρ).re +
        (deriv (deriv riemannZeta) (1 - conj ρ) / deriv riemannZeta (1 - conj ρ)).re < 0 := by
  obtain ⟨-, -, hlaw⟩ := pair_bending_law hz h0 h1 hz'
  have ht1 : 1 ≤ ρ.im := by linarith
  have eρ : ρ = (ρ.re : ℂ) + ρ.im * I := (Complex.re_add_im ρ).symm
  have es : 1 - conj ρ = ((1 - ρ.re : ℝ) : ℂ) + ρ.im * I := by
    apply Complex.ext <;> simp
  have l1 := lens_re_logDeriv_ge ht1 h0 (by linarith)
  have l2 := lens_re_logDeriv_ge (σ := 1 - ρ.re) ht1 (by linarith) (by linarith)
  rw [← eρ] at l1
  rw [← es] at l2
  have hpos := lens_bound_pos ht
  have e2 : 2 / ρ.im ^ 2 = 2 * (1 / ρ.im ^ 2) := by ring
  constructor <;> linarith

end Generations
