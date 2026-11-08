import Mathlib

/-!
# The curl rule (V55e)

Along a vertical line `Re s = σ` the trail's heading is the direction of `f(σ + it)`. A *heading lift* on `[a, b]` is a
continuous real `φ` with `v τ = ‖v τ‖ · e^{iφ(τ)}`.

* `headingLift_turn_eq`: any two heading lifts have the same turning `φ b - φ a` (integer-valued continuous functions on
  an interval are constant). So the turning is a property of the drawing alone.
* `vertical_sub`: on `Re s = σ`, `s - ρ = (σ - β) + i(t - γ)`.
* `curl_rule`: if `v τ = (∏_j ((d_j) + i(τ - τ_j))) · e^{h(τ)}` with all `d_j ≠ 0` and `h` continuous, every heading lift
  turns by `Σ_j [arctan((b-τ_j)/d_j) - arctan((a-τ_j)/d_j)] + (Im h b - Im h a)`.
* `curl_rule_vertical`: the same for a trail `f(σ + it) = ∏_j (s - ρ_j) · e^{H(s)}` with no zero on the line:
  zero `ρ_j = β_j + iγ_j` contributes `arctan((b-γ_j)/(σ-β_j)) - arctan((a-γ_j)/(σ-β_j))`.
* `arctanTurn_mem_Ioo_pos` / `_neg`: a zero to the LEFT of the line (`β < σ`) turns the trail counterclockwise by an
  amount in `(0, π)`; a zero to the RIGHT (`β > σ`) clockwise, in `(-π, 0)`.
* `tendsto_arctanTurn_left` / `_right`: as the line approaches the zero (`σ → β`), with the zero inside the window, the
  turn tends to `+π` (zero on the left) and `-π` (zero on the right): a full counterclockwise half-turn versus a clockwise
  curl.
-/

open Complex Real Set Filter Topology

namespace Generations

/-- `φ` is a continuous heading lift of `v` on `[a, b]`. -/
def IsHeadingLift (v : ℝ → ℂ) (φ : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContinuousOn φ (Icc a b) ∧ ∀ τ ∈ Icc a b, v τ = (‖v τ‖ : ℂ) * exp (φ τ * I)

/-- Two lifts of the same nonvanishing drawing differ by an integer multiple of `2π` at each point. -/
lemma lift_sub_eq_int {v : ℝ → ℂ} {φ ψ : ℝ → ℝ} {a b : ℝ} (hv : ∀ τ ∈ Icc a b, v τ ≠ 0)
    (hφ : IsHeadingLift v φ a b) (hψ : IsHeadingLift v ψ a b) :
    ∀ τ ∈ Icc a b, ∃ n : ℤ, φ τ - ψ τ = n * (2 * π) := by
  intro τ hτ
  have h1 := hφ.2 τ hτ
  have h2 := hψ.2 τ hτ
  have hn : (‖v τ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hv τ hτ)
  have he : exp (φ τ * I) = exp (ψ τ * I) := by
    have := h1.symm.trans h2
    exact mul_left_cancel₀ hn this
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

/-- **The turning is well defined:** any two heading lifts of a nonvanishing drawing turn by the same amount. -/
theorem headingLift_turn_eq {v : ℝ → ℂ} {φ ψ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hv : ∀ τ ∈ Icc a b, v τ ≠ 0) (hφ : IsHeadingLift v φ a b) (hψ : IsHeadingLift v ψ a b) :
    φ b - φ a = ψ b - ψ a := by
  set g : ℝ → ℝ := fun τ => (φ τ - ψ τ) / (2 * π) with hg
  have hπ : (2 * π) ≠ 0 := by positivity
  have hgc : ContinuousOn g (Icc a b) := (hφ.1.sub hψ.1).div_const _
  have hint : ∀ τ ∈ Icc a b, ∃ n : ℤ, g τ = n := by
    intro τ hτ
    obtain ⟨n, hn⟩ := lift_sub_eq_int hv hφ hψ τ hτ
    exact ⟨n, by rw [hg]; simp only; rw [hn]; field_simp⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  obtain ⟨na, hna⟩ := hint a ha
  obtain ⟨nb, hnb⟩ := hint b hb
  have hab_eq : na = nb := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : ((na : ℝ) + 1 / 2) ∈ Icc (g a) (g b) := by
        rw [hna, hnb]
        have : (na : ℝ) + 1 ≤ nb := by exact_mod_cast hlt
        constructor <;> linarith
      obtain ⟨c, hc, hgc'⟩ := intermediate_value_Icc hab hgc hmem
      obtain ⟨nc, hnc⟩ := hint c hc
      rw [hnc] at hgc'
      have : (2 * nc : ℝ) = 2 * na + 1 := by linarith
      have : 2 * nc = 2 * na + 1 := by exact_mod_cast this
      omega
    · have hmem : ((nb : ℝ) + 1 / 2) ∈ Icc (g b) (g a) := by
        rw [hna, hnb]
        have : (nb : ℝ) + 1 ≤ na := by exact_mod_cast hgt
        constructor <;> linarith
      obtain ⟨c, hc, hgc'⟩ := intermediate_value_Icc' hab hgc hmem
      obtain ⟨nc, hnc⟩ := hint c hc
      rw [hnc] at hgc'
      have : (2 * nc : ℝ) = 2 * nb + 1 := by linarith
      have : 2 * nc = 2 * nb + 1 := by exact_mod_cast this
      omega
  have hgab : g a = g b := by rw [hna, hnb, hab_eq]
  simp only [hg] at hgab
  field_simp at hgab
  linarith

/-- Polar form of one linear factor: `d + iτ = ‖d + iτ‖ · e^{i(arctan(τ/d) + π[d<0])}` for `d ≠ 0`. -/
lemma linear_polar {d : ℝ} (hd : d ≠ 0) (τ : ℝ) :
    ((d : ℂ) + τ * I) =
      (‖(d : ℂ) + τ * I‖ : ℂ) * exp (((Real.arctan (τ / d) + if d < 0 then π else 0 : ℝ) : ℂ) * I) := by
  set x : ℝ := τ / d with hx
  have hτ : τ = d * x := by rw [hx]; field_simp
  have hs : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hnorm : ‖(d : ℂ) + τ * I‖ = |d| * Real.sqrt (1 + x ^ 2) := by
    rw [Complex.norm_add_mul_I, hτ]
    rw [show d ^ 2 + (d * x) ^ 2 = d ^ 2 * (1 + x ^ 2) by ring, Real.sqrt_mul (sq_nonneg d),
      Real.sqrt_sq_eq_abs]
  have hexp : exp ((Real.arctan x : ℂ) * I) = (((1 : ℝ) / Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) +
      ((x / Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan, Real.sin_arctan]
  rw [hnorm]
  have hsc : ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  split_ifs with hneg
  · have habs : |d| = -d := abs_of_neg hneg
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, hexp, Complex.exp_pi_mul_I, Complex.ofReal_mul, habs, hτ]
    push_cast
    field_simp
  · have habs : |d| = d := abs_of_nonneg (not_lt.mp hneg)
    rw [add_zero, hexp, Complex.ofReal_mul, habs, hτ]
    push_cast
    field_simp

/-- The angle of the linear factor `d + i(τ - τ₀)`. -/
noncomputable def linAngle (d τ₀ τ : ℝ) : ℝ := Real.arctan ((τ - τ₀) / d) + if d < 0 then π else 0

/-- **The curl rule (finite product).** -/
theorem curl_rule {ι : Type*} (S : Finset ι) (d τ₀ : ι → ℝ) (hd : ∀ j ∈ S, d j ≠ 0)
    {h : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hh : ContinuousOn h (Icc a b)) {φ : ℝ → ℝ}
    (hφ : IsHeadingLift (fun τ => (∏ j ∈ S, ((d j : ℂ) + (τ - τ₀ j) * I)) * exp (h τ)) φ a b) :
    φ b - φ a = (∑ j ∈ S, (Real.arctan ((b - τ₀ j) / d j) - Real.arctan ((a - τ₀ j) / d j))) +
      ((h b).im - (h a).im) := by
  set v : ℝ → ℂ := fun τ => (∏ j ∈ S, ((d j : ℂ) + (τ - τ₀ j) * I)) * exp (h τ) with hvdef
  set ψ : ℝ → ℝ := fun τ => (∑ j ∈ S, linAngle (d j) (τ₀ j) τ) + (h τ).im with hψdef
  have hfac : ∀ j ∈ S, ∀ τ : ℝ, ((d j : ℂ) + (τ - τ₀ j) * I) =
      (‖(d j : ℂ) + (τ - τ₀ j) * I‖ : ℂ) * exp ((linAngle (d j) (τ₀ j) τ : ℂ) * I) := by
    intro j hj τ
    have := linear_polar (hd j hj) (τ - τ₀ j)
    push_cast at this ⊢
    rw [linAngle]; push_cast
    exact this
  have hfacne : ∀ j ∈ S, ∀ τ : ℝ, ((d j : ℂ) + (τ - τ₀ j) * I) ≠ 0 := by
    intro j hj τ h0
    have := congrArg Complex.re h0
    simp at this
    exact hd j hj this
  have hvne : ∀ τ ∈ Icc a b, v τ ≠ 0 := by
    intro τ _
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j hj => hfacne j hj τ)) (exp_ne_zero _)
  have hlift : IsHeadingLift v ψ a b := by
    refine ⟨?_, ?_⟩
    · refine ContinuousOn.add ?_ (Complex.continuous_im.comp_continuousOn hh)
      refine continuousOn_finset_sum S (fun j _ => ?_)
      exact Continuous.continuousOn (by unfold linAngle; fun_prop)
    · intro τ _
      have hprod : (∏ j ∈ S, ((d j : ℂ) + (τ - τ₀ j) * I)) =
          (∏ j ∈ S, (‖(d j : ℂ) + (τ - τ₀ j) * I‖ : ℂ)) *
            exp ((∑ j ∈ S, linAngle (d j) (τ₀ j) τ : ℝ) * I) := by
        rw [Finset.prod_congr rfl (fun j hj => hfac j hj τ), Finset.prod_mul_distrib]
        congr 1
        push_cast
        rw [Finset.sum_mul, Complex.exp_sum]
      have hh' : exp (h τ) = (Real.exp (h τ).re : ℂ) * exp (((h τ).im : ℂ) * I) := by
        conv_lhs => rw [← Complex.re_add_im (h τ)]
        rw [Complex.exp_add, Complex.ofReal_exp]
      have hnv : (‖v τ‖ : ℂ) =
          (∏ j ∈ S, (‖(d j : ℂ) + (τ - τ₀ j) * I‖ : ℂ)) * (Real.exp (h τ).re : ℂ) := by
        simp only [hvdef, norm_mul, norm_prod, Complex.norm_exp]
        push_cast; ring
      simp only [hvdef] at hnv ⊢
      rw [hnv, hprod, hh', hψdef]
      push_cast
      rw [add_mul, Complex.exp_add]
      ring
  rw [headingLift_turn_eq hab hvne hφ hlift, hψdef]
  simp only [linAngle]
  rw [← sub_add_sub_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

/-- On the vertical line `Re s = σ`: `s - ρ = (σ - β) + i(t - γ)`. -/
lemma vertical_sub (σ t β γ : ℝ) :
    ((σ : ℂ) + t * I) - ((β : ℂ) + γ * I) = ((σ - β : ℝ) : ℂ) + (t - γ) * I := by
  push_cast; ring

/-- **The curl rule along a vertical line.** If near the window `f(s) = ∏_j (s - ρ_j) · e^{H(s)}` with no `ρ_j` on the line
`Re s = σ`, then every heading lift of the trail `t ↦ f(σ + it)` turns by
`Σ_j [arctan((b - γ_j)/(σ - β_j)) - arctan((a - γ_j)/(σ - β_j))] + (Im H(σ+ib) - Im H(σ+ia))`. -/
theorem curl_rule_vertical {ι : Type*} (S : Finset ι) (β γ : ι → ℝ) {σ a b : ℝ} (hβ : ∀ j ∈ S, β j ≠ σ)
    (hab : a ≤ b) {f H : ℂ → ℂ} (hH : ContinuousOn (fun t : ℝ => H (σ + t * I)) (Icc a b))
    (hf : ∀ t ∈ Icc a b, f (σ + t * I) =
      (∏ j ∈ S, (((σ : ℂ) + t * I) - ((β j : ℂ) + γ j * I))) * exp (H (σ + t * I)))
    {φ : ℝ → ℝ} (hφ : IsHeadingLift (fun t : ℝ => f (σ + t * I)) φ a b) :
    φ b - φ a = (∑ j ∈ S, (Real.arctan ((b - γ j) / (σ - β j)) - Real.arctan ((a - γ j) / (σ - β j)))) +
      ((H (σ + b * I)).im - (H (σ + a * I)).im) := by
  have hd : ∀ j ∈ S, (σ - β j) ≠ 0 := fun j hj => sub_ne_zero.mpr (hβ j hj).symm
  have hφ' : IsHeadingLift (fun τ => (∏ j ∈ S, (((σ - β j : ℝ) : ℂ) + (τ - γ j) * I)) *
      exp (H (σ + τ * I))) φ a b := by
    refine ⟨hφ.1, fun τ hτ => ?_⟩
    have h1 := hφ.2 τ hτ
    have h2 := hf τ hτ
    simp only [vertical_sub] at h2
    beta_reduce
    rw [← h2]; exact h1
  exact curl_rule S (fun j => σ - β j) γ hd hab hH hφ'

/-- The turn contributed by one zero over the window `[a, b]`. -/
noncomputable def arctanTurn (d τ₀ a b : ℝ) : ℝ := Real.arctan ((b - τ₀) / d) - Real.arctan ((a - τ₀) / d)

/-- A zero to the LEFT of the line (`d = σ - β > 0`) turns the trail counterclockwise, by less than `π`. -/
theorem arctanTurn_mem_Ioo_pos {d τ₀ a b : ℝ} (hd : 0 < d) (hab : a < b) :
    arctanTurn d τ₀ a b ∈ Ioo 0 π := by
  have hlt : (a - τ₀) / d < (b - τ₀) / d := div_lt_div_of_pos_right (by linarith) hd
  have h1 := Real.arctan_lt_pi_div_two ((b - τ₀) / d)
  have h2 := Real.neg_pi_div_two_lt_arctan ((a - τ₀) / d)
  exact ⟨sub_pos.mpr (Real.arctan_strictMono hlt), by unfold arctanTurn; linarith⟩

/-- A zero to the RIGHT of the line (`d = σ - β < 0`) turns the trail clockwise, by less than `π`. -/
theorem arctanTurn_mem_Ioo_neg {d τ₀ a b : ℝ} (hd : d < 0) (hab : a < b) :
    arctanTurn d τ₀ a b ∈ Ioo (-π) 0 := by
  have hlt : (b - τ₀) / d < (a - τ₀) / d := (div_lt_div_right_of_neg hd).mpr (by linarith)
  have h1 := Real.arctan_lt_pi_div_two ((a - τ₀) / d)
  have h2 := Real.neg_pi_div_two_lt_arctan ((b - τ₀) / d)
  exact ⟨by unfold arctanTurn; linarith, sub_neg.mpr (Real.arctan_strictMono hlt)⟩

/-- **Line approaching a zero from its right side** (zero on the left, `d → 0⁺`), zero inside the window:
the turn tends to `+π`. -/
theorem tendsto_arctanTurn_left {τ₀ a b : ℝ} (ha : a < τ₀) (hb : τ₀ < b) :
    Tendsto (fun d => arctanTurn d τ₀ a b) (𝓝[>] 0) (𝓝 π) := by
  have hinv : Tendsto (fun d : ℝ => d⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hB : Tendsto (fun d : ℝ => (b - τ₀) / d) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using hinv.const_mul_atTop (sub_pos.mpr hb)
  have hA : Tendsto (fun d : ℝ => (a - τ₀) / d) (𝓝[>] 0) atBot := by
    simpa [div_eq_mul_inv] using hinv.const_mul_atTop_of_neg (sub_neg.mpr ha)
  have := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hB).sub
    ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hA)
  have hπ : π / 2 - -(π / 2) = π := by ring
  rw [hπ] at this
  exact this.congr (fun d => by simp [arctanTurn])

/-- **Line approaching a zero from its left side** (zero on the right, `d → 0⁻`), zero inside the window:
the turn tends to `-π` (a clockwise curl). -/
theorem tendsto_arctanTurn_right {τ₀ a b : ℝ} (ha : a < τ₀) (hb : τ₀ < b) :
    Tendsto (fun d => arctanTurn d τ₀ a b) (𝓝[<] 0) (𝓝 (-π)) := by
  have hinv : Tendsto (fun d : ℝ => d⁻¹) (𝓝[<] 0) atBot := tendsto_inv_nhdsLT_zero
  have hB : Tendsto (fun d : ℝ => (b - τ₀) / d) (𝓝[<] 0) atBot := by
    simpa [div_eq_mul_inv] using hinv.const_mul_atBot (sub_pos.mpr hb)
  have hA : Tendsto (fun d : ℝ => (a - τ₀) / d) (𝓝[<] 0) atTop := by
    simpa [div_eq_mul_inv] using hinv.const_mul_atBot_of_neg (sub_neg.mpr ha)
  have := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hB).sub
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hA)
  have hπ : -(π / 2) - π / 2 = -π := by ring
  rw [hπ] at this
  exact this.congr (fun d => by simp [arctanTurn])

end Generations
