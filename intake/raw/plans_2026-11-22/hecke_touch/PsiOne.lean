import RH_SmoothedPsi

/-!
# The prime sum's first primitive under GRH

`Ψ₁(χ, u) = ∫₁^u ψ₀(χ, w) dw`. Summing the front-averaged bound `RH.SmoothedPsi.avgPsi_grh_bound` over the dyadic windows
`[u/2^{k+1}, u/2^k]` gives `Ψ₁(χ, u) = O(u^{3/2})` under GRH. The twisted prime sums at every height reduce to this bound by
integrating by parts (`RH.TwistedPsi`).
-/

set_option autoImplicit false

namespace RH.PsiOne

/-- The first primitive of the prime sum, `Ψ₁(χ, u) = ∫₁^u ψ₀(χ, w) dw`. -/
noncomputable def psiOne {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ) : ℂ :=
  ∫ w in (1 : ℝ)..u, Formalism.MainNotions.GlobalTheoryTheory.psi0 χ w

/-- For `x > 0`, `log x ≤ 4 x^{1/4}`, with `x^{1/4}` written `√√x`. -/
theorem log_le_four_sqrt_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have h1 : Real.log x = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by
    rw [Real.log_sqrt (Real.sqrt_nonneg x), Real.log_sqrt hx.le]; ring
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 hx))
  linarith

/-- **Each window under GRH**: for a primitive `χ` mod `q` with GRH there is `K₀ ≥ 0` with
`|∫ₓ^{2x} ψ₀(χ, u) du| ≤ K₀ x √x` for every `x ≥ 2`, from `RH.SmoothedPsi.avgPsi_grh_bound` at fixed `q`. -/
theorem window_integral_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ x : ℝ, 2 ≤ x →
      ‖∫ u in x..(2 * x), Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u‖ ≤ K₀ * (x * Real.sqrt x) := by
  obtain ⟨C, hC⟩ := RH.SmoothedPsi.avgPsi_grh_bound
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hL0 : 0 ≤ Real.log (3 * q) := Real.log_nonneg (by linarith)
  have hc0 : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by linarith)
  refine ⟨|C| * (Real.log (3 * q) + 1 + 2 * Real.log (2 * q) ^ 2 + 128 + Real.log (2 * q) + 4 +
    (q : ℝ) ^ 2 * Real.log (3 * q) ^ 2), by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hb := hC q χ hχ hG x hx
  have hnorm : ‖∫ u in x..(2 * x), Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u‖ =
      x * ‖RH.SmoothedPsi.avgPsi χ x‖ := by
    unfold RH.SmoothedPsi.avgPsi
    rw [norm_mul, norm_div, norm_one, Complex.norm_of_nonneg hx0.le]
    field_simp
  have hlog2 : Real.log (2 * q * x * x) = Real.log (2 * q) + 2 * Real.log x := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]; ring
  have hlog1 : Real.log (2 * q * x) = Real.log (2 * q) + Real.log x := by
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [hlog2, hlog1] at hb
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hl := log_le_four_sqrt_sqrt x hx0
  have ht2 : Real.sqrt (Real.sqrt x) ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hs1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.2 (by linarith)
  have ht1 : 1 ≤ Real.sqrt (Real.sqrt x) := Real.one_le_sqrt.2 hs1
  rw [hnorm]
  generalize ‖RH.SmoothedPsi.avgPsi χ x‖ = N at hb ⊢
  generalize Real.log x = l at hb hl hl0
  generalize Real.sqrt (Real.sqrt x) = t at hl ht2 ht1
  generalize hsd : Real.sqrt x = s at hb ht2 hs1 ⊢
  generalize Real.log (3 * q) = L at hb hL0 ⊢
  generalize Real.log (2 * q) = c at hb hc0 ⊢
  have hQ0 : 0 ≤ (q : ℝ) ^ 2 * L ^ 2 := by positivity
  generalize (q : ℝ) ^ 2 * L ^ 2 = Q at hb hQ0 ⊢
  have h1 : (c + 2 * l) ^ 2 ≤ 2 * c ^ 2 + 8 * l ^ 2 := by nlinarith [sq_nonneg (c - 2 * l)]
  have h2 : l ^ 2 ≤ 16 * s := by
    have := pow_le_pow_left₀ hl0 hl 2
    nlinarith
  have h3 : l ≤ 4 * s := by nlinarith
  have hbr0 : 0 ≤ s * (L + 1) + (c + 2 * l) ^ 2 + (c + l) + Q := by positivity
  have hbr : s * (L + 1) + (c + 2 * l) ^ 2 + (c + l) + Q ≤
      (L + 1 + 2 * c ^ 2 + 128 + c + 4 + Q) * s := by
    nlinarith [mul_nonneg (sq_nonneg c) (by linarith : 0 ≤ s - 1), mul_nonneg hc0 (by linarith : 0 ≤ s - 1),
      mul_nonneg hQ0 (by linarith : 0 ≤ s - 1)]
  have hN : N ≤ |C| * ((L + 1 + 2 * c ^ 2 + 128 + c + 4 + Q) * s) :=
    hb.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) hbr0).trans
      (mul_le_mul_of_nonneg_left hbr (abs_nonneg C)))
  calc x * N ≤ x * (|C| * ((L + 1 + 2 * c ^ 2 + 128 + c + 4 + Q) * s)) :=
        mul_le_mul_of_nonneg_left hN hx0.le
    _ = _ := by ring

/-- **Under GRH `Ψ₁(χ, u) = O(u^{3/2})`**: for a primitive `χ` with GRH there is `K` with `|Ψ₁(χ, u)| ≤ K u^{3/2}` for all
`u ≥ 1`. On the deep RH route: the one bound the twisted sums at every height need. -/
theorem psiOne_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 1 ≤ u → ‖psiOne χ u‖ ≤ K * u ^ ((3 : ℝ) / 2) := by
  obtain ⟨K₀, hK₀, hW⟩ := window_integral_bound χ hχ hG
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun w => Formalism.MainNotions.GlobalTheoryTheory.psi0 χ w)
      MeasureTheory.volume a b := RH.SmoothedPsi.psi0_intervalIntegrable χ
  have hbase : ∀ u : ℝ, 1 ≤ u → u ≤ 4 →
      ‖psiOne χ u‖ ≤ ∫ w in (1 : ℝ)..4, ‖Formalism.MainNotions.GlobalTheoryTheory.psi0 χ w‖ := by
    intro u hu1 hu4
    unfold psiOne
    refine (intervalIntegral.norm_integral_le_integral_norm hu1).trans ?_
    refine intervalIntegral.integral_mono_interval le_rfl hu1 hu4 ?_ (hI 1 4).norm
    exact Filter.Eventually.of_forall fun w => norm_nonneg _
  generalize hBd : (∫ w in (1 : ℝ)..4, ‖Formalism.MainNotions.GlobalTheoryTheory.psi0 χ w‖) = B at hbase
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hbase 1 le_rfl (by norm_num))
  have hstep : ∀ n : ℕ, ∀ u : ℝ, 1 ≤ u → u ≤ 4 * 2 ^ n → ‖psiOne χ u‖ ≤ B + K₀ * (u * Real.sqrt u) := by
    intro n
    induction n with
    | zero =>
      intro u hu1 hu4
      have h := hbase u hu1 (by simpa using hu4)
      have : 0 ≤ K₀ * (u * Real.sqrt u) := by positivity
      linarith
    | succ n ih =>
      intro u hu1 hun
      by_cases h4 : u ≤ 4
      · have h := hbase u hu1 h4
        have : 0 ≤ K₀ * (u * Real.sqrt u) := by positivity
        linarith
      · replace h4 := not_le.mp h4
        have hsplit : psiOne χ u = psiOne χ (u / 2) +
            ∫ w in (u / 2)..(2 * (u / 2)), Formalism.MainNotions.GlobalTheoryTheory.psi0 χ w := by
          unfold psiOne
          rw [show 2 * (u / 2) = u by ring]
          exact (intervalIntegral.integral_add_adjacent_intervals (hI 1 (u / 2)) (hI (u / 2) u)).symm
        have h1 := ih (u / 2) (by linarith) (by rw [pow_succ] at hun; linarith)
        have h2 := hW (u / 2) (by linarith)
        have hsq : Real.sqrt (u / 2) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
        have hmono : K₀ * (u / 2 * Real.sqrt (u / 2)) + K₀ * (u / 2 * Real.sqrt (u / 2)) ≤
            K₀ * (u * Real.sqrt u) := by
          have : u / 2 * Real.sqrt (u / 2) + u / 2 * Real.sqrt (u / 2) ≤ u * Real.sqrt u := by nlinarith
          nlinarith
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        linarith
  refine ⟨B + K₀, by positivity, fun u hu => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, u ≤ 4 * 2 ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt u (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]⟩
  have h := hstep n u hu hn
  have e32 : u ^ ((3 : ℝ) / 2) = u * Real.sqrt u := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one, Real.sqrt_eq_rpow]
  rw [e32]
  have hus : 1 ≤ u * Real.sqrt u := by
    have : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 hu
    nlinarith
  nlinarith

end RH.PsiOne
