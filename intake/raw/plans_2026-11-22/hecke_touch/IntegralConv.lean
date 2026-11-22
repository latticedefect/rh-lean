import RH_ZeroDist

/-!
# The Euler product's integral converges under GRH

At `s = ½ + it`, `J(x) = ∫₂^x ψ₀(χ, u) u^{−s−1} (s/log u + 1/log² u) du`. Bounds on `ψ₀` alone cannot make this converge: the
integrand sits at `1/(u log u)`. Under GRH it converges through the zeros' oscillation. On the dyadic windows
`[X 2^j, X 2^{j+1}]` the outside tree's explicit formula at `T = X 2^j` writes `ψ₀` as `−Σ_{|γ| < T} u^ρ/ρ` plus an error
whose integral against the weight is summable. A zero, once present, stays in every later window. Its total contribution is
one oscillating integral from some `A ≥ X` on, at most `(4|s| + 4)/(|γ − t| log X)` (`RH.ZeroDist.dirichlet_integral_bound`).
Summed with `1/|ρ|` this is at most `C/log X` (`RH.ZeroDist.zsumR_recip_dist_le`). So `J` is Cauchy.
-/

set_option autoImplicit false

namespace RH.IntegralConv

open Filter Topology RH.ZeroDist GlobalTheory.Mem.An

/-- The weight `u^{−s−1} (s/log u + 1/log² u)` at `s = ½ + it`, minus the derivative of `u^{−s}/log u`. -/
noncomputable def kw (t u : ℝ) : ℂ :=
  (u : ℂ) ^ (-(sPt t) - 1) * (sPt t / (Real.log u : ℂ) + 1 / (Real.log u : ℂ) ^ 2)

/-- The Euler product's integral `J(x) = ∫₂^x ψ₀(χ, u) k(u) du`. -/
noncomputable def Jint {q : ℕ} (χ : DirichletCharacter ℂ q) (t x : ℝ) : ℂ :=
  ∫ u in (2 : ℝ)..x, Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u * kw t u

/-- One zero's term of the window integral: `∫_A^B m(ρ) (u^ρ/ρ) k(u) du`. On the deep RH route: the zeros' part of `J`,
collected zero by zero across the windows. -/
noncomputable def zInt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (ρ : ℂ) (A B : ℝ) : ℂ :=
  ∫ u in A..B, (zmult χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ) * kw t u

/-- `ψ₀(χ, ·)` is integrable on every interval: it is a step function minus a line. -/
theorem psi0_intervalIntegrable {q : ℕ} (χ : DirichletCharacter ℂ q) (a b : ℝ) :
    IntervalIntegrable (fun u => Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u) MeasureTheory.volume a b := by
  unfold Formalism.MainNotions.GlobalTheoryTheory.psi0
  refine IntervalIntegrable.sub ?_ ?_
  · set S : ℕ → ℂ := fun k => ∑ n ∈ Finset.Icc 1 k,
      ((Formalism.MainNotions.GlobalTheoryTheory.abelian₂ n : ℝ) : ℂ) * χ (n : ZMod q) with hS
    change IntervalIntegrable (fun u : ℝ => S ⌊u⌋₊) MeasureTheory.volume a b
    rw [intervalIntegrable_iff]
    refine MeasureTheory.Measure.integrableOn_of_bounded
      (M := ∑ k ∈ Finset.range (⌊max a b⌋₊ + 1), ‖S k‖) measure_Ioc_lt_top.ne
      ((measurable_from_top (f := S)).comp (Nat.measurable_floor (R := ℝ))).aestronglyMeasurable ?_
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun u hu => ?_
    have hle : ⌊u⌋₊ ≤ ⌊max a b⌋₊ := Nat.floor_le_floor hu.2
    exact Finset.single_le_sum (f := fun k => ‖S k‖) (fun k _ => norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
  · split_ifs
    · exact Complex.continuous_ofReal.intervalIntegrable a b
    · exact intervalIntegrable_const

/-- `zsum χ t T f` is the finite sum of `zmult χ ρ * f ρ` over the zeros with `|γ - t| ≤ T`. -/
theorem zsum_eq_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t T : ℝ) (f : ℂ → ℂ) :
    zsum χ t T f = ∑ ρ ∈ (GlobalTheory.ExplicitFormulaRight.zfin χ t T).toFinset, (zmult χ ρ : ℂ) * f ρ :=
  finsum_mem_eq_finite_toFinset_sum _ _

/-- The zero sum `u ↦ Σ_{|γ - t| ≤ T} u^ρ/ρ` is integrable on every interval. -/
theorem zsum_cpow_intervalIntegrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t T a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => zsum χ t T (fun ρ => (u : ℂ) ^ ρ / ρ)) MeasureTheory.volume a b := by
  simp_rw [zsum_eq_sum]
  rw [intervalIntegrable_iff]
  refine MeasureTheory.integrable_finsetSum _ fun ρ hρ => intervalIntegrable_iff.1 ?_
  have hre : 0 < ρ.re := ((GlobalTheory.ExplicitFormulaRight.zfin χ t T).mem_toFinset.1 hρ).1
  exact ((intervalIntegral.intervalIntegrable_cpow (Or.inl hre.le)).div_const ρ).const_mul _

/-- The weight `k` is continuous on `u > 1`. -/
theorem kw_continuousOn (t : ℝ) : ContinuousOn (kw t) (Set.Ioi 1) := by
  intro u hu
  have hu1 : (1 : ℝ) < u := hu
  have hu0 : (0 : ℝ) < u := by linarith
  have h3 : (Real.log u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.log_pos hu1).ne'
  apply ContinuousAt.continuousWithinAt
  have h1 : ContinuousAt (fun u : ℝ => (u : ℂ) ^ (-(sPt t) - 1)) u :=
    Complex.continuousAt_ofReal_cpow_const u _ (Or.inr hu0.ne')
  have h2 : ContinuousAt (fun u : ℝ => (Real.log u : ℂ)) u :=
    Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hu0.ne')
  exact h1.mul ((continuousAt_const.div h2 h3).add (continuousAt_const.div (h2.pow 2) (pow_ne_zero 2 h3)))

/-- The weight `k` is continuous on every interval with both ends above `1`. -/
theorem kw_continuousOn_uIcc (t : ℝ) {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    ContinuousOn (kw t) (Set.uIcc a b) :=
  (kw_continuousOn t).mono fun _ hu => lt_of_lt_of_le (lt_min ha hb) hu.1

/-- `ψ₀(χ, u) k(u)` is integrable on every interval with both ends above `1`. -/
theorem psi0kw_intervalIntegrable {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {a b : ℝ} (ha : 1 < a)
    (hb : 1 < b) :
    IntervalIntegrable (fun u => Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u * kw t u)
      MeasureTheory.volume a b :=
  (psi0_intervalIntegrable χ a b).mul_continuousOn (kw_continuousOn_uIcc t ha hb)

/-- One zero's integrand `m(ρ) (u^ρ/ρ) k(u)` is integrable on every interval with both ends above `1`. -/
theorem zterm_intervalIntegrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (ρ : ℂ) {a b : ℝ}
    (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun u : ℝ => (zmult χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ) * kw t u) MeasureTheory.volume a b := by
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := fun h => by
    have h1 := h.1
    have h2 : (1 : ℝ) < min a b := lt_min ha hb
    exact absurd (lt_of_lt_of_le h2 h1) (by norm_num)
  exact (((intervalIntegral.intervalIntegrable_cpow (Or.inr h0)).div_const ρ).const_mul
    (zmult χ ρ : ℂ)).mul_continuousOn (kw_continuousOn_uIcc t ha hb)

/-- One zero's terms on adjacent intervals add: `zInt ρ a b + zInt ρ b c = zInt ρ a c`. -/
theorem zInt_add {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (ρ : ℂ) {a b c : ℝ} (ha : 1 < a)
    (hb : 1 < b) (hc : 1 < c) : zInt χ t ρ a b + zInt χ t ρ b c = zInt χ t ρ a c :=
  intervalIntegral.integral_add_adjacent_intervals (zterm_intervalIntegrable χ t ρ ha hb)
    (zterm_intervalIntegrable χ t ρ hb hc)

/-- The zero sum against the weight integrates term by term:
`∫_a^b (Σ_{|γ| ≤ T} u^ρ/ρ) k(u) du = Σ_{|γ| ≤ T} zInt ρ a b`. -/
theorem integral_zsum_kw {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t T : ℝ) {a b : ℝ} (ha : 1 < a)
    (hb : 1 < b) :
    ∫ u in a..b, zsum χ 0 T (fun ρ => (u : ℂ) ^ ρ / ρ) * kw t u =
      ∑ ρ ∈ (GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).toFinset, zInt χ t ρ a b := by
  simp_rw [zsum_eq_sum, Finset.sum_mul]
  exact intervalIntegral.integral_finsetSum fun ρ _ => zterm_intervalIntegrable χ t ρ ha hb

/-- `|k(u)| ≤ (|s| + 1) u^{−3/2}` for `u ≥ 3`. -/
theorem norm_kw_le (t : ℝ) {u : ℝ} (hu : 3 ≤ u) : ‖kw t u‖ ≤ (‖sPt t‖ + 1) * u ^ (-(3 / 2) : ℝ) := by
  have hu0 : 0 < u := by linarith
  have hl : 1 ≤ Real.log u := by
    have h3 : Real.exp 1 ≤ u := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_le_log (Real.exp_pos 1) h3
  have hre : (-(sPt t) - 1).re = -(3 / 2) := by simp [sPt]; norm_num
  have hlc : ‖(Real.log u : ℂ)‖ = Real.log u := Complex.norm_of_nonneg (by linarith)
  have hw : ‖sPt t / (Real.log u : ℂ) + 1 / (Real.log u : ℂ) ^ 2‖ ≤ ‖sPt t‖ + 1 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, hlc]; exact div_le_self (norm_nonneg _) hl
    · rw [norm_div, norm_one, norm_pow, hlc, div_le_one (by positivity)]; nlinarith
  unfold kw
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, hre, mul_comm]
  exact mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg hu0.le _)

/-- `log² u ≤ 64 u^{1/4}` for `u ≥ 1`. -/
theorem log_sq_le {u : ℝ} (hu : 1 ≤ u) : Real.log u ^ 2 ≤ 64 * u ^ (1 / 4 : ℝ) := by
  have hu0 : 0 < u := by linarith
  have h := Real.log_le_rpow_div hu0.le (by norm_num : (0 : ℝ) < 1 / 8)
  have h' : Real.log u ≤ 8 * u ^ (1 / 8 : ℝ) := by
    have : u ^ (1 / 8 : ℝ) / (1 / 8) = 8 * u ^ (1 / 8 : ℝ) := by ring
    linarith
  have hsq : (u ^ (1 / 8 : ℝ)) ^ 2 = u ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  nlinarith [pow_le_pow_left₀ (Real.log_nonneg hu) h' 2]

/-- **The explicit formula's error against the weight, pointwise on a window**: if
`|ψ₀(χ, u) + Σ_{|γ| ≤ T} u^ρ/ρ| ≤ C (u log²(quT)/T + log(qu) + R₁)` for `2 ≤ T ≤ u`, then for `max(q, 3) ≤ A ≤ u ≤ 2A`,
`|(ψ₀(χ, u) + Σ_{|γ| ≤ A} u^ρ/ρ) k(u)| ≤ 64 |C| (|s| + 1)(20 + R₁) u^{−5/4}`. -/
theorem err_pointwise {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) {C : ℝ}
    (hC : ∀ u T : ℝ, 2 ≤ T → T ≤ u →
      ‖Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u + zsum χ 0 T (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤
        C * (u * Real.log (q * u * T) ^ 2 / T + Real.log (q * u) + zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖)))
    {A u : ℝ} (hA : max (q : ℝ) 3 ≤ A) (hAu : A ≤ u) (hu : u ≤ 2 * A) :
    ‖(Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u + zsum χ 0 A (fun ρ => (u : ℂ) ^ ρ / ρ)) * kw t u‖ ≤
      64 * |C| * (‖sPt t‖ + 1) * (20 + zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖)) * u ^ (-(5 / 4) : ℝ) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqA : (q : ℝ) ≤ A := le_trans (le_max_left _ _) hA
  have hA3 : (3 : ℝ) ≤ A := le_trans (le_max_right _ _) hA
  have hu3 : (3 : ℝ) ≤ u := hA3.trans hAu
  have hu0 : (0 : ℝ) < u := by linarith
  have hqu : (q : ℝ) ≤ u := hqA.trans hAu
  have hR1 : 0 ≤ zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) := by
    rw [GlobalTheory.ExplicitFormulaRight.zsumR_eq]; exact Finset.sum_nonneg fun ρ _ => by positivity
  have hl : 1 ≤ Real.log u := by
    have h3 : Real.exp 1 ≤ u := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_le_log (Real.exp_pos 1) h3
  have e := hC u A (by linarith) hAu
  have hk := norm_kw_le t hu3
  have hlog8 := log_sq_le (by linarith : (1 : ℝ) ≤ u)
  have hpow : u ^ (1 / 4 : ℝ) * u ^ (-(3 / 2) : ℝ) = u ^ (-(5 / 4) : ℝ) := by
    rw [← Real.rpow_add hu0]; norm_num
  have hu3' : Real.log (u ^ 3) = 3 * Real.log u := by rw [Real.log_pow]; norm_num
  have hu2' : Real.log (u ^ 2) = 2 * Real.log u := by rw [Real.log_pow]; norm_num
  have hl3 : Real.log (q * u * A) ≤ 3 * Real.log u := by
    rw [← hu3']
    refine Real.log_le_log (by positivity) ?_
    calc (q : ℝ) * u * A ≤ u * u * u := by gcongr
      _ = u ^ 3 := by ring
  have hl30 : 0 ≤ Real.log (q * u * A) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hq (by linarith)) (by linarith))
  have hl2 : Real.log (q * u) ≤ 2 * Real.log u := by
    rw [← hu2']
    refine Real.log_le_log (by positivity) ?_
    calc (q : ℝ) * u ≤ u * u := by gcongr
      _ = u ^ 2 := by ring
  have hl20 : 0 ≤ Real.log (q * u) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith))
  generalize hW : Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u + zsum χ 0 A (fun ρ => (u : ℂ) ^ ρ / ρ) = W at e
  generalize zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) = R1 at e hR1 ⊢
  generalize Real.log (q * u * A) = L3 at e hl3 hl30
  generalize Real.log (q * u) = L2 at e hl2 hl20
  generalize Real.log u = l at hl hlog8 hl3 hl2
  have hsq : L3 ^ 2 ≤ 9 * l ^ 2 := by nlinarith
  have hfrac : u * L3 ^ 2 / A ≤ 18 * l ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul hu hsq (sq_nonneg _) (by linarith), sq_nonneg l]
  have hl1 : 1 ≤ l ^ 2 := by nlinarith
  have hll : l ≤ l ^ 2 := by nlinarith
  have hbr : u * L3 ^ 2 / A + L2 + R1 ≤ (20 + R1) * l ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl1 hR1]
  have hbr0 : 0 ≤ u * L3 ^ 2 / A + L2 + R1 := by
    have : 0 ≤ u * L3 ^ 2 / A := div_nonneg (mul_nonneg hu0.le (sq_nonneg _)) (by linarith)
    linarith
  have hP : ‖W‖ ≤ |C| * ((20 + R1) * (64 * u ^ (1 / 4 : ℝ))) :=
    e.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) hbr0).trans (mul_le_mul_of_nonneg_left
      (hbr.trans (mul_le_mul_of_nonneg_left hlog8 (by linarith))) (abs_nonneg C)))
  rw [norm_mul]
  calc ‖W‖ * ‖kw t u‖ ≤ (|C| * ((20 + R1) * (64 * u ^ (1 / 4 : ℝ)))) * ((‖sPt t‖ + 1) * u ^ (-(3 / 2) : ℝ)) :=
        mul_le_mul hP hk (norm_nonneg _) (by positivity)
    _ = 64 * |C| * (‖sPt t‖ + 1) * (20 + R1) * (u ^ (1 / 4 : ℝ) * u ^ (-(3 / 2) : ℝ)) := by ring
    _ = _ := by rw [hpow]

/-- **One window**: for a primitive `χ` there is `K ≥ 0` such that for `max(q, 3) ≤ A ≤ B ≤ 2A`,
`∫_A^B ψ₀ k = e − Σ_{|γ| ≤ A} zInt ρ A B` with `|e| ≤ 4K (A^{−1/4} − B^{−1/4})`, from the outside tree's explicit formula at
height `A`. -/
theorem window_step {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (t : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A B : ℝ, max (q : ℝ) 3 ≤ A → A ≤ B → B ≤ 2 * A →
      ∃ e : ℂ, ‖e‖ ≤ 4 * K * (A ^ (-(1 / 4) : ℝ) - B ^ (-(1 / 4) : ℝ)) ∧
        ∫ u in A..B, Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u * kw t u =
          e - ∑ ρ ∈ (GlobalTheory.ExplicitFormulaRight.zfin χ 0 A).toFinset, zInt χ t ρ A B := by
  obtain ⟨C, hC⟩ := GlobalTheory.ExplicitFormulaClosed.explicit_formula_closed
  have hR1 : 0 ≤ zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) := by
    rw [GlobalTheory.ExplicitFormulaRight.zsumR_eq]; exact Finset.sum_nonneg fun ρ _ => by positivity
  refine ⟨64 * |C| * (‖sPt t‖ + 1) * (20 + zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖)), by positivity,
    fun A B hA hAB hB => ?_⟩
  have hA3 : (3 : ℝ) ≤ A := le_trans (le_max_right _ _) hA
  have hA1 : (1 : ℝ) < A := by linarith
  have hB1 : (1 : ℝ) < B := by linarith
  have hPZ : IntervalIntegrable (fun u => (Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u +
      zsum χ 0 A (fun ρ => (u : ℂ) ^ ρ / ρ)) * kw t u) MeasureTheory.volume A B :=
    ((psi0_intervalIntegrable χ A B).add (zsum_cpow_intervalIntegrable χ 0 A A B)).mul_continuousOn
      (kw_continuousOn_uIcc t hA1 hB1)
  have hZ : IntervalIntegrable (fun u => zsum χ 0 A (fun ρ => (u : ℂ) ^ ρ / ρ) * kw t u)
      MeasureTheory.volume A B :=
    (zsum_cpow_intervalIntegrable χ 0 A A B).mul_continuousOn (kw_continuousOn_uIcc t hA1 hB1)
  have h0 : (0 : ℝ) ∉ Set.uIcc A B := by
    rw [Set.uIcc_of_le hAB]; intro h; linarith [h.1]
  refine ⟨∫ u in A..B, (Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u +
      zsum χ 0 A (fun ρ => (u : ℂ) ^ ρ / ρ)) * kw t u, ?_, ?_⟩
  · have hg : IntervalIntegrable (fun u : ℝ => 64 * |C| * (‖sPt t‖ + 1) *
        (20 + zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖)) * u ^ (-(5 / 4) : ℝ)) MeasureTheory.volume A B :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul _
    refine (intervalIntegral.norm_integral_le_of_norm_le hAB (MeasureTheory.ae_of_all _ fun u hu =>
      err_pointwise χ t (hC q χ hχ) hA hu.1.le (hu.2.trans hB)) hg).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, h0⟩),
      show (-(5 / 4) : ℝ) + 1 = -(1 / 4) by norm_num]
    ring
  · rw [← integral_zsum_kw χ t A hA1 hB1, ← intervalIntegral.integral_sub hPZ hZ]
    refine intervalIntegral.integral_congr fun u _ => ?_
    ring

/-- **One zero's term under GRH**: for a zero `ρ` with `L(½ + it, χ) ≠ 0` and `3 ≤ X ≤ A ≤ B`,
`|zInt ρ A B| ≤ m(ρ) (4|s| + 4)/log X · 1/(|ρ| |γ − t|)`, by `RH.ZeroDist.dirichlet_integral_bound` at `α = γ − t`. -/
theorem norm_zInt_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hG : RH.ExplicitPull.GRHChi χ) (t : ℝ)
    (hz : DirichletCharacter.LFunction χ (sPt t) ≠ 0) {T X A B : ℝ} (ρ : ℂ) (hρ : ρ ∈ zerosIn χ 0 T)
    (hX : 3 ≤ X) (hXA : X ≤ A) (hAB : A ≤ B) :
    ‖zInt χ t ρ A B‖ ≤ (zmult χ ρ : ℝ) * ((4 * ‖sPt t‖ + 4) / Real.log X * (1 / (‖ρ‖ * |ρ.im - t|))) := by
  obtain ⟨h0, h1, _, hL⟩ := hρ
  have hre := hG ρ h0 h1 hL
  have hα : ρ.im - t ≠ 0 := by
    intro h
    apply hz
    have hρs : ρ = sPt t := by
      apply Complex.ext
      · simp [sPt, hre]
      · simp [sPt]; linarith
    rw [← hρs]; exact hL
  have hρ0 : ρ ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have hA3 : 3 ≤ A := hX.trans hXA
  have hexp : ρ + (-(sPt t) - 1) = ((ρ.im - t : ℝ) : ℂ) * Complex.I - 1 := by
    apply Complex.ext
    · simp [sPt, hre]; norm_num
    · simp [sPt]; ring
  have hint : zInt χ t ρ A B = ((zmult χ ρ : ℂ) / ρ) * ∫ u in A..B,
      (u : ℂ) ^ (((ρ.im - t : ℝ) : ℂ) * Complex.I - 1) * (sPt t / (Real.log u : ℂ) + 1 / (Real.log u : ℂ) ^ 2) := by
    unfold zInt
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hAB] at hu
    have hu0 : (0 : ℝ) < u := by linarith [hu.1]
    have hc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu0.ne'
    simp only [kw]
    rw [← hexp, Complex.cpow_add _ _ hc]
    ring
  have hD := dirichlet_integral_bound (ρ.im - t) hα (sPt t) hA3 hAB
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlXA : Real.log X ≤ Real.log A := Real.log_le_log (by linarith) hXA
  have hαpos : 0 < |ρ.im - t| := abs_pos.2 hα
  have hρn : 0 < ‖ρ‖ := norm_pos_iff.2 hρ0
  have e : (zmult χ ρ : ℝ) * ((4 * ‖sPt t‖ + 4) / Real.log X * (1 / (‖ρ‖ * |ρ.im - t|))) =
      (zmult χ ρ : ℝ) / ‖ρ‖ * ((4 * ‖sPt t‖ + 4) / (|ρ.im - t| * Real.log X)) := by
    field_simp
  rw [hint, norm_mul, norm_div, Complex.norm_natCast, e]
  refine (mul_le_mul_of_nonneg_left hD (by positivity)).trans ?_
  gcongr

/-- **The zeros' part under GRH**: with `Σ_{|γ| ≤ T} 1/(|ρ| |γ − t|) ≤ Z` at every height, `T ≥ 0`, `3 ≤ X` and every
`A ρ ∈ [X, Y]`, `|Σ_{|γ| ≤ T} zInt ρ (A ρ) Y| ≤ (4|s| + 4) Z / log X`. -/
theorem norm_sum_zInt_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hG : RH.ExplicitPull.GRHChi χ) (t : ℝ)
    (hz : DirichletCharacter.LFunction χ (sPt t) ≠ 0) {Z : ℝ}
    (hZ : ∀ T : ℝ, 0 ≤ T → zsumR χ 0 T (fun ρ => 1 / (‖ρ‖ * |ρ.im - t|)) ≤ Z) {T X Y : ℝ} (hT : 0 ≤ T)
    (hX : 3 ≤ X) (A : ℂ → ℝ) (hA : ∀ ρ, X ≤ A ρ ∧ A ρ ≤ Y) :
    ‖∑ ρ ∈ (GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).toFinset, zInt χ t ρ (A ρ) Y‖ ≤
      (4 * ‖sPt t‖ + 4) / Real.log X * Z := by
  have hc : 0 ≤ (4 * ‖sPt t‖ + 4) / Real.log X := div_nonneg (by positivity) (Real.log_nonneg (by linarith))
  refine (norm_sum_le _ _).trans ?_
  calc ∑ ρ ∈ (GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).toFinset, ‖zInt χ t ρ (A ρ) Y‖
      ≤ ∑ ρ ∈ (GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).toFinset,
          (zmult χ ρ : ℝ) * ((4 * ‖sPt t‖ + 4) / Real.log X * (1 / (‖ρ‖ * |ρ.im - t|))) :=
        Finset.sum_le_sum fun ρ hρ => norm_zInt_le χ hG t hz ρ
          ((GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).mem_toFinset.1 hρ) hX (hA ρ).1 (hA ρ).2
    _ = (4 * ‖sPt t‖ + 4) / Real.log X * zsumR χ 0 T (fun ρ => 1 / (‖ρ‖ * |ρ.im - t|)) := by
        rw [← RH.ExplicitPull.zsumR_mul_const, GlobalTheory.ExplicitFormulaRight.zsumR_eq]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hZ T hT) hc

/-- **The windows, glued**: if every window `[A, B]` with `X ≤ A ≤ B ≤ 2A` has
`∫_A^B ψ₀ k = e − Σ_{|γ| ≤ A} zInt ρ A B` with `|e| ≤ 4K (A^{−1/4} − B^{−1/4})`, then for `X ≤ Y ≤ X 2^m`,
`∫_X^Y ψ₀ k = e − Σ_{|γ| ≤ T} zInt ρ (A ρ) Y` with `|e| ≤ 4K (X^{−1/4} − Y^{−1/4})`, some `0 ≤ T ≤ Y`, and every
`A ρ ∈ [X, Y]`: a zero, once present, is integrated from the start of its first window to `Y`. -/
theorem windows_glue {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t K X : ℝ) (hX : 3 ≤ X)
    (hW : ∀ A B : ℝ, X ≤ A → A ≤ B → B ≤ 2 * A →
      ∃ e : ℂ, ‖e‖ ≤ 4 * K * (A ^ (-(1 / 4) : ℝ) - B ^ (-(1 / 4) : ℝ)) ∧
        ∫ u in A..B, Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u * kw t u =
          e - ∑ ρ ∈ (GlobalTheory.ExplicitFormulaRight.zfin χ 0 A).toFinset, zInt χ t ρ A B) :
    ∀ m : ℕ, ∀ Y : ℝ, X ≤ Y → Y ≤ X * 2 ^ m → ∃ e : ℂ, ∃ T : ℝ, ∃ A : ℂ → ℝ,
      ‖e‖ ≤ 4 * K * (X ^ (-(1 / 4) : ℝ) - Y ^ (-(1 / 4) : ℝ)) ∧ 0 ≤ T ∧ T ≤ Y ∧ (∀ ρ, X ≤ A ρ ∧ A ρ ≤ Y) ∧
      ∫ u in X..Y, Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u * kw t u =
        e - ∑ ρ ∈ (GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).toFinset, zInt χ t ρ (A ρ) Y := by
  classical
  intro m
  induction m with
  | zero =>
    intro Y hXY hY
    have hYX : Y = X := le_antisymm (by simpa using hY) hXY
    subst hYX
    refine ⟨0, 0, fun _ => Y, by simp, le_rfl, by linarith, fun _ => ⟨le_rfl, le_rfl⟩, ?_⟩
    simp [zInt]
  | succ m ih =>
    intro Y hXY hY
    by_cases hYm : Y ≤ X * 2 ^ m
    · exact ih Y hXY hYm
    rw [not_le] at hYm
    have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have hXY' : X ≤ X * 2 ^ m := le_mul_of_one_le_right (by linarith) h2m
    have hY2 : Y ≤ 2 * (X * 2 ^ m) := by rw [pow_succ] at hY; linarith
    obtain ⟨e, T, A, he, hT0, hTY, hA, hG⟩ := ih (X * 2 ^ m) hXY' le_rfl
    obtain ⟨e', he', hG'⟩ := hW (X * 2 ^ m) Y hXY' hYm.le hY2
    refine ⟨e + e', X * 2 ^ m, fun ρ => if ρ ∈ (GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).toFinset then A ρ
      else X * 2 ^ m, (norm_add_le _ _).trans (by linarith), by linarith, hYm.le, ?_, ?_⟩
    · intro ρ
      dsimp only
      split_ifs
      · exact ⟨(hA ρ).1, (hA ρ).2.trans hYm.le⟩
      · exact ⟨hXY', hYm.le⟩
    · have hsub : (GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).toFinset ⊆
          (GlobalTheory.ExplicitFormulaRight.zfin χ 0 (X * 2 ^ m)).toFinset :=
        Set.Finite.toFinset_subset_toFinset.2 fun ρ ⟨h0, h1, hT, hL⟩ => ⟨h0, h1, hT.trans hTY, hL⟩
      have h1 : (1 : ℝ) < X := by linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (psi0kw_intervalIntegrable χ t h1 (by linarith : (1 : ℝ) < X * 2 ^ m))
        (psi0kw_intervalIntegrable χ t (by linarith : (1 : ℝ) < X * 2 ^ m) (by linarith : (1 : ℝ) < Y)), hG, hG']
      have hpt : ∀ ρ ∈ (GlobalTheory.ExplicitFormulaRight.zfin χ 0 (X * 2 ^ m)).toFinset,
          zInt χ t ρ (if ρ ∈ (GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).toFinset then A ρ else X * 2 ^ m) Y =
            (if ρ ∈ (GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).toFinset then zInt χ t ρ (A ρ) (X * 2 ^ m)
              else 0) + zInt χ t ρ (X * 2 ^ m) Y := by
        intro ρ _
        split_ifs
        · exact (zInt_add χ t ρ (by linarith [(hA ρ).1]) (by linarith) (by linarith)).symm
        · ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]
      ring

/-- **The Euler product's integral converges under GRH**: for a primitive `χ` with GRH and `L(½ + it, χ) ≠ 0`, `J(x)` has a
limit. On the deep RH route: the integral part of the Euler product at `½ + it`, from GRH; what remains is the boundary term. -/
theorem Jint_tendsto {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) (t : ℝ) (hz : DirichletCharacter.LFunction χ (sPt t) ≠ 0) :
    ∃ J : ℂ, Tendsto (Jint χ t) atTop (𝓝 J) := by
  obtain ⟨K, hK0, hKW⟩ := window_step χ hχ t
  obtain ⟨Z, -, hZ⟩ := zsumR_recip_dist_le χ hχ hG t hz
  have key : ∀ X Y : ℝ, max (q : ℝ) 3 ≤ X → X ≤ Y →
      ‖∫ u in X..Y, Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u * kw t u‖ ≤
        4 * K * X ^ (-(1 / 4) : ℝ) + (4 * ‖sPt t‖ + 4) / Real.log X * Z := by
    intro X Y hX hXY
    have hX3 : (3 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (Y / X) (by norm_num : (1 : ℝ) < 2)
    have hYm : Y ≤ X * 2 ^ m := by
      rw [div_lt_iff₀ (by linarith)] at hm; linarith
    obtain ⟨e, T, A, he, hT0, -, hA, hEq⟩ := windows_glue χ t K X hX3
      (fun A B hA hAB hB => hKW A B (hX.trans hA) hAB hB) m Y hXY hYm
    rw [hEq]
    have hs := norm_sum_zInt_le χ hG t hz hZ hT0 hX3 A hA
    have hY0 : 0 ≤ Y ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg (by linarith) _
    refine (norm_sub_le _ _).trans ?_
    nlinarith [mul_nonneg hK0 hY0]
  have hB : Tendsto (fun X : ℝ => 4 * K * X ^ (-(1 / 4) : ℝ) + (4 * ‖sPt t‖ + 4) / Real.log X * Z) atTop
      (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (4 * K)
    have h2 := ((tendsto_const_nhds (x := 4 * ‖sPt t‖ + 4)).div_atTop Real.tendsto_log_atTop).mul_const Z
    simpa using h1.add h2
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN1, hN2⟩ := ((hB.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (max (q : ℝ) 3))).exists
  refine ⟨N, fun n hn => ?_⟩
  have hN3 : (3 : ℝ) ≤ N := le_trans (le_max_right _ _) hN2
  rw [dist_eq_norm]
  unfold Jint
  rw [intervalIntegral.integral_interval_sub_left
    (psi0kw_intervalIntegrable χ t (by norm_num) (by linarith : (1 : ℝ) < n))
    (psi0kw_intervalIntegrable χ t (by norm_num) (by linarith : (1 : ℝ) < N))]
  exact lt_of_le_of_lt (key N n hN2 hn) hN1

end RH.IntegralConv
