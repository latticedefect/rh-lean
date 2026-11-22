import RH_ZeroSq

/-!
# The front-averaged prime sum under GRH: smoothed deep RH at the centre, counting form

`ψ₀(χ, u) = Σ_{n ≤ u} Λ(n)χ(n)` (less `u` for the principal character). Deep RH for `χ` in Conrad's counting form is
`ψ₀(χ, u) = o(√u log u)` (`RH.ExplicitPull.PsiLittleO`). GRH gives only `O(√u log² u)` (`RH.ExplicitPull.psi_grh_bound`).

Averaging over the front `u ∈ [x, 2x]`, as `RH.FrontWave` does on the tower, changes this. The outside tree's explicit formula
at the fixed height `T = x` holds for every `u` in the window. The zero sum integrates exactly,
`∫ₓ^{2x} u^ρ du = ((2x)^{ρ+1} − x^{ρ+1})/(ρ + 1)`, which gains a factor `1/|ρ + 1|`. Under GRH it is then at most
`4 x √x Σ 1/(|ρ| |ρ + 1|)`, bounded at every height (`RH.ZeroSq.zsumR_recip_sq_le`). So the front-averaged `ψ₀` is `O(√x)`,
and it satisfies deep RH's condition.
-/

set_option autoImplicit false

namespace RH.SmoothedPsi

open GlobalTheory.Mem.An Filter Topology

/-- The prime sum averaged over the front `[x, 2x]`: `(1/x) ∫ₓ^{2x} ψ₀(χ, u) du`. -/
noncomputable def avgPsi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  (1 / (x : ℂ)) * ∫ u in x..(2 * x), Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u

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

/-- **The explicit formula on the window, at the fixed height `x`**: for `x ≥ 2` and `x ≤ u ≤ 2x`,
`|ψ₀(χ, u) + Σ_{|γ| ≤ x} u^ρ/ρ| ≤ C (2 log²(2q x²) + log(2qx) + Σ_{|γ| ≤ 1} 1/|ρ|)`, from the outside tree's
`explicit_formula_closed` at `T = x`. -/
theorem window_formula : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ x u : ℝ, 2 ≤ x → x ≤ u → u ≤ 2 * x →
      ‖Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u + zsum χ 0 x (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤
        C * (2 * Real.log (2 * q * x * x) ^ 2 + Real.log (2 * q * x) + zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖)) := by
  obtain ⟨C, hC⟩ := GlobalTheory.ExplicitFormulaClosed.explicit_formula_closed
  refine ⟨|C|, abs_nonneg C, fun q _ χ hχ x u hx hxu hu2 => ?_⟩
  have e := hC q χ hχ u x hx hxu
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < u := by linarith
  have hR1 : 0 ≤ zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) := by
    rw [GlobalTheory.ExplicitFormulaRight.zsumR_eq]; exact Finset.sum_nonneg fun ρ _ => by positivity
  have hqu : 2 ≤ (q : ℝ) * u := by nlinarith
  have hqux : 4 ≤ (q : ℝ) * u * x := by nlinarith
  have hl1 : 0 ≤ Real.log (q * u * x) := Real.log_nonneg (by linarith)
  have hl2 : Real.log (q * u * x) ≤ Real.log (2 * q * x * x) :=
    Real.log_le_log (by linarith) (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q) hx0.le])
  have hl3 : 0 ≤ Real.log (q * u) := Real.log_nonneg (by linarith)
  have hl4 : Real.log (q * u) ≤ Real.log (2 * q * x) := Real.log_le_log (by linarith) (by nlinarith)
  have hsq : Real.log (q * u * x) ^ 2 ≤ Real.log (2 * q * x * x) ^ 2 := pow_le_pow_left₀ hl1 hl2 2
  have hfrac : u * Real.log (q * u * x) ^ 2 / x ≤ 2 * Real.log (2 * q * x * x) ^ 2 := by
    rw [div_le_iff₀ hx0]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * x - u) (sq_nonneg (Real.log (q * u * x))),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * x) (sub_nonneg.2 hsq)]
  have hA : 0 ≤ u * Real.log (q * u * x) ^ 2 / x + Real.log (q * u) + zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) :=
    add_nonneg (add_nonneg (div_nonneg (mul_nonneg hu0.le (sq_nonneg _)) hx0.le) hl3) hR1
  calc _ ≤ C * (u * Real.log (q * u * x) ^ 2 / x + Real.log (q * u) + zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖)) := e
    _ ≤ |C| * (u * Real.log (q * u * x) ^ 2 / x + Real.log (q * u) + zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hA
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)

/-- `zsum χ t T f` is the finite sum of `zmult χ ρ * f ρ` over the zeros with `|γ - t| ≤ T`. On the deep RH route: lets the
window's zero sum be integrated term by term. -/
theorem zsum_eq_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t T : ℝ) (f : ℂ → ℂ) :
    zsum χ t T f = ∑ ρ ∈ (GlobalTheory.ExplicitFormulaRight.zfin χ t T).toFinset, (zmult χ ρ : ℂ) * f ρ :=
  finsum_mem_eq_finite_toFinset_sum _ _

/-- The zero sum `u ↦ Σ_{|γ - t| ≤ T} u^ρ/ρ` is integrable on every interval. On the deep RH route: the zero sum that is
added to and taken from `ψ₀` in the window. -/
theorem zsum_cpow_intervalIntegrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t T a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => zsum χ t T (fun ρ => (u : ℂ) ^ ρ / ρ)) MeasureTheory.volume a b := by
  simp_rw [zsum_eq_sum]
  rw [intervalIntegrable_iff]
  refine MeasureTheory.integrable_finsetSum _ fun ρ hρ => intervalIntegrable_iff.1 ?_
  have hre : 0 < ρ.re := ((GlobalTheory.ExplicitFormulaRight.zfin χ t T).mem_toFinset.1 hρ).1
  exact ((intervalIntegral.intervalIntegrable_cpow (Or.inl hre.le)).div_const ρ).const_mul _

/-- **The zero sum integrates exactly over the window**:
`∫ₓ^{2x} Σ_{|γ| ≤ x} u^ρ/ρ du = Σ_{|γ| ≤ x} ((2x)^{ρ+1} − x^{ρ+1})/(ρ (ρ + 1))`. -/
theorem integral_zsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) (hx : 0 < x) :
    ∫ u in x..(2 * x), zsum χ 0 x (fun ρ => (u : ℂ) ^ ρ / ρ) =
      zsum χ 0 x (fun ρ => (((2 * x : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1))) := by
  have hfin := GlobalTheory.ExplicitFormulaRight.zfin χ 0 x
  simp_rw [zsum_eq_sum]
  rw [intervalIntegral.integral_finsetSum fun ρ hρ => ?_]
  · refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hre : 0 < ρ.re := (hfin.mem_toFinset.1 hρ).1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      integral_cpow (Or.inl (by linarith)), div_div, mul_comm (ρ + 1) ρ]
  · have hre : 0 < ρ.re := (hfin.mem_toFinset.1 hρ).1
    exact ((intervalIntegral.intervalIntegrable_cpow (Or.inl hre.le)).div_const ρ).const_mul _

/-- `zsumR` is monotone in its weight: `f ≤ g` on the zeros with `|γ - t| ≤ T` gives `zsumR f ≤ zsumR g`. On the deep RH
route: bounds the integrated zero sum term by term. -/
theorem zsumR_mono {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t T : ℝ) {f g : ℂ → ℝ}
    (h : ∀ ρ ∈ zerosIn χ t T, f ρ ≤ g ρ) : zsumR χ t T f ≤ zsumR χ t T g := by
  rw [GlobalTheory.ExplicitFormulaRight.zsumR_eq, GlobalTheory.ExplicitFormulaRight.zsumR_eq]
  exact Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left
    (h ρ ((GlobalTheory.ExplicitFormulaRight.zfin χ t T).mem_toFinset.1 hρ)) (Nat.cast_nonneg _)

/-- **Its size under GRH**: `|Σ_{|γ| ≤ x} ((2x)^{ρ+1} − x^{ρ+1})/(ρ (ρ + 1))| ≤ 4 x √x Σ_{|γ| ≤ x} 1/(|ρ| |ρ + 1|)`. -/
theorem norm_integrated_zsum_grh {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hG : RH.ExplicitPull.GRHChi χ)
    (x : ℝ) (hx : 0 < x) :
    ‖zsum χ 0 x (fun ρ => (((2 * x : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1)))‖ ≤
      4 * x * Real.sqrt x * zsumR χ 0 x (fun ρ => 1 / (‖ρ‖ * ‖ρ + 1‖)) := by
  have hx2 : (0 : ℝ) < 2 * x := by linarith
  refine (RH.ExplicitPull.norm_zsum_le χ 0 x _).trans ?_
  rw [← RH.ExplicitPull.zsumR_mul_const]
  refine zsumR_mono χ 0 x fun ρ hρ => ?_
  obtain ⟨h0, h1, _, hz⟩ := hρ
  have hre := hG ρ h0 h1 hz
  have hre1 : (ρ + 1).re = 3 / 2 := by rw [Complex.add_re, hre, Complex.one_re]; norm_num
  have e32 : ∀ y : ℝ, 0 < y → y ^ (3 / 2 : ℝ) = y * Real.sqrt y := by
    intro y hy
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy, Real.rpow_one, Real.sqrt_eq_rpow]
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hxs : 0 ≤ x * Real.sqrt x := mul_nonneg hx.le (Real.sqrt_nonneg x)
  have hnum : ‖((2 * x : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)‖ ≤ 4 * x * Real.sqrt x := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx2, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre1, e32 _ hx2, e32 _ hx,
      Real.sqrt_mul (by norm_num) x]
    nlinarith [mul_le_mul_of_nonneg_right hs2 hxs]
  rw [norm_div, norm_mul]
  calc _ ≤ 4 * x * Real.sqrt x / (‖ρ‖ * ‖ρ + 1‖) := by gcongr
    _ = _ := by ring

/-- **Under GRH the front-averaged prime sum is `O(√x)`**: for every primitive `χ` mod `q` with GRH and every `x ≥ 2`,
`|(1/x) ∫ₓ^{2x} ψ₀(χ, u) du| ≤ C (√x (log(3q) + 1) + log²(2q x²) + log(2qx) + q² log²(3q))`. On the deep RH route: the
smoothed counterpart of `psi_grh_bound`, with `√x` in place of `√x log² x`. -/
theorem avgPsi_grh_bound : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    RH.ExplicitPull.GRHChi χ → ∀ x : ℝ, 2 ≤ x →
      ‖avgPsi χ x‖ ≤ C * (Real.sqrt x * (Real.log (3 * q) + 1) + Real.log (2 * q * x * x) ^ 2 + Real.log (2 * q * x) +
        (q : ℝ) ^ 2 * Real.log (3 * q) ^ 2) := by
  obtain ⟨Cw, hCw, hW⟩ := window_formula
  obtain ⟨C0, hC0, hZ⟩ := RH.ZeroSq.zsumR_recip_sq_le
  obtain ⟨C2, hC2, hR⟩ := GlobalTheory.ExplicitFormulaRight.recip_bound
  refine ⟨4 * C0 + 2 * Cw + Cw * C2 + Cw, fun q _ χ hχ hG x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hint : ∫ u in x..(2 * x), Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u =
      (∫ u in x..(2 * x), (Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u +
        zsum χ 0 x (fun ρ => (u : ℂ) ^ ρ / ρ))) - ∫ u in x..(2 * x), zsum χ 0 x (fun ρ => (u : ℂ) ^ ρ / ρ) := by
    rw [intervalIntegral.integral_add (psi0_intervalIntegrable χ x (2 * x))
      (zsum_cpow_intervalIntegrable χ 0 x x (2 * x))]
    ring
  have h1 : ‖∫ u in x..(2 * x), (Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u +
        zsum χ 0 x (fun ρ => (u : ℂ) ^ ρ / ρ))‖ ≤
      Cw * (2 * Real.log (2 * q * x * x) ^ 2 + Real.log (2 * q * x) + zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖)) * x := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := 2 * x)
      (f := fun u => Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u + zsum χ 0 x (fun ρ => (u : ℂ) ^ ρ / ρ))
      (C := Cw * (2 * Real.log (2 * q * x * x) ^ 2 + Real.log (2 * q * x) + zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖)))
      (fun u hu => by
        rw [Set.uIoc_of_le (by linarith)] at hu
        exact hW q χ hχ x u hx hu.1.le hu.2)
    rwa [show |2 * x - x| = x by rw [abs_of_nonneg (by linarith)]; ring] at h
  have h2 : ‖∫ u in x..(2 * x), zsum χ 0 x (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤
      4 * x * Real.sqrt x * (C0 * (Real.log (3 * q) + 1)) := by
    rw [integral_zsum χ x hx0]
    refine (norm_integrated_zsum_grh χ hG x hx0).trans ?_
    exact mul_le_mul_of_nonneg_left (hZ q χ hχ hG x hx0.le) (by positivity)
  have hR1 := (hR q χ hχ x hx).1
  have hR10 : 0 ≤ zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) := by
    rw [GlobalTheory.ExplicitFormulaRight.zsumR_eq]; exact Finset.sum_nonneg fun ρ _ => by positivity
  have hnorm : ‖avgPsi χ x‖ = (1 / x) * ‖∫ u in x..(2 * x), Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u‖ := by
    unfold avgPsi
    rw [norm_mul, norm_div, norm_one, Complex.norm_of_nonneg hx0.le]
  have hP : ‖∫ u in x..(2 * x), Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u‖ ≤
      Cw * (2 * Real.log (2 * q * x * x) ^ 2 + Real.log (2 * q * x) + zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖)) * x +
        4 * x * Real.sqrt x * (C0 * (Real.log (3 * q) + 1)) := by
    rw [hint]; exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  rw [hnorm]
  generalize ‖∫ u in x..(2 * x), Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u‖ = N at hP ⊢
  generalize zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) = R1 at hP hR1 hR10
  have hA0 : 0 ≤ Real.log (2 * q * x * x) ^ 2 := sq_nonneg _
  have hB0 : 0 ≤ Real.log (2 * q * x) := Real.log_nonneg (by nlinarith)
  have hL0 : 0 ≤ Real.log (3 * q) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * q * x * x) ^ 2 = A at hP hA0 ⊢
  generalize Real.log (2 * q * x) = B at hP hB0 ⊢
  generalize hLd : Real.log (3 * q) = L at hP hR1 hL0 ⊢
  generalize hQd : (q : ℝ) ^ 2 * L ^ 2 = Q at hR1 ⊢
  have hQ0 : 0 ≤ Q := hQd ▸ by positivity
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hdiv : 1 / x * N ≤ Cw * (2 * A + B + R1) + 4 * Real.sqrt x * (C0 * (L + 1)) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hx0]; nlinarith
  refine hdiv.trans ?_
  nlinarith [mul_nonneg hCw hA0, mul_nonneg hCw hB0, mul_nonneg hCw hQ0, mul_nonneg hC0.le hA0,
    mul_nonneg hC0.le hB0, mul_nonneg hC0.le hQ0, mul_nonneg (mul_nonneg hCw hC2.le) hA0,
    mul_nonneg (mul_nonneg hCw hC2.le) hB0, mul_nonneg (mul_nonneg hCw hC2.le) (mul_nonneg hs (by linarith : 0 ≤ L + 1)),
    mul_nonneg hCw (mul_nonneg hs (by linarith : 0 ≤ L + 1)), mul_le_mul_of_nonneg_left hR1 hCw]

/-- **Smoothed deep RH at the centre, in counting form**: under GRH, the front-averaged prime sum satisfies Conrad's
condition, `|(1/x) ∫ₓ^{2x} ψ₀(χ, u) du| / (√x log x) → 0`. On the deep RH route: the smoothed half of deep RH for `χ`, from
GRH; the sharp half is `RH.ExplicitPull.PsiLittleO`. -/
theorem avgPsi_littleO {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) :
    Tendsto (fun x : ℝ => ‖avgPsi χ x‖ / (Real.sqrt x * Real.log x)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := avgPsi_grh_bound
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  set L := Real.log (3 * q) + 1 with hLd
  set Q := (q : ℝ) ^ 2 * Real.log (3 * q) ^ 2 with hQd
  set c := Real.log (2 * q) with hcd
  set K := 2 * c ^ 2 + c + Q with hKd
  have hc0 : 0 ≤ c := Real.log_nonneg (by linarith)
  have hQ0 : 0 ≤ Q := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hL0 : 0 ≤ L := by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 3 * q); linarith
  have hlim : Tendsto (fun x => |C| * (L / Real.log x + K / Real.sqrt x + 9 * (Real.log x ^ 2 / Real.sqrt x)))
      atTop (𝓝 0) := by
    have t1 : Tendsto (fun x => L / Real.log x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have t2 : Tendsto (fun x => K / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have t3 : Tendsto (fun x => Real.log x ^ 2 / Real.sqrt x) atTop (𝓝 0) :=
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.congr
        fun x => by rw [Real.rpow_two, Real.sqrt_eq_rpow]
    simpa using ((t1.add t2).add (t3.const_mul 9)).const_mul |C|
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg x) (Real.log_nonneg hx))
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hb := hC q χ hχ hG x (by linarith)
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hl : 1 ≤ Real.log x := by
    have h3 : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_le_log (Real.exp_pos 1) h3
  have hlog2 : Real.log (2 * q * x * x) = c + 2 * Real.log x := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]; ring
  have hlog1 : Real.log (2 * q * x) = c + Real.log x := by
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [hlog2, hlog1] at hb
  generalize ‖avgPsi χ x‖ = N at hb ⊢
  generalize Real.sqrt x = s at hb hs ⊢
  generalize Real.log x = l at hb hl ⊢
  have hP0 : 0 ≤ s * L + (c + 2 * l) ^ 2 + (c + l) + Q := by positivity
  have hb' : N ≤ |C| * (s * L + (c + 2 * l) ^ 2 + (c + l) + Q) :=
    hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hP0)
  have hsl : 0 < s * l := by positivity
  rw [div_le_iff₀ hsl]
  have hid : |C| * (L / l + K / s + 9 * (l ^ 2 / s)) * (s * l) = |C| * (s * L + l * K + 9 * l ^ 3) := by
    field_simp
  rw [hid]
  refine hb'.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C))
  nlinarith [mul_nonneg hK0 (by linarith : 0 ≤ l - 1), sq_nonneg (c - 2 * l), mul_nonneg (by linarith : (0 : ℝ) ≤ l)
    (by linarith : 0 ≤ l - 1), mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ l) (by linarith : (0 : ℝ) ≤ l))
    (by linarith : 0 ≤ l - 1)]

end RH.SmoothedPsi
