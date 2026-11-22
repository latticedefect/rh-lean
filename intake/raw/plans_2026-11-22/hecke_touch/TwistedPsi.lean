import RH_PsiOne
import RH_GRHWire

/-!
# The front-averaged prime sum at every height: smoothed deep RH on the whole critical line, counting form

At the height `t` the prime sum is twisted by the clock `n^{−it}`: `Σ_{n ≤ x} Λ(n) χ(n) n^{−it}`, less the pole's part
`∫₁^x u^{−it} du` for the principal character (`psi0t`). Deep RH at `½ + it` in Conrad's counting form asks it to be
`o(√x log x)`.

Partial summation writes it through the untwisted `ψ₀` (`psi0t_eq`, checked numerically to `10⁻²⁹` before it was stated):
`psi0t(x) = x^{−it} ψ₀(x) + it ∫₁^x ψ₀(u) u^{−it−1} du + [χ = 1]`.
Integrating by parts against `Ψ₁ = ∫ ψ₀ = O(u^{3/2})` (`RH.PsiOne.psiOne_bound`) bounds the inner integral by
`O((1 + |t|) √v)` and the front average of `psi0t` over `[x, 2x]` by `O((1 + |t|)² √x)`. So under GRH, at every height, the
front-averaged twisted sum meets Conrad's condition. With `RH.GRHWire` this holds from `EveryCharacter`, and so from the
outside construction's two inputs.
-/

set_option autoImplicit false

namespace RH.TwistedPsi

open Filter Topology Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc

/-- The clock at height `t`: `u^{−it}`. -/
noncomputable def clk (t u : ℝ) : ℂ := (u : ℂ) ^ (-((t : ℂ) * Complex.I))

open Classical in
/-- **The prime sum at height `t`**: `Σ_{n ≤ x} Λ(n) χ(n) n^{−it}`, less `∫₁^x u^{−it} du` for the principal character. -/
noncomputable def psi0t {q : ℕ} (χ : DirichletCharacter ℂ q) (t x : ℝ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) * clk t n) -
    (if χ = 1 then ∫ u in (1 : ℝ)..x, clk t u else 0)

/-- `u ↦ u^r` has derivative `r u^{r−1}` at every `u > 0`. -/
theorem hasDerivAt_ofReal_cpow {r : ℂ} {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ r) (r * (u : ℂ) ^ (r - 1)) u := by
  have h := ((hasDerivAt_id (u : ℂ)).cpow_const (c := r) (Complex.ofReal_mem_slitPlane.2 hu)).comp_ofReal
  simpa using h

/-- `u ↦ u^r` is continuous on every set of positive reals. -/
theorem continuousOn_ofReal_cpow (r : ℂ) {s : Set ℝ} (hs : ∀ u ∈ s, 0 < u) :
    ContinuousOn (fun y : ℝ => (y : ℂ) ^ r) s :=
  fun u hu => (hasDerivAt_ofReal_cpow (r := r) (hs u hu)).continuousAt.continuousWithinAt

/-- The clock has derivative `−it u^{−it} / u` at every `u > 0`. -/
theorem hasDerivAt_clk (t : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (clk t) (-((t : ℂ) * Complex.I) * (clk t u / u)) u := by
  have h := hasDerivAt_ofReal_cpow (r := -((t : ℂ) * Complex.I)) hu
  rwa [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.2 hu.ne'), Complex.cpow_one] at h

/-- A sum over `Icc 0 n` of terms vanishing at `0` is the sum over `Icc 1 n`. -/
theorem sum_Icc_zero_eq (g : ℕ → ℂ) (hg : g 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, g k = ∑ k ∈ Finset.Icc 1 n, g k := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le n), Finset.sum_cons, hg, zero_add, ← Finset.Icc_add_one_left_eq_Ioc,
    zero_add]

open Classical in
/-- **Partial summation**: `psi0t(x) = x^{−it} ψ₀(x) + it ∫₁^x ψ₀(u) u^{−it} / u du + [χ = 1]` for `x ≥ 1`. -/
theorem psi0t_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (t x : ℝ) (hx : 1 ≤ x) :
    psi0t χ t x = clk t x * GlobalTheoryTheory.psi0 χ x +
      ((t : ℂ) * Complex.I) * (∫ u in (1 : ℝ)..x, GlobalTheoryTheory.psi0 χ u * (clk t u / u)) +
      (if χ = 1 then 1 else 0) := by
  have hx0 : 0 < x := by linarith
  set c : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) with hc
  have hc0 : c 0 = 0 := by simp [hc]
  set S : ℝ → ℂ := fun u => ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k with hS
  have hpos : ∀ u ∈ Set.uIcc 1 x, 0 < u := fun u hu => by
    rw [Set.uIcc_of_le hx] at hu; linarith [hu.1]
  have hcont : ContinuousOn (fun u : ℝ => clk t u / u) (Set.uIcc 1 x) :=
    (continuousOn_ofReal_cpow _ hpos).div Complex.continuous_ofReal.continuousOn
      fun u hu => Complex.ofReal_ne_zero.2 (hpos u hu).ne'
  have habel := sum_mul_eq_sub_integral_mul₀ c hc0 x (f := clk t)
    (fun u hu => (hasDerivAt_clk t (by linarith [hu.1] : (0 : ℝ) < u)).differentiableAt)
    (by
      have h1 : ContinuousOn (fun u : ℝ => -((t : ℂ) * Complex.I) * (clk t u / u)) (Set.Icc 1 x) :=
        continuousOn_const.mul (by rw [← Set.uIcc_of_le hx]; exact hcont)
      exact h1.integrableOn_Icc.congr_fun
        (fun u hu => ((hasDerivAt_clk t (by linarith [hu.1] : (0 : ℝ) < u)).deriv).symm) measurableSet_Icc)
  rw [sum_Icc_zero_eq _ (by simp [hc0]), sum_Icc_zero_eq _ hc0, ← intervalIntegral.integral_of_le hx] at habel
  have hint : ∫ u in (1 : ℝ)..x, deriv (clk t) u * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k =
      -((t : ℂ) * Complex.I) * ∫ u in (1 : ℝ)..x, S u * (clk t u / u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [(hasDerivAt_clk t (hpos u hu)).deriv, sum_Icc_zero_eq _ hc0]
    ring
  rw [hint] at habel
  have hsum : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) * clk t n) =
      clk t x * S x + ((t : ℂ) * Complex.I) * ∫ u in (1 : ℝ)..x, S u * (clk t u / u) := by
    rw [show (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) * clk t n) =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, clk t k * c k from Finset.sum_congr rfl fun k _ => by rw [hc]; ring, habel]
    ring
  unfold psi0t
  rw [hsum]
  by_cases h : χ = 1
  · have hp : ∀ u, GlobalTheoryTheory.psi0 χ u = S u - u := by
      intro u; unfold GlobalTheoryTheory.psi0; rw [if_pos h]
    have hi1 : IntervalIntegrable (fun u => GlobalTheoryTheory.psi0 χ u * (clk t u / u)) MeasureTheory.volume 1 x :=
      (RH.SmoothedPsi.psi0_intervalIntegrable χ 1 x).mul_continuousOn hcont
    have hi2 : IntervalIntegrable (clk t) MeasureTheory.volume 1 x :=
      (continuousOn_ofReal_cpow _ hpos).intervalIntegrable
    have e1 : ∫ u in (1 : ℝ)..x, S u * (clk t u / u) =
        (∫ u in (1 : ℝ)..x, GlobalTheoryTheory.psi0 χ u * (clk t u / u)) + ∫ u in (1 : ℝ)..x, clk t u := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hpos u hu).ne'
      simp only [hp u]
      field_simp
      ring
    have hne : -((t : ℂ) * Complex.I) + 1 ≠ 0 := by
      intro e; have := congrArg Complex.re e; simp at this
    have e2 : ∫ u in (1 : ℝ)..x, clk t u =
        ((x : ℂ) ^ (-((t : ℂ) * Complex.I) + 1) - 1) / (-((t : ℂ) * Complex.I) + 1) := by
      unfold clk
      rw [integral_cpow (Or.inl (by simp)), Complex.ofReal_one, Complex.one_cpow]
    have e3 : clk t x * x = (x : ℂ) ^ (-((t : ℂ) * Complex.I) + 1) := by
      unfold clk; rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hx0.ne'), Complex.cpow_one]
    have hB : ((x : ℂ) ^ (-((t : ℂ) * Complex.I) + 1) - 1) / (-((t : ℂ) * Complex.I) + 1) *
        (-((t : ℂ) * Complex.I) + 1) = (x : ℂ) ^ (-((t : ℂ) * Complex.I) + 1) - 1 := div_mul_cancel₀ _ hne
    rw [if_pos h, if_pos h, hp x, e1, e2]
    linear_combination e3 - hB
  · have hp : ∀ u, GlobalTheoryTheory.psi0 χ u = S u := by
      intro u; unfold GlobalTheoryTheory.psi0; rw [if_neg h, sub_zero]
    simp only [hp, if_neg h, sub_zero, add_zero]

/-- `ψ₀(χ, ·)` is measurable. -/
theorem psi0_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Measurable (fun u => GlobalTheoryTheory.psi0 χ u) := by
  unfold GlobalTheoryTheory.psi0
  refine Measurable.sub ?_ ?_
  · exact (measurable_from_top (f := fun k : ℕ => ∑ n ∈ Finset.Icc 1 k,
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q))).comp (Nat.measurable_floor (R := ℝ))
  · split_ifs
    · exact Complex.measurable_ofReal
    · exact measurable_const

/-- `ψ₀(χ, ·)` is right-continuous at every `x ≥ 0`. -/
theorem psi0_continuousWithinAt_Ioi {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousWithinAt (fun u => GlobalTheoryTheory.psi0 χ u) (Set.Ioi x) x := by
  unfold GlobalTheoryTheory.psi0
  refine ContinuousWithinAt.sub ?_ ?_
  · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
    filter_upwards [Ioo_mem_nhdsGT (Nat.lt_floor_add_one x)] with w hw
    rw [(Nat.floor_eq_iff (by linarith [hw.1])).2 ⟨(Nat.floor_le hx).trans hw.1.le, hw.2⟩]
  · split_ifs
    · exact Complex.continuous_ofReal.continuousWithinAt
    · exact continuousWithinAt_const

/-- `Ψ₁(χ, ·)` has right derivative `ψ₀(χ, x)` at every `x ≥ 0`. -/
theorem psiOne_hasDerivWithinAt {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (RH.PsiOne.psiOne χ) (GlobalTheoryTheory.psi0 χ x) (Set.Ioi x) x := by
  have h := intervalIntegral.integral_hasDerivWithinAt_right (a := 1) (b := x) (s := Set.Ici x) (t := Set.Ioi x)
    (RH.SmoothedPsi.psi0_intervalIntegrable χ 1 x)
    (psi0_measurable χ).aestronglyMeasurable.stronglyMeasurableAtFilter
    (psi0_continuousWithinAt_Ioi χ hx)
  exact h.mono Set.Ioi_subset_Ici_self

/-- `Ψ₁(χ, 1) = 0`. -/
theorem psiOne_one {q : ℕ} (χ : DirichletCharacter ℂ q) : RH.PsiOne.psiOne χ 1 = 0 :=
  intervalIntegral.integral_same

/-- **By parts against `Ψ₁`**: for `0 < a ≤ b`,
`∫ₐᵇ u^r ψ₀(u) du = b^r Ψ₁(b) − a^r Ψ₁(a) − ∫ₐᵇ r u^{r−1} Ψ₁(u) du`. -/
theorem integral_cpow_mul_psi0 {q : ℕ} (χ : DirichletCharacter ℂ q) (r : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, (u : ℂ) ^ r * GlobalTheoryTheory.psi0 χ u =
      (b : ℂ) ^ r * RH.PsiOne.psiOne χ b - (a : ℂ) ^ r * RH.PsiOne.psiOne χ a -
        ∫ u in a..b, (r * (u : ℂ) ^ (r - 1)) * RH.PsiOne.psiOne χ u := by
  have hpos : ∀ u ∈ Set.uIcc a b, 0 < u := fun u hu => by
    rw [Set.uIcc_of_le hab] at hu; linarith [hu.1]
  refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (u := fun u : ℝ => (u : ℂ) ^ r) (v := RH.PsiOne.psiOne χ)
    (continuousOn_ofReal_cpow r hpos) ?_ ?_ ?_ ?_ (RH.SmoothedPsi.psi0_intervalIntegrable χ a b)
  · exact (intervalIntegral.continuous_primitive
      (fun a b => RH.SmoothedPsi.psi0_intervalIntegrable χ a b) 1).continuousOn
  · intro u hu
    rw [min_eq_left hab, max_eq_right hab] at hu
    exact (hasDerivAt_ofReal_cpow (by linarith [hu.1])).hasDerivWithinAt
  · intro u hu
    rw [min_eq_left hab, max_eq_right hab] at hu
    exact psiOne_hasDerivWithinAt χ (by linarith [hu.1])
  · exact (continuousOn_const.mul (continuousOn_ofReal_cpow (r - 1) hpos)).intervalIntegrable

/-- For `y > 0`, `y^{3/2} = y √y`. -/
theorem rpow_three_halves {y : ℝ} (hy : 0 < y) : y ^ ((3 : ℝ) / 2) = y * Real.sqrt y := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy, Real.rpow_one, Real.sqrt_eq_rpow]

/-- **The inner integral under GRH**: `|∫₁^v ψ₀(u) u^{−it} / u du| ≤ K (1 + |t|) √v`, by parts against `Ψ₁`. -/
theorem inner_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t v : ℝ, 1 ≤ v →
      ‖∫ u in (1 : ℝ)..v, GlobalTheoryTheory.psi0 χ u * (clk t u / u)‖ ≤ K * (1 + |t|) * Real.sqrt v := by
  obtain ⟨K, hK0, hK⟩ := RH.PsiOne.psiOne_bound χ hχ hG
  refine ⟨3 * K, by positivity, fun t v hv => ?_⟩
  set r : ℂ := -((t : ℂ) * Complex.I) - 1 with hr
  have hv0 : 0 < v := by linarith
  have hrw : ∫ u in (1 : ℝ)..v, GlobalTheoryTheory.psi0 χ u * (clk t u / u) =
      ∫ u in (1 : ℝ)..v, (u : ℂ) ^ r * GlobalTheoryTheory.psi0 χ u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu0 : 0 < u := by rw [Set.uIcc_of_le hv] at hu; linarith [hu.1]
    simp only [clk, hr]
    rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.2 hu0.ne'), Complex.cpow_one]
    ring
  have hre : r.re = -1 := by simp [hr]
  have hnr : ‖r‖ ≤ 1 + |t| := by
    rw [hr]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    simp
    ring
  rw [hrw, integral_cpow_mul_psi0 χ r one_pos hv, psiOne_one, mul_zero, sub_zero]
  have h1 : ‖(v : ℂ) ^ r * RH.PsiOne.psiOne χ v‖ ≤ K * Real.sqrt v := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0, hre, Real.rpow_neg_one]
    have := hK v hv
    rw [rpow_three_halves hv0] at this
    calc v⁻¹ * ‖RH.PsiOne.psiOne χ v‖ ≤ v⁻¹ * (K * (v * Real.sqrt v)) :=
          mul_le_mul_of_nonneg_left this (inv_nonneg.2 hv0.le)
      _ = K * Real.sqrt v := by field_simp
  have h2 : ‖∫ u in (1 : ℝ)..v, (r * (u : ℂ) ^ (r - 1)) * RH.PsiOne.psiOne χ u‖ ≤
      ‖r‖ * K * (2 * Real.sqrt v) := by
    have hb : ∀ u ∈ Set.Ioc 1 v,
        ‖(r * (u : ℂ) ^ (r - 1)) * RH.PsiOne.psiOne χ u‖ ≤ ‖r‖ * K * u ^ (-(1 : ℝ) / 2) := by
      intro u hu
      have hu0 : 0 < u := by linarith [hu.1]
      have hre1 : (r - 1).re = -2 := by rw [Complex.sub_re, hre, Complex.one_re]; norm_num
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, hre1]
      have := hK u hu.1.le
      calc ‖r‖ * u ^ (-2 : ℝ) * ‖RH.PsiOne.psiOne χ u‖ ≤ ‖r‖ * u ^ (-2 : ℝ) * (K * u ^ ((3 : ℝ) / 2)) := by
            gcongr
        _ = ‖r‖ * K * (u ^ (-2 : ℝ) * u ^ ((3 : ℝ) / 2)) := by ring
        _ = ‖r‖ * K * u ^ (-(1 : ℝ) / 2) := by rw [← Real.rpow_add hu0]; norm_num
    have hI := intervalIntegral.norm_integral_le_of_norm_le hv (Eventually.of_forall hb)
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)).const_mul (‖r‖ * K))
    refine hI.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)), Real.one_rpow,
      show (-(1 : ℝ) / 2 + 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hs : (Real.sqrt v - 1) / (1 / 2) ≤ 2 * Real.sqrt v := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith [Real.sqrt_nonneg v]
    exact mul_le_mul_of_nonneg_left hs (mul_nonneg (norm_nonneg r) hK0)
  have hKs : 0 ≤ K * Real.sqrt v := mul_nonneg hK0 (Real.sqrt_nonneg v)
  calc _ ≤ ‖(v : ℂ) ^ r * RH.PsiOne.psiOne χ v‖ + ‖∫ u in (1 : ℝ)..v, (r * (u : ℂ) ^ (r - 1)) * RH.PsiOne.psiOne χ u‖ :=
        norm_sub_le _ _
    _ ≤ K * Real.sqrt v + ‖r‖ * K * (2 * Real.sqrt v) := add_le_add h1 h2
    _ ≤ 3 * K * (1 + |t|) * Real.sqrt v := by
        nlinarith [mul_le_mul_of_nonneg_right hnr hKs, mul_nonneg hKs (abs_nonneg t)]

/-- The prime sum at height `t` averaged over the front `[x, 2x]`. -/
noncomputable def avgPsiT {q : ℕ} (χ : DirichletCharacter ℂ q) (t x : ℝ) : ℂ :=
  (1 / (x : ℂ)) * ∫ v in x..(2 * x), psi0t χ t v

/-- **Under GRH the front-averaged prime sum at every height is `O((1 + |t|)² √x)`**. -/
theorem avgPsiT_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t x : ℝ, 2 ≤ x → ‖avgPsiT χ t x‖ ≤ K * (1 + |t|) ^ 2 * Real.sqrt x := by
  obtain ⟨K, hK0, hK⟩ := RH.PsiOne.psiOne_bound χ hχ hG
  obtain ⟨K1, hK10, hK1⟩ := inner_bound χ hχ hG
  refine ⟨5 * K + 2 * K1 + 1, by positivity, fun t x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hxx : x ≤ 2 * x := by linarith
  have hpos : ∀ u ∈ Set.uIcc x (2 * x), 0 < u := fun u hu => by
    rw [Set.uIcc_of_le hxx] at hu; linarith [hu.1]
  have hpos1 : ∀ u ∈ Set.uIcc 1 (2 * x), 0 < u := fun u hu => by
    rw [Set.uIcc_of_le (by linarith)] at hu; linarith [hu.1]
  set I1 : ℝ → ℂ := fun v => ∫ u in (1 : ℝ)..v, GlobalTheoryTheory.psi0 χ u * (clk t u / u) with hI1
  have hcont1 : ContinuousOn (fun u : ℝ => clk t u / u) (Set.uIcc 1 (2 * x)) :=
    (continuousOn_ofReal_cpow _ hpos1).div Complex.continuous_ofReal.continuousOn
      fun u hu => Complex.ofReal_ne_zero.2 (hpos1 u hu).ne'
  have hcI : ContinuousOn I1 (Set.uIcc x (2 * x)) :=
    (intervalIntegral.continuousOn_primitive_interval'
      ((RH.SmoothedPsi.psi0_intervalIntegrable χ 1 (2 * x)).mul_continuousOn hcont1) Set.left_mem_uIcc).mono
      (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨by linarith, hxx⟩)) Set.right_mem_uIcc)
  have hA : IntervalIntegrable (fun v => clk t v * GlobalTheoryTheory.psi0 χ v) MeasureTheory.volume x (2 * x) :=
    (RH.SmoothedPsi.psi0_intervalIntegrable χ x (2 * x)).continuousOn_mul (continuousOn_ofReal_cpow _ hpos)
  have hB : IntervalIntegrable (fun v => ((t : ℂ) * Complex.I) * I1 v) MeasureTheory.volume x (2 * x) :=
    (continuousOn_const.mul hcI).intervalIntegrable
  obtain ⟨c, hc1, hc⟩ : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ v : ℝ, 1 ≤ v →
      psi0t χ t v = clk t v * GlobalTheoryTheory.psi0 χ v + ((t : ℂ) * Complex.I) * I1 v + c :=
    ⟨_, by split_ifs <;> simp, fun v hv => psi0t_eq χ t v hv⟩
  have heq : ∫ v in x..(2 * x), psi0t χ t v = (∫ v in x..(2 * x), clk t v * GlobalTheoryTheory.psi0 χ v) +
      (∫ v in x..(2 * x), ((t : ℂ) * Complex.I) * I1 v) + ∫ _ in x..(2 * x), c := by
    rw [← intervalIntegral.integral_add hA hB, ← intervalIntegral.integral_add (hA.add hB) intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun v hv => ?_
    have hv' := hv
    rw [Set.uIcc_of_le hxx] at hv'
    exact hc v (by linarith [hv'.1])
  set r : ℂ := -((t : ℂ) * Complex.I) with hr
  have hre : r.re = 0 := by simp [hr]
  have hnr : ‖r‖ = |t| := by simp [hr]
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hsx : Real.sqrt (2 * x) ≤ 3 / 2 * Real.sqrt x := by
    rw [Real.sqrt_mul (by norm_num) x]; nlinarith [Real.sqrt_nonneg x]
  have habs : |2 * x - x| = x := by rw [abs_of_nonneg (by linarith)]; ring
  have hT1 : ‖∫ v in x..(2 * x), clk t v * GlobalTheoryTheory.psi0 χ v‖ ≤
      (4 * K + 3 / 2 * |t| * K) * (x * Real.sqrt x) := by
    rw [show (∫ v in x..(2 * x), clk t v * GlobalTheoryTheory.psi0 χ v) = _ from integral_cpow_mul_psi0 χ r hx0 hxx]
    have hb1 : ‖((2 * x : ℝ) : ℂ) ^ r * RH.PsiOne.psiOne χ (2 * x)‖ ≤ 3 * K * (x * Real.sqrt x) := by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hre, Real.rpow_zero, one_mul]
      refine (hK (2 * x) (by linarith)).trans ?_
      rw [rpow_three_halves (by linarith)]
      calc K * (2 * x * Real.sqrt (2 * x)) ≤ K * (2 * x * (3 / 2 * Real.sqrt x)) := by gcongr
        _ = 3 * K * (x * Real.sqrt x) := by ring
    have hb2 : ‖(x : ℂ) ^ r * RH.PsiOne.psiOne χ x‖ ≤ K * (x * Real.sqrt x) := by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre, Real.rpow_zero, one_mul,
        ← rpow_three_halves hx0]
      exact hK x (by linarith)
    have hb3 : ‖∫ u in x..(2 * x), (r * (u : ℂ) ^ (r - 1)) * RH.PsiOne.psiOne χ u‖ ≤
        (|t| * K * (3 / 2 * Real.sqrt x)) * |2 * x - x| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le hxx] at hu
      have hu0 : 0 < u := by linarith [hu.1]
      have hre1 : (r - 1).re = -1 := by rw [Complex.sub_re, hre, Complex.one_re]; norm_num
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, hre1, hnr, Real.rpow_neg_one]
      have := hK u (by linarith [hu.1])
      rw [rpow_three_halves hu0] at this
      calc |t| * u⁻¹ * ‖RH.PsiOne.psiOne χ u‖ ≤ |t| * u⁻¹ * (K * (u * Real.sqrt u)) := by gcongr
        _ = |t| * K * Real.sqrt u := by field_simp
        _ ≤ |t| * K * (3 / 2 * Real.sqrt x) := by
          gcongr; exact (Real.sqrt_le_sqrt hu.2).trans hsx
    rw [habs] at hb3
    calc _ ≤ ‖((2 * x : ℝ) : ℂ) ^ r * RH.PsiOne.psiOne χ (2 * x) - (x : ℂ) ^ r * RH.PsiOne.psiOne χ x‖ +
          ‖∫ u in x..(2 * x), (r * (u : ℂ) ^ (r - 1)) * RH.PsiOne.psiOne χ u‖ := norm_sub_le _ _
      _ ≤ (‖((2 * x : ℝ) : ℂ) ^ r * RH.PsiOne.psiOne χ (2 * x)‖ + ‖(x : ℂ) ^ r * RH.PsiOne.psiOne χ x‖) +
          ‖∫ u in x..(2 * x), (r * (u : ℂ) ^ (r - 1)) * RH.PsiOne.psiOne χ u‖ :=
            add_le_add_left (norm_sub_le _ _) _
      _ ≤ (3 * K * (x * Real.sqrt x) + K * (x * Real.sqrt x)) + |t| * K * (3 / 2 * Real.sqrt x) * x :=
            add_le_add (add_le_add hb1 hb2) hb3
      _ = (4 * K + 3 / 2 * |t| * K) * (x * Real.sqrt x) := by ring
  have hT2 : ‖∫ v in x..(2 * x), ((t : ℂ) * Complex.I) * I1 v‖ ≤
      (|t| * (K1 * (1 + |t|) * (3 / 2 * Real.sqrt x))) * |2 * x - x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [Set.uIoc_of_le hxx] at hv
    have hv1 : 1 ≤ v := by linarith [hv.1]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    gcongr
    refine (hK1 t v hv1).trans ?_
    gcongr
    exact (Real.sqrt_le_sqrt hv.2).trans hsx
  have hT3 : ‖∫ _ in x..(2 * x), c‖ ≤ 1 * |2 * x - x| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ => hc1
  rw [habs] at hT2 hT3
  have hnorm : ‖avgPsiT χ t x‖ = (1 / x) * ‖∫ v in x..(2 * x), psi0t χ t v‖ := by
    unfold avgPsiT
    rw [norm_mul, norm_div, norm_one, Complex.norm_of_nonneg hx0.le]
  have hN := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hT1 hT2)) hT3)
  rw [hnorm, heq, div_mul_eq_mul_div, one_mul, div_le_iff₀ hx0]
  refine hN.trans ?_
  have hs1 : 1 ≤ Real.sqrt x := by rw [Real.one_le_sqrt]; linarith
  have ha : 0 ≤ |t| := abs_nonneg t
  generalize Real.sqrt x = s at hs1 ⊢
  generalize |t| = a at ha ⊢
  have P1 : 0 ≤ x * s * K * (1 + 17 / 2 * a + 5 * a ^ 2) := by positivity
  have P2 : 0 ≤ x * s * K1 * ((1 + a) * (2 + a / 2)) := by positivity
  have P3 : 0 ≤ x * ((1 + a) ^ 2 * s - 1) := by
    refine mul_nonneg hx0.le ?_
    nlinarith [mul_le_mul hs1 (by nlinarith : (1 : ℝ) ≤ (1 + a) ^ 2) zero_le_one (by linarith)]
  nlinarith [P1, P2, P3]

/-- **Smoothed deep RH at every height, counting form**: under GRH, at every height `t`, the front-averaged prime sum meets
Conrad's condition. On the deep RH route: the smoothed half on the whole critical line. -/
theorem avgPsiT_littleO {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) (t : ℝ) :
    Tendsto (fun x : ℝ => ‖avgPsiT χ t x‖ / (Real.sqrt x * Real.log x)) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := avgPsiT_bound χ hχ hG
  have hlim : Tendsto (fun x : ℝ => K * (1 + |t|) ^ 2 / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg x) (Real.log_nonneg hx))
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
    have hl : 0 < Real.log x := Real.log_pos (by linarith)
    rw [div_le_div_iff₀ (mul_pos hs hl) hl]
    calc ‖avgPsiT χ t x‖ * Real.log x ≤ K * (1 + |t|) ^ 2 * Real.sqrt x * Real.log x :=
          mul_le_mul_of_nonneg_right (hK t x hx) hl.le
      _ = K * (1 + |t|) ^ 2 * (Real.sqrt x * Real.log x) := by ring

/-- **The same from `EveryCharacter`**. -/
theorem avgPsiT_littleO_of_everyCharacter (h : RH.AlpoClose.EveryCharacter) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (t : ℝ) :
    Tendsto (fun x : ℝ => ‖avgPsiT χ t x‖ / (Real.sqrt x * Real.log x)) atTop (𝓝 0) :=
  avgPsiT_littleO χ hχ (RH.GRHWire.grhChi_of_everyCharacter h χ hχ) t

/-- **The same from the outside construction's two inputs**, through the compiled `TopShape` door. -/
theorem avgPsiT_littleO_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (hH : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (t : ℝ) :
    Tendsto (fun x : ℝ => ‖avgPsiT χ t x‖ / (Real.sqrt x * Real.log x)) atTop (𝓝 0) :=
  avgPsiT_littleO_of_everyCharacter (RH.AlpoTopShape.everyCharacter_of_vWin_hyps hV hH) χ hχ t

end RH.TwistedPsi
