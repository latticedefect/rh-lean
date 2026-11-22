import RH_IntegralConv
import RH_PsiOne
import RH_GRHWire

/-!
# The Euler product, smoothed at the front, converges on the critical line under GRH

At `s = ½ + it` the log of the Euler product truncated at the prime powers `n ≤ x` is `Σ_{n ≤ x} Λ(n) χ(n) n^{−s}/log n`, less
`∫₂^x u^{−s}/log u du` (the pole's part) for the principal character (`eulerLog`). Partial summation (`eulerLog_eq`, checked
numerically to `10⁻³⁰` before it was stated) writes it as
`ψ₀(x) x^{−s}/log x + J(x) + [χ = 1] 2^{1−s}/log 2`.
- `J` converges under GRH (`RH.IntegralConv.Jint_tendsto`).
- The boundary term averaged over the front `[x, 2x]` tends to 0 (`avg_boundary_tendsto`, by parts against `Ψ₁ = O(u^{3/2})`).

So the Euler log averaged over the front converges at every point `½ + it` with `L(½ + it, χ) ≠ 0`, from GRH, from
`EveryCharacter`, and from the outside construction's two inputs. The sharp Euler log converges iff the boundary term itself
tends to 0, Conrad's `ψ₀(x) = o(√x log x)`, deep RH proper.
-/

set_option autoImplicit false

namespace RH.EulerLog

open Filter Topology RH.ZeroDist RH.IntegralConv Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc

/-- The weight `u^{−s}/log u` at `s = ½ + it`. -/
noncomputable def Gw (t u : ℝ) : ℂ := (u : ℂ) ^ (-(sPt t)) / (Real.log u : ℂ)

open Classical in
/-- **The log of the Euler product at `½ + it`, truncated at the prime powers `n ≤ x`**: `Σ_{n ≤ x} Λ(n) χ(n) n^{−s}/log n`,
less `∫₂^x u^{−s}/log u du` for the principal character. -/
noncomputable def eulerLog {q : ℕ} (χ : DirichletCharacter ℂ q) (t x : ℝ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-(sPt t)) /
    (Real.log n : ℂ)) - (if χ = 1 then ∫ u in (2 : ℝ)..x, Gw t u else 0)

/-- `u ↦ u^r` has derivative `r u^{r−1}` at every `u > 0`. -/
theorem hasDerivAt_cpow_real {r : ℂ} {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ r) (r * (u : ℂ) ^ (r - 1)) u := by
  have h := ((hasDerivAt_id (u : ℂ)).cpow_const (c := r) (Complex.ofReal_mem_slitPlane.2 hu)).comp_ofReal
  simpa using h

/-- `u ↦ log u`, as a complex number, has derivative `u⁻¹` at every `u > 0`. -/
theorem hasDerivAt_log_real {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
  (Real.hasDerivAt_log hu.ne').ofReal_comp

/-- The weight `u^{−s}/log u` has derivative `−k(u)` at every `u > 1`, `k` the weight of `J`. -/
theorem hasDerivAt_Gw (t : ℝ) {u : ℝ} (hu : 1 < u) : HasDerivAt (Gw t) (-kw t u) u := by
  have hu0 : 0 < u := by linarith
  have hlc : (Real.log u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.log_pos hu).ne'
  have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu0.ne'
  have h := (hasDerivAt_cpow_real (r := -(sPt t)) hu0).div (hasDerivAt_log_real hu0) hlc
  refine h.congr_deriv ?_
  have e : (u : ℂ) ^ (-(sPt t)) = (u : ℂ) ^ (-(sPt t) - 1) * u := by
    rw [Complex.cpow_sub _ _ huc, Complex.cpow_one, div_mul_cancel₀ _ huc]
  unfold kw
  rw [e, Complex.ofReal_inv]
  generalize (u : ℂ) ^ (-(sPt t) - 1) = w
  generalize (Real.log u : ℂ) = L at hlc ⊢
  field_simp
  ring

/-- The weight `k` of `J` is continuous at every `u > 1`. -/
theorem continuousAt_kw (t : ℝ) {u : ℝ} (hu : 1 < u) : ContinuousAt (kw t) u := by
  have hu0 : 0 < u := by linarith
  have hlc : (Real.log u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.log_pos hu).ne'
  have hL := (hasDerivAt_log_real hu0).continuousAt
  exact (hasDerivAt_cpow_real (r := -(sPt t) - 1) hu0).continuousAt.mul
    ((continuousAt_const.div hL hlc).add (continuousAt_const.div (hL.pow 2) (pow_ne_zero 2 hlc)))

/-- The weight `k` of `J` is continuous on every set of reals `> 1`. -/
theorem continuousOn_kw (t : ℝ) {s : Set ℝ} (hs : ∀ u ∈ s, 1 < u) : ContinuousOn (kw t) s :=
  fun u hu => (continuousAt_kw t (hs u hu)).continuousWithinAt

/-- The weight `u^{−s}/log u` is continuous on every set of reals `> 1`. -/
theorem continuousOn_Gw (t : ℝ) {s : Set ℝ} (hs : ∀ u ∈ s, 1 < u) : ContinuousOn (Gw t) s :=
  fun u hu => (hasDerivAt_Gw t (hs u hu)).continuousAt.continuousWithinAt

/-- A sum over `Icc 0 n` of terms vanishing at `0` is the sum over `Icc 1 n`. -/
theorem sum_Icc_zero_eq_Icc_one (g : ℕ → ℂ) (hg : g 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, g k = ∑ k ∈ Finset.Icc 1 n, g k := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le n), Finset.sum_cons, hg, zero_add, ← Finset.Icc_add_one_left_eq_Ioc,
    zero_add]

open Classical in
/-- **Partial summation**: for `x ≥ 2`, `eulerLog(x) = ψ₀(x) x^{−s}/log x + J(x) + [χ = 1] 2^{1−s}/log 2`. -/
theorem eulerLog_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (t x : ℝ) (hx : 2 ≤ x) :
    eulerLog χ t x = GlobalTheoryTheory.psi0 χ x * Gw t x + Jint χ t x +
      (if χ = 1 then (2 : ℂ) ^ (1 - sPt t) / (Real.log 2 : ℂ) else 0) := by
  set c : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) with hc
  have hc0 : c 0 = 0 := by simp [hc]
  have hc1 : c 1 = 0 := by simp [hc]
  set S : ℝ → ℂ := fun u => ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k with hS
  have hpos : ∀ u ∈ Set.Icc 2 x, 1 < u := fun u hu => by linarith [hu.1]
  have hpos' : ∀ u ∈ Set.uIcc 2 x, 1 < u := fun u hu => hpos u (by rwa [Set.uIcc_of_le hx] at hu)
  have habel := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x (f := Gw t)
    (fun u hu => (hasDerivAt_Gw t (hpos u hu)).differentiableAt)
    (((continuousOn_kw t hpos).neg).integrableOn_Icc.congr_fun
      (fun u hu => ((hasDerivAt_Gw t (hpos u hu)).deriv).symm) measurableSet_Icc)
  rw [sum_Icc_zero_eq_Icc_one _ (by simp [hc0]), sum_Icc_zero_eq_Icc_one _ hc0,
    ← intervalIntegral.integral_of_le hx] at habel
  have hint : ∫ u in (2 : ℝ)..x, deriv (Gw t) u * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k =
      -∫ u in (2 : ℝ)..x, S u * kw t u := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [(hasDerivAt_Gw t (hpos' u hu)).deriv, sum_Icc_zero_eq_Icc_one _ hc0]
    ring
  rw [hint] at habel
  have hsum : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) *
      (n : ℂ) ^ (-(sPt t)) / (Real.log n : ℂ)) = S x * Gw t x + ∫ u in (2 : ℝ)..x, S u * kw t u := by
    rw [show (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) *
      (n : ℂ) ^ (-(sPt t)) / (Real.log n : ℂ)) = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Gw t k * c k from
      Finset.sum_congr rfl fun k _ => by simp only [Gw, hc, Complex.ofReal_natCast]; ring, habel]
    ring
  unfold eulerLog Jint
  rw [hsum]
  have hkc : ContinuousOn (kw t) (Set.uIcc 2 x) := continuousOn_kw t hpos'
  by_cases h : χ = 1
  · have hp : ∀ u, GlobalTheoryTheory.psi0 χ u = S u - u := by
      intro u; unfold GlobalTheoryTheory.psi0; rw [if_pos h]
    have hi1 : IntervalIntegrable (fun u => GlobalTheoryTheory.psi0 χ u * kw t u) MeasureTheory.volume 2 x :=
      (RH.SmoothedPsi.psi0_intervalIntegrable χ 2 x).mul_continuousOn hkc
    have hi2 : IntervalIntegrable (fun u : ℝ => (u : ℂ) * kw t u) MeasureTheory.volume 2 x :=
      (Complex.continuous_ofReal.continuousOn.mul hkc).intervalIntegrable
    have hi3 : IntervalIntegrable (Gw t) MeasureTheory.volume 2 x := (continuousOn_Gw t hpos').intervalIntegrable
    have e1 : ∫ u in (2 : ℝ)..x, S u * kw t u =
        (∫ u in (2 : ℝ)..x, GlobalTheoryTheory.psi0 χ u * kw t u) + ∫ u in (2 : ℝ)..x, (u : ℂ) * kw t u := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [hp u]
      ring
    have e2 : ∫ u in (2 : ℝ)..x, (Gw t u - (u : ℂ) * kw t u) = (x : ℂ) * Gw t x - ((2 : ℝ) : ℂ) * Gw t 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => (u : ℂ) * Gw t u)
        (fun u hu => ?_) (hi3.sub hi2)
      have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 u := by simpa using (hasDerivAt_id u).ofReal_comp
      show HasDerivAt (fun u : ℝ => (u : ℂ) * Gw t u) (Gw t u - (u : ℂ) * kw t u) u
      exact (h1.mul (hasDerivAt_Gw t (hpos' u hu))).congr_deriv (by ring)
    rw [intervalIntegral.integral_sub hi3 hi2] at e2
    have e3 : (2 : ℂ) ^ (1 - sPt t) = 2 * (2 : ℂ) ^ (-(sPt t)) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
    have e4 : Gw t 2 = (2 : ℂ) ^ (-(sPt t)) / (Real.log 2 : ℂ) := by
      simp only [Gw, Complex.ofReal_ofNat]
    rw [e4, Complex.ofReal_ofNat] at e2
    rw [if_pos h, if_pos h, hp x, e1, e3]
    linear_combination (-1 : ℂ) * e2
  · have hp : ∀ u, GlobalTheoryTheory.psi0 χ u = S u := by
      intro u; unfold GlobalTheoryTheory.psi0; rw [if_neg h, sub_zero]
    simp only [hp, if_neg h, sub_zero, add_zero]

/-- `ψ₀(χ, ·)` is measurable. -/
theorem measurable_psi0 {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Measurable (fun u => GlobalTheoryTheory.psi0 χ u) := by
  unfold GlobalTheoryTheory.psi0
  refine Measurable.sub ?_ ?_
  · exact (measurable_from_top (f := fun k : ℕ => ∑ n ∈ Finset.Icc 1 k,
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q))).comp (Nat.measurable_floor (R := ℝ))
  · split_ifs
    · exact Complex.measurable_ofReal
    · exact measurable_const

/-- `ψ₀(χ, ·)` is right-continuous at every `x ≥ 0`. -/
theorem continuousWithinAt_Ioi_psi0 {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 ≤ x) :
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
theorem hasDerivWithinAt_psiOne {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (RH.PsiOne.psiOne χ) (GlobalTheoryTheory.psi0 χ x) (Set.Ioi x) x := by
  have h := intervalIntegral.integral_hasDerivWithinAt_right (a := 1) (b := x) (s := Set.Ici x) (t := Set.Ioi x)
    (RH.SmoothedPsi.psi0_intervalIntegrable χ 1 x)
    (measurable_psi0 χ).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuousWithinAt_Ioi_psi0 χ hx)
  exact h.mono Set.Ioi_subset_Ici_self

/-- `|u^{−s}/log u| = u^{−1/2}/log u` for `u > 1`. -/
theorem norm_Gw (t : ℝ) {u : ℝ} (hu : 1 < u) : ‖Gw t u‖ = u ^ (-(1 : ℝ) / 2) / Real.log u := by
  have hu0 : 0 < u := by linarith
  have hre : (-(sPt t)).re = -(1 : ℝ) / 2 := by simp [sPt]; norm_num
  unfold Gw
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.log_pos hu), hre]

/-- `|k(u)| ≤ u^{−3/2} (|s| + 1)/log u` for `u > 1` with `log u ≥ 1`. -/
theorem norm_kw_le (t : ℝ) {u : ℝ} (hu : 1 < u) (hL : 1 ≤ Real.log u) :
    ‖kw t u‖ ≤ u ^ (-(3 : ℝ) / 2) * ((‖sPt t‖ + 1) / Real.log u) := by
  have hu0 : 0 < u := by linarith
  have hl : 0 < Real.log u := by linarith
  have hre : (-(sPt t) - 1).re = -(3 : ℝ) / 2 := by simp [sPt]; norm_num
  unfold kw
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, hre]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu0.le _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl, add_div]
  have h2 : 1 / Real.log u ^ 2 ≤ 1 / Real.log u := one_div_le_one_div_of_le hl (by nlinarith)
  linarith

/-- `|u^{−s}/log u · P| ≤ K u/log u` when `|P| ≤ K u^{3/2}` and `u > 1`. -/
theorem norm_Gw_mul_le (t : ℝ) {u K : ℝ} (hu : 1 < u) (P : ℂ) (hP : ‖P‖ ≤ K * u ^ ((3 : ℝ) / 2)) :
    ‖Gw t u * P‖ ≤ K * u / Real.log u := by
  have hu0 : 0 < u := by linarith
  have hl : 0 < Real.log u := Real.log_pos hu
  rw [norm_mul, norm_Gw t hu]
  have hr : 0 ≤ u ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hu0.le _
  calc u ^ (-(1 : ℝ) / 2) / Real.log u * ‖P‖ ≤ u ^ (-(1 : ℝ) / 2) / Real.log u * (K * u ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hP (div_nonneg hr hl.le)
    _ = K * (u ^ (-(1 : ℝ) / 2) * u ^ ((3 : ℝ) / 2)) / Real.log u := by ring
    _ = K * u / Real.log u := by rw [← Real.rpow_add hu0]; norm_num

/-- **The boundary term averaged over the front tends to 0 under GRH**: `(1/x) ∫ₓ^{2x} ψ₀(v) v^{−s}/log v dv → 0`. -/
theorem avg_boundary_tendsto {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) (t : ℝ) :
    Tendsto (fun x : ℝ => (1 / (x : ℂ)) * ∫ v in x..(2 * x), GlobalTheoryTheory.psi0 χ v * Gw t v) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := RH.PsiOne.psiOne_bound χ hχ hG
  have hlim : Tendsto (fun x : ℝ => K * (‖sPt t‖ + 4) / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  refine squeeze_zero_norm' ?_ hlim
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx2 : 2 ≤ x := he2.trans hx
  have hx0 : 0 < x := by linarith
  have hxx : x ≤ 2 * x := by linarith
  have hL : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
  have hL0 : 0 < Real.log x := by linarith
  have hpos : ∀ v ∈ Set.uIcc x (2 * x), 1 < v := fun v hv => by
    rw [Set.uIcc_of_le hxx] at hv; linarith [hv.1]
  have hbp : ∫ v in x..(2 * x), GlobalTheoryTheory.psi0 χ v * Gw t v =
      Gw t (2 * x) * RH.PsiOne.psiOne χ (2 * x) - Gw t x * RH.PsiOne.psiOne χ x -
        ∫ v in x..(2 * x), (-kw t v) * RH.PsiOne.psiOne χ v := by
    rw [show (∫ v in x..(2 * x), GlobalTheoryTheory.psi0 χ v * Gw t v) =
      ∫ v in x..(2 * x), Gw t v * GlobalTheoryTheory.psi0 χ v from
        intervalIntegral.integral_congr fun v _ => mul_comm _ _]
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
      (u := Gw t) (v := RH.PsiOne.psiOne χ) (u' := fun v => -kw t v)
      (continuousOn_Gw t hpos) ?_ ?_ ?_ ?_ (RH.SmoothedPsi.psi0_intervalIntegrable χ x (2 * x))
    · exact (intervalIntegral.continuous_primitive
        (fun a b => RH.SmoothedPsi.psi0_intervalIntegrable χ a b) 1).continuousOn
    · intro v hv
      rw [min_eq_left hxx, max_eq_right hxx] at hv
      exact (hasDerivAt_Gw t (by linarith [hv.1])).hasDerivWithinAt
    · intro v hv
      rw [min_eq_left hxx, max_eq_right hxx] at hv
      exact hasDerivWithinAt_psiOne χ (by linarith [hv.1])
    · exact (continuousOn_kw t hpos).neg.intervalIntegrable
  have hb1 : ‖Gw t (2 * x) * RH.PsiOne.psiOne χ (2 * x)‖ ≤ K * (2 * x) / Real.log x :=
    (norm_Gw_mul_le t (by linarith) _ (hK (2 * x) (by linarith))).trans
      (div_le_div_of_nonneg_left (mul_nonneg hK0 (by linarith)) hL0 (Real.log_le_log hx0 hxx))
  have hb2 : ‖Gw t x * RH.PsiOne.psiOne χ x‖ ≤ K * x / Real.log x :=
    norm_Gw_mul_le t (by linarith) _ (hK x (by linarith))
  have hb3 : ‖∫ v in x..(2 * x), (-kw t v) * RH.PsiOne.psiOne χ v‖ ≤
      (‖sPt t‖ + 1) * K / Real.log x * |2 * x - x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [Set.uIoc_of_le hxx] at hv
    have hv1 : 1 < v := by linarith [hv.1]
    have hv0 : 0 < v := by linarith
    have hlv : Real.log x ≤ Real.log v := Real.log_le_log hx0 hv.1.le
    have hkw := norm_kw_le t hv1 (hL.trans hlv)
    have hk := hK v hv1.le
    have hsK : 0 ≤ (‖sPt t‖ + 1) * K := mul_nonneg (by positivity) hK0
    rw [norm_mul, norm_neg]
    calc ‖kw t v‖ * ‖RH.PsiOne.psiOne χ v‖ ≤
          (v ^ (-(3 : ℝ) / 2) * ((‖sPt t‖ + 1) / Real.log v)) * (K * v ^ ((3 : ℝ) / 2)) :=
          mul_le_mul hkw hk (norm_nonneg _)
            (mul_nonneg (Real.rpow_nonneg hv0.le _) (div_nonneg (by positivity) (by linarith)))
      _ = (‖sPt t‖ + 1) * K / Real.log v * (v ^ (-(3 : ℝ) / 2) * v ^ ((3 : ℝ) / 2)) := by ring
      _ = (‖sPt t‖ + 1) * K / Real.log v := by rw [← Real.rpow_add hv0]; norm_num
      _ ≤ (‖sPt t‖ + 1) * K / Real.log x := div_le_div_of_nonneg_left hsK hL0 hlv
  have habs : |2 * x - x| = x := by rw [abs_of_nonneg (by linarith)]; ring
  rw [habs] at hb3
  have hN : ‖Gw t (2 * x) * RH.PsiOne.psiOne χ (2 * x) - Gw t x * RH.PsiOne.psiOne χ x -
      ∫ v in x..(2 * x), (-kw t v) * RH.PsiOne.psiOne χ v‖ ≤
      K * (2 * x) / Real.log x + K * x / Real.log x + (‖sPt t‖ + 1) * K / Real.log x * x :=
    (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hb1 hb2)) hb3)
  rw [norm_mul, norm_div, norm_one, Complex.norm_of_nonneg hx0.le, hbp]
  calc 1 / x * ‖Gw t (2 * x) * RH.PsiOne.psiOne χ (2 * x) - Gw t x * RH.PsiOne.psiOne χ x -
        ∫ v in x..(2 * x), (-kw t v) * RH.PsiOne.psiOne χ v‖ ≤
        1 / x * (K * (2 * x) / Real.log x + K * x / Real.log x + (‖sPt t‖ + 1) * K / Real.log x * x) :=
        mul_le_mul_of_nonneg_left hN (one_div_pos.2 hx0).le
    _ = K * (‖sPt t‖ + 4) / Real.log x := by field_simp; ring

/-- The Euler log averaged over the front `[x, 2x]`. -/
noncomputable def avgEulerLog {q : ℕ} (χ : DirichletCharacter ℂ q) (t x : ℝ) : ℂ :=
  (1 / (x : ℂ)) * ∫ v in x..(2 * x), eulerLog χ t v

/-- `J` is integrable on every front `[x, 2x]` with `x ≥ 2`. -/
theorem Jint_intervalIntegrable {q : ℕ} (χ : DirichletCharacter ℂ q) (t x : ℝ) (hx : 2 ≤ x) :
    IntervalIntegrable (Jint χ t) MeasureTheory.volume x (2 * x) := by
  have hpos : ∀ u ∈ Set.uIcc 2 (2 * x), 1 < u := fun u hu => by
    rw [Set.uIcc_of_le (by linarith)] at hu; linarith [hu.1]
  have hc : ContinuousOn (Jint χ t) (Set.uIcc 2 (2 * x)) :=
    intervalIntegral.continuousOn_primitive_interval'
      ((RH.SmoothedPsi.psi0_intervalIntegrable χ 2 (2 * x)).mul_continuousOn (continuousOn_kw t hpos))
      Set.left_mem_uIcc
  exact (hc.mono (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hx, by linarith⟩))
    Set.right_mem_uIcc)).intervalIntegrable

/-- **Averages over the front keep a limit**: if `f → L` and `f` is integrable on every `[x, 2x]` with `x ≥ 2`, then
`(1/x) ∫ₓ^{2x} f → L`. -/
theorem avg_tendsto_of_tendsto {f : ℝ → ℂ} {L : ℂ} (hf : Tendsto f atTop (𝓝 L))
    (hi : ∀ x : ℝ, 2 ≤ x → IntervalIntegrable f MeasureTheory.volume x (2 * x)) :
    Tendsto (fun x : ℝ => (1 / (x : ℂ)) * ∫ v in x..(2 * x), f v) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hf (ε / 2) (half_pos hε)
  refine ⟨max N 2, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_of_max_le_right hx
  have hxN : N ≤ x := le_of_max_le_left hx
  have hx0 : 0 < x := by linarith
  have hxx : x ≤ 2 * x := by linarith
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
  have hsplit : (1 / (x : ℂ)) * ∫ v in x..(2 * x), f v =
      (1 / (x : ℂ)) * (∫ v in x..(2 * x), (f v - L)) + L := by
    rw [intervalIntegral.integral_sub (hi x hx2) intervalIntegrable_const, intervalIntegral.integral_const,
      Complex.real_smul]
    push_cast
    field_simp
    ring
  have hb : ‖∫ v in x..(2 * x), (f v - L)‖ ≤ ε / 2 * |2 * x - x| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => by
      rw [Set.uIoc_of_le hxx] at hv
      rw [← dist_eq_norm]
      exact (hN v (by linarith [hv.1])).le
  rw [show |2 * x - x| = x by rw [abs_of_nonneg (by linarith)]; ring] at hb
  rw [dist_eq_norm, hsplit, add_sub_cancel_right, norm_mul, norm_div, norm_one, Complex.norm_of_nonneg hx0.le]
  calc 1 / x * ‖∫ v in x..(2 * x), (f v - L)‖ ≤ 1 / x * (ε / 2 * x) :=
        mul_le_mul_of_nonneg_left hb (one_div_pos.2 hx0).le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- **The Euler product, smoothed at the front, converges under GRH**: for a primitive `χ` with GRH and `L(½ + it, χ) ≠ 0`,
the Euler log averaged over the front has a limit. On the deep RH route: the smoothed half of deep RH in Euler product form,
at every point of the critical line that is not a zero. -/
theorem avgEulerLog_tendsto {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) (t : ℝ) (hz : DirichletCharacter.LFunction χ (sPt t) ≠ 0) :
    ∃ ℓ : ℂ, Tendsto (avgEulerLog χ t) atTop (𝓝 ℓ) := by
  obtain ⟨J, hJ⟩ := Jint_tendsto χ hχ hG t hz
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ v : ℝ, 2 ≤ v →
      eulerLog χ t v = GlobalTheoryTheory.psi0 χ v * Gw t v + Jint χ t v + c :=
    ⟨_, fun v hv => eulerLog_eq χ t v hv⟩
  refine ⟨0 + J + c, ?_⟩
  have hA := avg_boundary_tendsto χ hχ hG t
  have hB := avg_tendsto_of_tendsto hJ (Jint_intervalIntegrable χ t)
  refine ((hA.add hB).add tendsto_const_nhds).congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hxx : x ≤ 2 * x := by linarith
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
  have hpos : ∀ v ∈ Set.uIcc x (2 * x), 1 < v := fun v hv => by
    rw [Set.uIcc_of_le hxx] at hv; linarith [hv.1]
  have hA' : IntervalIntegrable (fun v => GlobalTheoryTheory.psi0 χ v * Gw t v) MeasureTheory.volume x (2 * x) :=
    (RH.SmoothedPsi.psi0_intervalIntegrable χ x (2 * x)).mul_continuousOn (continuousOn_Gw t hpos)
  have hB' := Jint_intervalIntegrable χ t x hx
  have heq : ∫ v in x..(2 * x), eulerLog χ t v = (∫ v in x..(2 * x), GlobalTheoryTheory.psi0 χ v * Gw t v) +
      (∫ v in x..(2 * x), Jint χ t v) + ∫ _ in x..(2 * x), c := by
    rw [← intervalIntegral.integral_add hA' hB', ← intervalIntegral.integral_add (hA'.add hB') intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hxx] at hv
    exact hc v (by linarith [hv.1])
  unfold avgEulerLog
  rw [heq, intervalIntegral.integral_const, Complex.real_smul]
  push_cast
  field_simp
  ring

/-- **The same from `EveryCharacter`**. -/
theorem avgEulerLog_tendsto_of_everyCharacter (h : RH.AlpoClose.EveryCharacter) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (t : ℝ) (hz : DirichletCharacter.LFunction χ (sPt t) ≠ 0) :
    ∃ ℓ : ℂ, Tendsto (avgEulerLog χ t) atTop (𝓝 ℓ) :=
  avgEulerLog_tendsto χ hχ (RH.GRHWire.grhChi_of_everyCharacter h χ hχ) t hz

/-- **The same from the outside construction's two inputs**, through the compiled `TopShape` door. -/
theorem avgEulerLog_tendsto_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (hH : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (t : ℝ) (hz : DirichletCharacter.LFunction χ (sPt t) ≠ 0) :
    ∃ ℓ : ℂ, Tendsto (avgEulerLog χ t) atTop (𝓝 ℓ) :=
  avgEulerLog_tendsto_of_everyCharacter (RH.AlpoTopShape.everyCharacter_of_vWin_hyps hV hH) χ hχ t hz

end RH.EulerLog
