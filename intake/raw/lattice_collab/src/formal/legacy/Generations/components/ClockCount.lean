import Mathlib

/-!
# The Laguerre counting formula and clock synchronization

The line-side clock of the counting carry, made exact.

* `cc_phase_lift`: a nonvanishing `C¹` curve equals its starting value times `exp ∫ E'/E`.
* `cc_count_cos_zeros`: a continuous strictly increasing phase `φ` on `[a, b]` meets `cos (α + φ) = 0` a number
  of times within `1` of `(φ b - φ a)/π`.
* **`laguerre_count`**: if `Ξ` satisfies strict Laguerre on `[a, b]`, then for every `c > 0` the number of zeros of
  `Ξ` in `[a, b]` lies in `(Φ/π - 1, Φ/π + 1]`, where `Φ = ∫_a^b c (Ξ'² - Ξ Ξ'')/(c² Ξ² + Ξ'²) dt`.
  The phase is the de Branges clock `E_c = Ξ - iΞ'/c`, whose speed is the Laguerre expression.
* `lineZeros_simple`: under strict Laguerre every zero on the line in the window is simple.
* **`clock_synchronization`**: under strict Laguerre on `[a, b]`, the height defect satisfies
  `N - Φ/π - 1 ≤ defect < N - Φ/π + 1`, where `N` is the total number of zeros (all depths, with multiplicity)
  with height in `[a, b]`.
* **`window_perfect_of_clock`**: if `N < Φ/π + 1`, every zero with height in `[a, b]` is on the line and simple.

So the last remaining inequality, window by window, is `N(a, b) < (1/π)∫_a^b c (Ξ'² - ΞΞ'')/(c²Ξ² + Ξ'²) + 1`:
the total zero count may not run ahead of the line's Laguerre clock by a full tick.
-/

open Complex Real Set Filter Topology MeasureTheory intervalIntegral

namespace Generations

/-! ### Abstract tools -/

lemma cc_hasDerivAt_logIntegral {E E' : ℝ → ℂ} {U : Set ℝ} {a b : ℝ} (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hc : ContinuousOn (fun t => E' t / E t) U) :
    ∀ t ∈ Icc a b, HasDerivAt (fun x => ∫ u in a..x, E' u / E u) (E' t / E t) t := by
  intro t ht
  have htU := hsub ht
  have hsubt : uIcc a t ⊆ U := by
    intro x hx
    apply hsub
    rw [uIcc_of_le ht.1] at hx
    exact ⟨hx.1, hx.2.trans ht.2⟩
  exact integral_hasDerivAt_right ((hc.mono hsubt).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter hU t htU) (hc.continuousAt (hU.mem_nhds htU))

/-- **Phase lift.** A nonvanishing `C¹` curve is its starting value times `exp ∫ E'/E`. -/
lemma cc_phase_lift {E E' : ℝ → ℂ} {U : Set ℝ} {a b : ℝ} (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hE : ∀ t ∈ U, HasDerivAt E (E' t) t) (hne : ∀ t ∈ U, E t ≠ 0)
    (hc : ContinuousOn (fun t => E' t / E t) U) :
    ∀ t ∈ Icc a b, E t = E a * Complex.exp (∫ u in a..t, E' u / E u) := by
  have hderΨ := cc_hasDerivAt_logIntegral hU hsub hc
  have hGder : ∀ t ∈ Icc a b,
      HasDerivAt (fun x => E x * Complex.exp (-(∫ u in a..x, E' u / E u))) 0 t := by
    intro t ht
    have h3 := (hE t (hsub ht)).mul ((hderΨ t ht).neg.cexp)
    convert h3 using 1
    have hEt := hne t (hsub ht)
    field_simp
    ring
  have hconst := constant_of_has_deriv_right_zero
    (f := fun x => E x * Complex.exp (-(∫ u in a..x, E' u / E u))) (a := a) (b := b)
    (fun t ht => (hGder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hGder t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
  intro t ht
  have h := hconst t ht
  simp only [intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one] at h
  calc E t = E t * Complex.exp (-(∫ u in a..t, E' u / E u)) * Complex.exp (∫ u in a..t, E' u / E u) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = E a * Complex.exp (∫ u in a..t, E' u / E u) := by rw [h]

/-- **Counting the zeros of a phase.** -/
lemma cc_count_cos_zeros {φ : ℝ → ℝ} {a b α : ℝ} (hab : a ≤ b) (hφ : StrictMonoOn φ (Icc a b))
    (hφc : ContinuousOn φ (Icc a b)) :
    {t ∈ Icc a b | Real.cos (α + φ t) = 0}.Finite ∧
      (φ b - φ a) / π - 1 < ({t ∈ Icc a b | Real.cos (α + φ t) = 0}.ncard : ℝ) ∧
      ({t ∈ Icc a b | Real.cos (α + φ t) = 0}.ncard : ℝ) ≤ (φ b - φ a) / π + 1 := by
  set A : ℝ := (φ a + α) / π - 1 / 2 with hA
  set B : ℝ := (φ b + α) / π - 1 / 2 with hB
  set K : Finset ℤ := Finset.Icc ⌈A⌉ ⌊B⌋ with hK
  set y : ℤ → ℝ := fun k => (2 * k + 1) * π / 2 - α with hy
  have hπ := Real.pi_pos
  have hmono := hφ.monotoneOn
  have hφab : φ a ≤ φ b := hmono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  -- `k ∈ K` iff the target phase `y k` lies in `[φ a, φ b]`
  have hiff : ∀ k : ℤ, k ∈ K ↔ φ a ≤ y k ∧ y k ≤ φ b := by
    intro k
    rw [hK, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    have e1 : A ≤ (k : ℝ) ↔ φ a ≤ y k := by
      rw [hA, hy]; constructor
      · intro h
        have := (div_le_iff₀ hπ).mp (show (φ a + α) / π ≤ (k : ℝ) + 1 / 2 by linarith)
        simp only; nlinarith
      · intro h
        have : φ a + α ≤ ((k : ℝ) + 1 / 2) * π := by simp only at h; nlinarith
        have := (div_le_iff₀ hπ).mpr this
        linarith
    have e2 : (k : ℝ) ≤ B ↔ y k ≤ φ b := by
      rw [hB, hy]; constructor
      · intro h
        have := (le_div_iff₀ hπ).mp (show (k : ℝ) + 1 / 2 ≤ (φ b + α) / π by linarith)
        simp only; nlinarith
      · intro h
        have : ((k : ℝ) + 1 / 2) * π ≤ φ b + α := by simp only at h; nlinarith
        have := (le_div_iff₀ hπ).mpr this
        linarith
    rw [e1, e2]
  have hpre : ∀ k ∈ K, ∃ t ∈ Icc a b, φ t = y k := by
    intro k hk
    exact intermediate_value_Icc hab hφc ((hiff k).mp hk)
  choose! g hg using hpre
  have himage : {t ∈ Icc a b | Real.cos (α + φ t) = 0} = g '' (K : Set ℤ) := by
    ext t
    constructor
    · rintro ⟨ht, hcos⟩
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
      have hφt : φ t = y k := by rw [hy]; simp only; linarith
      have hkK : k ∈ K := by
        rw [hiff k, ← hφt]
        exact ⟨hmono (left_mem_Icc.2 hab) ht ht.1, hmono ht (right_mem_Icc.2 hab) ht.2⟩
      refine ⟨k, hkK, ?_⟩
      exact hφ.injOn (hg k hkK).1 ht ((hg k hkK).2.trans hφt.symm)
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(hg k hk).1, ?_⟩
      rw [(hg k hk).2, hy]
      exact Real.cos_eq_zero_iff.mpr ⟨k, by simp only; ring⟩
  have hinj : Set.InjOn g (K : Set ℤ) := by
    intro k₁ hk₁ k₂ hk₂ h
    have := congrArg φ h
    rw [(hg k₁ hk₁).2, (hg k₂ hk₂).2, hy] at this
    simp only at this
    have h2 : ((k₁ : ℤ) : ℝ) = (k₂ : ℝ) := by nlinarith
    exact_mod_cast h2
  rw [himage]
  refine ⟨(K.finite_toSet).image g, ?_⟩
  rw [hinj.ncard_image, Set.ncard_coe_finset, hK, Int.card_Icc]
  have hAB : A ≤ B := by
    rw [hA, hB]
    have := div_le_div_of_nonneg_right (show φ a + α ≤ φ b + α by linarith) hπ.le
    linarith
  have hnn : 0 ≤ ⌊B⌋ + 1 - ⌈A⌉ := by
    have h1 : ⌈A⌉ ≤ ⌊B⌋ + 1 := by
      rw [Int.ceil_le]; push_cast; linarith [Int.lt_floor_add_one B]
    omega
  have hcast : (((⌊B⌋ + 1 - ⌈A⌉).toNat : ℕ) : ℝ) = (⌊B⌋ : ℝ) + 1 - (⌈A⌉ : ℝ) := by
    have : (((⌊B⌋ + 1 - ⌈A⌉).toNat : ℕ) : ℤ) = ⌊B⌋ + 1 - ⌈A⌉ := Int.toNat_of_nonneg hnn
    have h2 : (((⌊B⌋ + 1 - ⌈A⌉).toNat : ℕ) : ℝ) = (((⌊B⌋ + 1 - ⌈A⌉ : ℤ)) : ℝ) := by exact_mod_cast this
    rw [h2]; push_cast; ring
  rw [hcast]
  have hBA : B - A = (φ b - φ a) / π := by rw [hA, hB]; field_simp; ring
  have f1 := Int.floor_le B
  have f2 := Int.lt_floor_add_one B
  have c1 := Int.le_ceil A
  have c2 := Int.ceil_lt_add_one A
  constructor <;> linarith

/-! ### The line clock -/

lemma cc_continuous_deriv_xi : Continuous (deriv riemannXi) :=
  continuous_iff_continuousAt.2 fun z => (bl_analyticAt_xi z).deriv.continuousAt

lemma cc_continuous_deriv2_xi : Continuous (deriv (deriv riemannXi)) :=
  continuous_iff_continuousAt.2 fun z => (bl_analyticAt_xi z).deriv.deriv.continuousAt

lemma cc_continuous_path : Continuous (fun t : ℝ => (1 / 2 + (t : ℂ) * I)) := by fun_prop

lemma cc_continuous_deBrangesLine (c : ℝ) : Continuous (deBrangesLine c) := by
  unfold deBrangesLine
  exact (differentiable_riemannXi.continuous.comp cc_continuous_path).add
    ((cc_continuous_deriv_xi.comp cc_continuous_path).div_const _)

lemma cc_continuous_deBrangesLineD (c : ℝ) : Continuous (deBrangesLineD c) := by
  unfold deBrangesLineD
  exact ((cc_continuous_deriv_xi.comp cc_continuous_path).mul continuous_const).add
    (((cc_continuous_deriv2_xi.comp cc_continuous_path).mul continuous_const).div_const _)

lemma cc_Xi_eq_re (c t : ℝ) : Xi t = (deBrangesLine c t).re := by
  rw [deBrangesLine_eq]; simp

/-- **The Laguerre counting formula.** Under strict Laguerre on `[a, b]`, for every `c > 0`, the number of zeros
of `Ξ` in `[a, b]` lies in `(Φ/π - 1, Φ/π + 1]`, `Φ = ∫_a^b c (Ξ'² - ΞΞ'')/(c²Ξ² + Ξ'²)`. -/
theorem laguerre_count {c a b : ℝ} (hc : 0 < c) (hab : a ≤ b) (hL : ∀ t ∈ Icc a b, 0 < laguerreXi t) :
    {t ∈ Icc a b | Xi t = 0}.Finite ∧
      (∫ t in a..b, c * laguerreXi t / (c ^ 2 * Xi t ^ 2 + XiD t ^ 2)) / π - 1
        < ({t ∈ Icc a b | Xi t = 0}.ncard : ℝ) ∧
      ({t ∈ Icc a b | Xi t = 0}.ncard : ℝ)
        ≤ (∫ t in a..b, c * laguerreXi t / (c ^ 2 * Xi t ^ 2 + XiD t ^ 2)) / π + 1 := by
  set E := deBrangesLine c with hEdef
  set E' := deBrangesLineD c with hE'def
  set U : Set ℝ := {t | E t ≠ 0} with hUdef
  have hU : IsOpen U := isOpen_ne_fun (cc_continuous_deBrangesLine c) continuous_const
  have hsub : Icc a b ⊆ U := fun t ht => (deBrangesClock_forward hc (hL t ht)).1
  have hcU : ContinuousOn (fun t => E' t / E t) U :=
    (cc_continuous_deBrangesLineD c).continuousOn.div (cc_continuous_deBrangesLine c).continuousOn
      (fun t ht => ht)
  set Ψ : ℝ → ℂ := fun x => ∫ u in a..x, E' u / E u with hΨ
  have hlift : ∀ t ∈ Icc a b, E t = E a * Complex.exp (Ψ t) :=
    cc_phase_lift (E := E) (E' := E') hU hsub (fun t _ => hasDerivAt_deBrangesLine c t) (fun t ht => ht) hcU
  have hderΨ : ∀ t ∈ Icc a b, HasDerivAt Ψ (E' t / E t) t :=
    cc_hasDerivAt_logIntegral (E := E) (E' := E') hU hsub hcU
  set φ : ℝ → ℝ := fun x => (Ψ x).im with hφdef
  have hderφ : ∀ t ∈ Icc a b, HasDerivAt φ ((E' t / E t).im) t := by
    intro t ht
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hderΨ t ht)
    simpa [φ, Ψ, Function.comp_def] using this
  have hφc : ContinuousOn φ (Icc a b) := fun t ht => (hderφ t ht).continuousAt.continuousWithinAt
  have hφmono : StrictMonoOn φ (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hφc (fun x hx => ?_)
    rw [interior_Icc] at hx
    rw [(hderφ x (Ioo_subset_Icc_self hx)).deriv]
    exact (deBrangesClock_forward hc (hL x (Ioo_subset_Icc_self hx))).2
  -- the zero set is the zero set of the phase
  set α : ℝ := Complex.arg (E a)
  have hEa : E a ≠ 0 := hsub (left_mem_Icc.2 hab)
  have hset : {t ∈ Icc a b | Xi t = 0} = {t ∈ Icc a b | Real.cos (α + φ t) = 0} := by
    ext t
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨ht, hX⟩
      refine ⟨ht, ?_⟩
      have key : E t = ((‖E a‖ * Real.exp (Ψ t).re : ℝ) : ℂ) * Complex.exp (((α + φ t : ℝ) : ℂ) * I) := by
        rw [hlift t ht]
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (E a), ← Complex.re_add_im (Ψ t)]
        push_cast
        rw [mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
        congr 2
        simp only [φ, α]
        ring
      have hre : Xi t = ‖E a‖ * Real.exp (Ψ t).re * Real.cos (α + φ t) := by
        rw [cc_Xi_eq_re c t, show deBrangesLine c t = E t from rfl, key, Complex.re_ofReal_mul,
          Complex.exp_ofReal_mul_I_re]
      rw [hre] at hX
      have hpos : 0 < ‖E a‖ * Real.exp (Ψ t).re := mul_pos (norm_pos_iff.mpr hEa) (Real.exp_pos _)
      rcases mul_eq_zero.mp hX with h | h
      · exact absurd h hpos.ne'
      · exact h
    · rintro ⟨ht, hcos⟩
      refine ⟨ht, ?_⟩
      have key : E t = ((‖E a‖ * Real.exp (Ψ t).re : ℝ) : ℂ) * Complex.exp (((α + φ t : ℝ) : ℂ) * I) := by
        rw [hlift t ht]
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (E a), ← Complex.re_add_im (Ψ t)]
        push_cast
        rw [mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
        congr 2
        simp only [φ, α]
        ring
      rw [cc_Xi_eq_re c t, show deBrangesLine c t = E t from rfl, key, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, hcos, mul_zero]
  -- the phase advance is the integral of the speed
  have hadv : φ b - φ a = ∫ t in a..b, c * laguerreXi t / (c ^ 2 * Xi t ^ 2 + XiD t ^ 2) := by
    have hint : IntervalIntegrable (fun t => (E' t / E t).im) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      exact Complex.continuous_im.comp_continuousOn (hcU.mono hsub)
    have hftc := integral_eq_sub_of_hasDerivAt
      (fun x hx => hderφ x (by rwa [uIcc_of_le hab] at hx)) hint
    have heq : (fun t => (E' t / E t).im) =
        fun t => c * laguerreXi t / (c ^ 2 * Xi t ^ 2 + XiD t ^ 2) :=
      funext fun t => deBrangesClock_speed hc.ne' t
    rw [← hftc, heq]
  have hφa : φ a = 0 := by simp [φ, Ψ]
  obtain ⟨hfin, hlo, hhi⟩ := cc_count_cos_zeros (α := α) hab hφmono hφc
  rw [hset]
  refine ⟨hfin, ?_, ?_⟩
  · rw [← hadv]; exact hlo
  · rw [← hadv]; exact hhi

/-! ### Synchronization with the total count -/

/-- All zeros with height in `[a, b]`, at every depth, counted with multiplicity. -/
noncomputable def zeroCount (a b : ℝ) : ℕ :=
  ∑ ρ ∈ (stripZeros_finite a b).toFinset, analyticOrderNatAt riemannZeta ρ

lemma cc_crit_ne_one (t : ℝ) : (1 / 2 + (t : ℂ) * I) ≠ 1 := loop_crit_ne_one t

lemma cc_crit_re (t : ℝ) : (1 / 2 + (t : ℂ) * I).re = 1 / 2 := by simp

/-- On the line, `Ξ(t) = 0` iff `ζ(1/2 + it) = 0`. -/
lemma Xi_eq_zero_iff_zeta (t : ℝ) : Xi t = 0 ↔ riemannZeta (1 / 2 + (t : ℂ) * I) = 0 := by
  rw [← xi_crit_eq_zero_iff, riemannXi_eq_strip (loop_crit_re t) (cc_crit_ne_one t)]
  have h0 : (1 / 2 + (t : ℂ) * I) ≠ 0 := loop_crit_ne_zero t
  have h1 : (1 / 2 + (t : ℂ) * I) - 1 ≠ 0 := sub_ne_zero.mpr (cc_crit_ne_one t)
  have hG : Gammaℝ (1 / 2 + (t : ℂ) * I) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (loop_crit_re t)
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero h0 h1) hG)
    · exact h
  · intro h; rw [h, mul_zero]

/-- **Under strict Laguerre, zeros on the line are simple.** -/
lemma lineZero_simple {t : ℝ} (hL : 0 < laguerreXi t) (hz : riemannZeta (1 / 2 + (t : ℂ) * I) = 0) :
    analyticOrderNatAt riemannZeta (1 / 2 + (t : ℂ) * I) = 1 := by
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  have hxi : riemannXi s = 0 := (xi_crit_eq_zero_iff t).mpr ((Xi_eq_zero_iff_zeta t).mpr hz)
  have hre : (riemannXi s).re = 0 := by rw [hxi, Complex.zero_re]
  rw [laguerreXi_eq, hre, zero_mul, add_zero] at hL
  have hd : deriv riemannXi s ≠ 0 := by
    intro h; rw [h, Complex.zero_im] at hL; simp at hL
  have h1 := (bl_analyticAt_xi s).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd
  have e : (fun z => riemannXi z - riemannXi s) = riemannXi := by funext z; rw [hxi, sub_zero]
  rw [e] at h1
  have h2 : analyticOrderAt riemannZeta s = 1 := by
    rw [← zetaOrder_eq_xiOrder (loop_crit_re t) (cc_crit_ne_one t), h1]
  unfold analyticOrderNatAt
  rw [h2]; rfl

/-- Under strict Laguerre, the odd-order zeros on the line in the window are exactly the zeros of `Ξ` there. -/
lemma lineOdd_eq_ncard {a b : ℝ} (hL : ∀ t ∈ Icc a b, 0 < laguerreXi t) :
    (∑ ρ ∈ (stripZeros_finite a b).toFinset,
        (if ρ.re = 1 / 2 ∧ Odd (analyticOrderNatAt riemannZeta ρ) then 1 else 0))
      = {t ∈ Icc a b | Xi t = 0}.ncard := by
  classical
  set Z := (stripZeros_finite a b).toFinset with hZ
  set S := Z.filter (fun ρ => ρ.re = 1 / 2 ∧ Odd (analyticOrderNatAt riemannZeta ρ)) with hS
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  rw [← hS]
  have himage : {t ∈ Icc a b | Xi t = 0} = (fun ρ : ℂ => ρ.im) '' (S : Set ℂ) := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨ht, hX⟩
      have hz := (Xi_eq_zero_iff_zeta t).mp hX
      refine ⟨1 / 2 + (t : ℂ) * I, ?_, by simp⟩
      rw [hS, Finset.mem_filter, hZ, Set.Finite.mem_toFinset]
      refine ⟨⟨hz, by simp, by simp; norm_num, by simpa using ht.1, by simpa using ht.2⟩, cc_crit_re t, ?_⟩
      rw [lineZero_simple (hL t ht) hz]
      exact odd_one
    · rintro ⟨ρ, hρ, rfl⟩
      rw [hS, Finset.mem_filter, hZ, Set.Finite.mem_toFinset] at hρ
      obtain ⟨⟨hz, _, _, ha, hb⟩, hre, _⟩ := hρ
      refine ⟨⟨ha, hb⟩, ?_⟩
      have hρ : ρ = 1 / 2 + (ρ.im : ℂ) * I := by
        apply Complex.ext <;> simp [hre]
      rw [Xi_eq_zero_iff_zeta, ← hρ]
      exact hz
  have hinj : Set.InjOn (fun ρ : ℂ => ρ.im) (S : Set ℂ) := by
    intro ρ₁ h₁ ρ₂ h₂ him
    rw [Finset.mem_coe, hS, Finset.mem_filter] at h₁ h₂
    apply Complex.ext
    · rw [h₁.2.1, h₂.2.1]
    · exact him
  rw [himage, hinj.ncard_image, Set.ncard_coe_finset]

/-- **Clock synchronization.** Under strict Laguerre on `[a, b]` and any `c > 0`, with
`Φ = ∫_a^b c (Ξ'² - ΞΞ'')/(c²Ξ² + Ξ'²)` the advance of the line's de Branges clock,
`N - Φ/π - 1 ≤ defect < N - Φ/π + 1`, where `N` counts all zeros with height in `[a, b]`. -/
theorem clock_synchronization {c a b : ℝ} (hc : 0 < c) (hab : a ≤ b) (hL : ∀ t ∈ Icc a b, 0 < laguerreXi t) :
    (zeroCount a b : ℝ) - (∫ t in a..b, c * laguerreXi t / (c ^ 2 * Xi t ^ 2 + XiD t ^ 2)) / π - 1
        ≤ heightDefect a b ∧
      (heightDefect a b : ℝ)
        < (zeroCount a b : ℝ) - (∫ t in a..b, c * laguerreXi t / (c ^ 2 * Xi t ^ 2 + XiD t ^ 2)) / π + 1 := by
  obtain ⟨_, hlo, hhi⟩ := laguerre_count hc hab hL
  have hadd := heightDefect_add a b
  rw [lineOdd_eq_ncard hL] at hadd
  have hcast : (heightDefect a b : ℝ) + ({t ∈ Icc a b | Xi t = 0}.ncard : ℝ) = (zeroCount a b : ℝ) := by
    rw [zeroCount]; exact_mod_cast hadd
  constructor <;> linarith

/-- **A window whose total count does not run a full tick ahead of the line clock is perfect:** every zero with
height in `[a, b]` is on the critical line and simple. -/
theorem window_perfect_of_clock {c a b : ℝ} (hc : 0 < c) (hab : a ≤ b) (hL : ∀ t ∈ Icc a b, 0 < laguerreXi t)
    (h : (zeroCount a b : ℝ) < (∫ t in a..b, c * laguerreXi t / (c ^ 2 * Xi t ^ 2 + XiD t ^ 2)) / π + 1) :
    ∀ ρ ∈ stripZeros a b, ρ.re = 1 / 2 ∧ analyticOrderNatAt riemannZeta ρ = 1 := by
  have hs := (clock_synchronization hc hab hL).2
  have hlt : heightDefect a b < 2 := by
    have : (heightDefect a b : ℝ) < 2 := by linarith
    exact_mod_cast this
  exact (heightDefect_eq_zero_iff a b).mp (heightDefect_eq_zero_of_lt_two hlt)

/-- Conversely, in a perfect window the total count is at most one tick ahead of the line clock. -/
theorem clock_of_window_perfect {c a b : ℝ} (hc : 0 < c) (hab : a ≤ b) (hL : ∀ t ∈ Icc a b, 0 < laguerreXi t)
    (hperf : ∀ ρ ∈ stripZeros a b, ρ.re = 1 / 2 ∧ analyticOrderNatAt riemannZeta ρ = 1) :
    (zeroCount a b : ℝ) ≤ (∫ t in a..b, c * laguerreXi t / (c ^ 2 * Xi t ^ 2 + XiD t ^ 2)) / π + 1 := by
  have h0 := (heightDefect_eq_zero_iff a b).mpr hperf
  have hs := (clock_synchronization hc hab hL).1
  rw [h0] at hs
  push_cast at hs
  linarith

end Generations
