import OAI.Bridge.CMStripLevel
import OAI.Bridge.BrandtProbe.DualConductor
import OAI.Bridge.BrandtProbe.LevelLogDeriv
import OAI.Bridge.FreeItems

/-!
# Edge data of the level's explicit formula (track L3b, 2026-10-24)

Write `Λ = L.Lam := completed L.coeff L.D L.q` for the level's completed function. These are the **four edges of the
rectangle** `[a,b] × [−T,T]` for the level's explicit formula (argument principle for `Λ'/Λ`):

* **Right edge** (`Re s = b > 9/2`): `Λ'/Λ(s) = log(√q/2π) + ψ(s) − Σ Λ_a(n) n^{−s}`, the von Mangoldt series of the level
  (`= Λ_η` on the window) (`logDeriv_Lam_right`).
* **Left edge** (`Re s = a < −1/2`): `Λ'/Λ(s) = −(Λ_D)'/Λ_D(2−s)` (`logDeriv_Lam_left_swap`), and in explicit form
  `log(√q/2π) − log((q/N₀)/4π²) − ψ(2−s) − (1+R)'/(1+R)(2−s)`: the conductor is `q/N₀ = |D|` and the dual remainder
  `1 + R` (`logDeriv_Lam_left`).
* **Horizontal edges** (`Im s = ±T`): the tail, bounded later. Here: `Λ` is entire and not identically zero
  (`Lam_differentiable`, `Lam_not_identically_zero`), so it has finitely many zeros in every box
  (`zeros_finite_in_rect`), a height `T ∈ [T₀, T₀+1]` avoids all of them (`exists_rect_boundary_zero_free`), and the edge
  integral `hEdge` is well defined there (`hEdge_intervalIntegrable`). No size bound is attempted.

The residue theorem that joins these to the zero sum is `ArgumentPrinciple.lean`, not here.

Zero-free region: `Λ ≠ 0` on `Re s ≥ 7/2` (`Lam_ne_zero_of_large_re`), from `Level.LSeries_ne_zero`
(`|𝒮(s) − 6| < 6`), a better bound than `9/2`.

Branch: `Complex.log` of a positive real is `Real.log` (`Complex.ofReal_log`); in `logDeriv_Lam_right` the term is
`Complex.log (((√q/(2π) : ℝ)) : ℂ)`, equal to `((Real.log (√q/(2π)) : ℝ) : ℂ)`.
-/

namespace OAI

noncomputable section
open Filter Topology Complex
open scoped Real

namespace Bridge.CMStrip
open Bridge.WeilWindow SevenEighths.HeckeFamily Bridge.CMWindow

variable {η : Character}

namespace StripLevel

variable (L : StripLevel η)

/-- The level's completed function `Λ = completed coeff D q`. -/
abbrev Lam : ℂ → ℂ := completed L.coeff L.D L.q

/-- The scale `√q/(2π) > 0`. -/
lemma sqrtScale_pos : 0 < Real.sqrt L.q / (2 * π) := by
  have := Real.sqrt_pos.mpr L.q_pos
  positivity

lemma sqrtScale_ne : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ≠ 0 := by
  exact_mod_cast (sqrtScale_pos L).ne'

/-- **`Λ` is entire.** -/
theorem Lam_differentiable : Differentiable ℂ L.Lam :=
  ThetaAux.completed_differentiable L.q_pos L.norm_coeff_le L.dual_bound

/-- `Λ = c · (√q/2π)^s · Γ(s) · F(s)` where `Γ(s) ≠ 0`. -/
lemma Lam_eq_of_Gamma_ne {s : ℂ} (hΓ : Complex.Gamma s ≠ 0) :
    L.Lam s = L.c * ((((Real.sqrt L.q / (2 * π) : ℝ) : ℂ) ^ s * Complex.Gamma s) * L.F s) := by
  have hAs : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl (sqrtScale_ne L)
  have hc := L.c_ne
  unfold StripLevel.F
  field_simp

/-- **`Λ ≠ 0` for `Re s ≥ 7/2`** (explicit bound; `Λ = (√q/2π)^s Γ(s) · LSeries coeff s`, and
`|LSeries coeff s − 6| < 6` there). -/
theorem Lam_ne_zero_of_large_re {s : ℂ} (hs : 7 / 2 ≤ s.re) : L.Lam s ≠ 0 := by
  have hs0 : 0 < s.re := by linarith
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have hAs : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl (sqrtScale_ne L)
  have hF : L.F s = L.c⁻¹ * LSeries L.coeff s := L.F_eq_LSeries (by linarith)
  have hL : LSeries L.coeff s ≠ 0 := L.LSeries_ne_zero s hs
  rw [Lam_eq_of_Gamma_ne L hΓ, hF]
  have hc := L.c_ne
  exact mul_ne_zero hc (mul_ne_zero (mul_ne_zero hAs hΓ) (mul_ne_zero (inv_ne_zero hc) hL))

/-- **`Λ` is not identically zero.** -/
theorem Lam_not_identically_zero : ∃ s, L.Lam s ≠ 0 :=
  ⟨7 / 2, L.Lam_ne_zero_of_large_re (by norm_num)⟩


/-- `Λ` is analytic everywhere. -/
lemma Lam_analyticOnNhd : AnalyticOnNhd ℂ L.Lam Set.univ :=
  fun z _ => (Lam_differentiable L).analyticAt z

/-! ### The right edge -/

/-- **Right edge.** For `Re s > 9/2`:
`Λ'/Λ(s) = log(√q/2π) + ψ(s) − Σ_n Λ_a(n) n^{−s}`, with `Λ_a = vonMangoldtOf levelArith levelInv` the level's von
Mangoldt coefficients (`= Λ_η` on the window `n < N`, `logDeriv_F_eq_vonMangoldt_window`), `ψ = logDeriv Γ`, and
`log` the principal branch (of the positive real `√q/2π`, so `= Real.log`). -/
theorem logDeriv_Lam_right {s : ℂ} (hs : 9 / 2 < s.re) :
    logDeriv L.Lam s =
      Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma s
        - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) s := by
  have hs0 : 0 < s.re := by linarith
  set a : ℝ := Real.sqrt L.q / (2 * π) with ha_def
  have hac : (a : ℂ) ≠ 0 := sqrtScale_ne L
  have hc := L.c_ne
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have hΓd : DifferentiableAt ℂ Complex.Gamma s := by
    refine Complex.differentiableAt_Gamma s (fun m hm => ?_)
    have := congrArg Complex.re hm
    simp at this
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hA0 : (a : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hac
  have hAd : HasDerivAt (fun t : ℂ => (a : ℂ) ^ t) ((a : ℂ) ^ s * Complex.log a) s :=
    by simpa using (hasDerivAt_id s).const_cpow (Or.inl hac)
  have hlA : logDeriv (fun t : ℂ => (a : ℂ) ^ t) s = Complex.log a := by
    rw [logDeriv_apply, hAd.deriv]; field_simp
  have hFd : DifferentiableAt ℂ L.F s :=
    (L.F_differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (0:ℝ) < s.re from hs0)))
  have hFne : L.F s ≠ 0 := by
    rw [L.F_eq_LSeries (by linarith)]
    exact mul_ne_zero (inv_ne_zero hc) (L.LSeries_ne_zero s (by linarith))
  have hev : L.Lam =ᶠ[𝓝 s]
      fun t => L.c * (((a : ℂ) ^ t * Complex.Gamma t) * L.F t) := by
    have hopen : {t : ℂ | 0 < t.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs0
    filter_upwards [hopen] with t ht
    exact Lam_eq_of_Gamma_ne L (Complex.Gamma_ne_zero_of_re_pos ht)
  rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_const_mul s L.c hc]
  rw [logDeriv_fun_mul (f := fun t : ℂ => (a : ℂ) ^ t * Complex.Gamma t) (g := L.F) s
    (mul_ne_zero hA0 hΓ) hFne (hAd.differentiableAt.mul hΓd) hFd,
    logDeriv_fun_mul (f := fun t : ℂ => (a : ℂ) ^ t) (g := Complex.Gamma) s hA0 hΓ
      hAd.differentiableAt hΓd, hlA, logDeriv_F_eq_vonMangoldt_levelInv L hs]
  ring

/-- The same with `Real.log`. -/
theorem logDeriv_Lam_right_real {s : ℂ} (hs : 9 / 2 < s.re) :
    logDeriv L.Lam s =
      ((Real.log (Real.sqrt L.q / (2 * π)) : ℝ) : ℂ) + logDeriv Complex.Gamma s
        - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) s := by
  rw [logDeriv_Lam_right L hs, Complex.ofReal_log (sqrtScale_pos L).le]

/-! ### The left edge -/

/-- **Left edge, swap form.** `Λ'/Λ(s) = −(Λ_D)'/Λ_D(2−s)` for every `s` (`Λ_D = completed D coeff q`), by
`completed_swap` and the chain rule. No Gamma hypotheses are needed: both sides are `0` at a zero by the Lean
convention `logDeriv = deriv / f`. -/
theorem logDeriv_Lam_left_swap (s : ℂ) :
    logDeriv L.Lam s = -logDeriv (completed L.D L.coeff L.q) (2 - s) := by
  have hD : Differentiable ℂ (completed L.D L.coeff L.q) :=
    ThetaAux.completed_differentiable L.q_pos L.dual_bound L.norm_coeff_le
  have h2s : DifferentiableAt ℂ (fun t : ℂ => 2 - t) s := by fun_prop
  have hfun : L.Lam = fun t => -(completed L.D L.coeff L.q (2 - t)) := funext fun t => completed_swap L t
  rw [hfun, logDeriv_neg]
  rw [logDeriv_fun_comp (f := completed L.D L.coeff L.q) (hD (2 - s)) h2s]
  have : deriv (fun t : ℂ => 2 - t) s = -1 := by simp
  rw [this]; ring

/-- **Left edge, explicit form.** On `Re s < −1/2`, with `N₀` the first nonzero dual index and `Γ(s), Γ(2−s),
1 + R(2−s) ≠ 0` and `1 + R` differentiable at `2 − s` (the hypotheses of `FreeItems.logDeriv_F_conductor`):
`Λ'/Λ(s) = log(√q/2π) − log((q/N₀)/4π²) − ψ(2−s) − (1+R)'/(1+R)(2−s)`.
(The `ψ(s)` terms of `log A + ψ(s) + F'/F` cancel.) -/
theorem logDeriv_Lam_left (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0) (hD : ∀ n < N₀, L.D n = 0) {s : ℂ}
    (hs : s.re < -1 / 2) (hΓ : Complex.Gamma s ≠ 0) (hΓ2 : Complex.Gamma (2 - s) ≠ 0)
    (hR : 1 + R L N₀ (2 - s) ≠ 0)
    (hRd : DifferentiableAt ℂ (fun w => 1 + R L N₀ w) (2 - s)) :
    logDeriv L.Lam s =
      Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ))
        - Complex.log (((L.q / N₀) / (4 * π ^ 2) : ℝ) : ℂ)
        - logDeriv Complex.Gamma (2 - s) - logDeriv (fun w => 1 + R L N₀ w) (2 - s) := by
  set a : ℝ := Real.sqrt L.q / (2 * π) with ha_def
  have hac : (a : ℂ) ≠ 0 := sqrtScale_ne L
  have hc := L.c_ne
  have hN0 : N₀ ≠ 0 := fun h => hN₀ (h ▸ D_zero L)
  have hNc : (N₀ : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hΓd : ∀ t : ℂ, Complex.Gamma t ≠ 0 → DifferentiableAt ℂ Complex.Gamma t := by
    intro t ht
    apply Complex.differentiableAt_Gamma
    intro m hm
    exact ht (hm ▸ Complex.Gamma_neg_nat_eq_zero m)
  have hΓs := hΓd s hΓ
  have hΓ2s := hΓd (2 - s) hΓ2
  have h2s : DifferentiableAt ℂ (fun t : ℂ => 2 - t) s := by fun_prop
  have hA0 : (a : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hac
  have hAd : HasDerivAt (fun t : ℂ => (a : ℂ) ^ t) ((a : ℂ) ^ s * Complex.log a) s :=
    by simpa using (hasDerivAt_id s).const_cpow (Or.inl hac)
  have hlA : logDeriv (fun t : ℂ => (a : ℂ) ^ t) s = Complex.log a := by
    rw [logDeriv_apply, hAd.deriv]; field_simp
  -- F at s: differentiable (Γ ≠ 0 nearby, `Λ` entire) and nonzero
  have hFeq : L.F s = -(L.D N₀ / (L.c * N₀)) * (((L.q / N₀) / (4 * π ^ 2) : ℂ)) ^ (1 - s) *
      (Complex.Gamma (2 - s) / Complex.Gamma s) * (1 + R L N₀ (2 - s)) :=
    F_eq_conductor_form L N₀ hN₀ hD hs hΓ
  have hFne : L.F s ≠ 0 := by
    rw [hFeq]
    have hq : (((L.q / N₀) / (4 * π ^ 2) : ℝ) : ℂ) ≠ 0 := by
      have := L.q_pos
      have : 0 < (L.q / N₀) / (4 * π ^ 2) := by
        have : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero hN0
        positivity
      exact_mod_cast this.ne'
    have hq' : (((L.q / N₀) / (4 * π ^ 2) : ℂ)) ^ (1 - s) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
      left
      have : (((L.q / N₀) / (4 * π ^ 2) : ℂ)) = (((L.q / N₀) / (4 * π ^ 2) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this]; exact hq
    refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hN₀ (mul_ne_zero hc hNc))) hq')
      (div_ne_zero hΓ2 hΓ) |> fun h => mul_ne_zero h hR
  have hFd : DifferentiableAt ℂ L.F s := by
    have hG : ∀ᶠ t in 𝓝 s, Complex.Gamma t ≠ 0 := hΓs.continuousAt.eventually_ne hΓ
    have hev : L.F =ᶠ[𝓝 s] fun t => L.c⁻¹ * (L.Lam t / ((a : ℂ) ^ t * Complex.Gamma t)) := by
      filter_upwards with t
      unfold StripLevel.F
      rw [div_div, mul_comm, ← div_div]
      rw [ha_def]
      ring
    have hd : DifferentiableAt ℂ (fun t => L.c⁻¹ * (L.Lam t / ((a : ℂ) ^ t * Complex.Gamma t))) s :=
      (((Lam_differentiable L) s).div (hAd.differentiableAt.mul hΓs) (mul_ne_zero hA0 hΓ)).const_mul _
    exact hd.congr_of_eventuallyEq hev
  have hev : L.Lam =ᶠ[𝓝 s]
      fun t => L.c * (((a : ℂ) ^ t * Complex.Gamma t) * L.F t) := by
    have hG : ∀ᶠ t in 𝓝 s, Complex.Gamma t ≠ 0 := hΓs.continuousAt.eventually_ne hΓ
    filter_upwards [hG] with t ht
    exact Lam_eq_of_Gamma_ne L ht
  have hLogF := FreeItems.logDeriv_F_conductor L N₀ hN₀ hD hs hΓ hΓ2 hR hRd
  rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_const_mul s L.c hc]
  rw [logDeriv_fun_mul (f := fun t : ℂ => (a : ℂ) ^ t * Complex.Gamma t) (g := L.F) s
    (mul_ne_zero hA0 hΓ) hFne (hAd.differentiableAt.mul hΓs) hFd,
    logDeriv_fun_mul (f := fun t : ℂ => (a : ℂ) ^ t) (g := Complex.Gamma) s hA0 hΓ
      hAd.differentiableAt hΓs, hlA, hLogF]
  ring

/-! ### The zeros in a box, and the horizontal edges -/

/-- The closed box `{a ≤ Re s ≤ b, |Im s| ≤ T}` is compact. -/
lemma isCompact_box (a b T : ℝ) :
    IsCompact {s : ℂ | a ≤ s.re ∧ s.re ≤ b ∧ |s.im| ≤ T} := by
  have hcl : IsClosed {s : ℂ | a ≤ s.re ∧ s.re ≤ b ∧ |s.im| ≤ T} := by
    refine IsClosed.inter (isClosed_le continuous_const Complex.continuous_re) ?_
    refine IsClosed.inter (isClosed_le Complex.continuous_re continuous_const) ?_
    exact isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) (|a| + |b| + |T|)) hcl ?_
  intro s ⟨h1, h2, h3⟩
  have h3 : |s.im| ≤ |T| := h3.trans (le_abs_self T)
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    _ ≤ (|a| + |b|) + |T| := by
        have : |s.re| ≤ |a| + |b| := by
          rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b,
            abs_nonneg a, abs_nonneg b]
        linarith
    _ = |a| + |b| + |T| := rfl

/-- **Finitely many zeros in every box.** `Λ` is entire and not identically zero, so its zeros are isolated, hence
finite on the compact box `{a ≤ Re s ≤ b, |Im s| ≤ T}`. -/
theorem zeros_finite_in_rect (a b T : ℝ) :
    {s : ℂ | L.Lam s = 0 ∧ a ≤ s.re ∧ s.re ≤ b ∧ |s.im| ≤ T}.Finite := by
  by_contra hinf
  have hinf' : {s : ℂ | L.Lam s = 0 ∧ a ≤ s.re ∧ s.re ≤ b ∧ |s.im| ≤ T}.Infinite := hinf
  have hK := isCompact_box a b T
  have hsub : {s : ℂ | L.Lam s = 0 ∧ a ≤ s.re ∧ s.re ≤ b ∧ |s.im| ≤ T} ⊆
      {s : ℂ | a ≤ s.re ∧ s.re ≤ b ∧ |s.im| ≤ T} := fun s hs => hs.2
  obtain ⟨x, -, hx⟩ := hinf'.exists_accPt_of_subset_isCompact hK hsub
  rw [accPt_iff_frequently_nhdsNE] at hx
  have hfreq : ∃ᶠ z in 𝓝[≠] x, L.Lam z = 0 := hx.mono fun z hz => hz.1
  have := (Lam_analyticOnNhd L).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ x) hfreq
  obtain ⟨s, hs⟩ := Lam_not_identically_zero L
  exact hs (this (Set.mem_univ s))

/-- **A zero-free height.** For every `T₀`, some `T ∈ [T₀, T₀+1]` has no zero of `Λ` on the two horizontal segments
`Im s = ±T`, `a ≤ Re s ≤ b`. -/
theorem exists_rect_boundary_zero_free (a b T₀ : ℝ) :
    ∃ T : ℝ, T₀ ≤ T ∧ T ≤ T₀ + 1 ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0 := by
  have hfin := L.zeros_finite_in_rect a b (|T₀| + 1 + 1)
  have hbad : (Set.image (fun s : ℂ => |s.im|)
      {s : ℂ | L.Lam s = 0 ∧ a ≤ s.re ∧ s.re ≤ b ∧ |s.im| ≤ |T₀| + 1 + 1}).Finite := hfin.image _
  have hinf : (Set.Icc T₀ (T₀ + 1)).Infinite := Set.Icc_infinite (by linarith)
  obtain ⟨T, hT, hTn⟩ := (hinf.sdiff hbad).nonempty
  refine ⟨T, hT.1, hT.2, fun s hs1 hs2 hsT h0 => hTn ⟨s, ⟨h0, hs1, hs2, ?_⟩, hsT⟩⟩
  rw [hsT]
  have := hT.2
  linarith [le_abs_self T₀]

/-- **The horizontal edge integral** `∫_a^b h(x + iT) · (Λ'/Λ)(x + iT) dx`. -/
def hEdge (a b T : ℝ) (h : ℂ → ℂ) : ℂ :=
  ∫ x in a..b, h ((x : ℂ) + T * Complex.I) * logDeriv L.Lam ((x : ℂ) + T * Complex.I)

/-- `Λ'/Λ` is continuous along a horizontal segment on which `Λ` has no zero. -/
theorem continuousOn_logDeriv_Lam_horizontal (a b T : ℝ)
    (hz : ∀ x ∈ Set.uIcc a b, L.Lam ((x : ℂ) + T * Complex.I) ≠ 0) :
    ContinuousOn (fun x : ℝ => logDeriv L.Lam ((x : ℂ) + T * Complex.I)) (Set.uIcc a b) := by
  have hL : Continuous L.Lam := (Lam_differentiable L).continuous
  have hd : Continuous (deriv L.Lam) :=
    ((Lam_differentiable L).contDiff (n := 1)).continuous_deriv le_rfl
  have hl : Continuous fun x : ℝ => (x : ℂ) + T * Complex.I := by fun_prop
  have : (fun x : ℝ => logDeriv L.Lam ((x : ℂ) + T * Complex.I)) =
      fun x : ℝ => deriv L.Lam ((x : ℂ) + T * Complex.I) / L.Lam ((x : ℂ) + T * Complex.I) := by
    funext x; rw [logDeriv_apply]
  rw [this]
  exact (hd.comp hl).continuousOn.div (hL.comp hl).continuousOn hz

/-- **The horizontal edge integrand is interval integrable** when `Λ` has no zero on the segment and `h` is continuous
along it. -/
theorem hEdge_intervalIntegrable (a b T : ℝ) (h : ℂ → ℂ)
    (hz : ∀ x ∈ Set.uIcc a b, L.Lam ((x : ℂ) + T * Complex.I) ≠ 0)
    (hh : ContinuousOn (fun x : ℝ => h ((x : ℂ) + T * Complex.I)) (Set.uIcc a b)) :
    IntervalIntegrable
      (fun x : ℝ => h ((x : ℂ) + T * Complex.I) * logDeriv L.Lam ((x : ℂ) + T * Complex.I))
      MeasureTheory.volume a b :=
  (hh.mul (continuousOn_logDeriv_Lam_horizontal L a b T hz)).intervalIntegrable

/-- **Well-definedness at a boundary-free height.** If `Λ` has no zero on `Im s = ±T`, `a ≤ Re s ≤ b` (as given by
`exists_rect_boundary_zero_free`) and `h` is continuous along the segment `Im s = T'` with `|T'| = T`, the integrand of
`hEdge a b T' h` is interval integrable. This covers both horizontal edges `T' = ±T`. -/
theorem hEdge_integrable_of_boundary_zero_free {a b T T' : ℝ} (hab : a ≤ b) (h : ℂ → ℂ)
    (hz : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0) (hT' : |T'| = T)
    (hh : ContinuousOn (fun x : ℝ => h ((x : ℂ) + T' * Complex.I)) (Set.uIcc a b)) :
    IntervalIntegrable
      (fun x : ℝ => h ((x : ℂ) + T' * Complex.I) * logDeriv L.Lam ((x : ℂ) + T' * Complex.I))
      MeasureTheory.volume a b := by
  refine hEdge_intervalIntegrable L a b T' h (fun x hx => ?_) hh
  rw [Set.uIcc_of_le hab] at hx
  exact hz _ (by simpa using hx.1) (by simpa using hx.2) (by simpa using hT')

end StripLevel

end Bridge.CMStrip
end
end OAI
#print axioms OAI.Bridge.CMStrip.StripLevel.Lam_differentiable
#print axioms OAI.Bridge.CMStrip.StripLevel.Lam_ne_zero_of_large_re
#print axioms OAI.Bridge.CMStrip.StripLevel.Lam_not_identically_zero
#print axioms OAI.Bridge.CMStrip.StripLevel.logDeriv_Lam_right
#print axioms OAI.Bridge.CMStrip.StripLevel.logDeriv_Lam_right_real
#print axioms OAI.Bridge.CMStrip.StripLevel.logDeriv_Lam_left_swap
#print axioms OAI.Bridge.CMStrip.StripLevel.logDeriv_Lam_left
#print axioms OAI.Bridge.CMStrip.StripLevel.zeros_finite_in_rect
#print axioms OAI.Bridge.CMStrip.StripLevel.exists_rect_boundary_zero_free
#print axioms OAI.Bridge.CMStrip.StripLevel.continuousOn_logDeriv_Lam_horizontal
#print axioms OAI.Bridge.CMStrip.StripLevel.hEdge_intervalIntegrable
#print axioms OAI.Bridge.CMStrip.StripLevel.hEdge_integrable_of_boundary_zero_free
