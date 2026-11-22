import RH_DeepEquiv

/-!
# The stopped hole: deep RH as the flip's fixed point of the flow

Deep RH's one term is the pixel `P(v) = ψ₀(v) v^{−½}/log v` (`RH.DeepEquiv`: the sharp Euler product converges iff
`|P| → 0`). Flowing it for time `δ` means averaging it over the front `[x, (1 + δ) x]` (`flowPix`). Flipping the flow's direction
sends `δ` to `−δ` and fixes only `δ = 0`, where no time flows: the pixel itself, the stopped (extremal) hole.

- `flowPix_bound`: for every flow time `δ ∈ (0, 1]`, under GRH, `|flowPix δ x| ≤ K/(δ log x)`, so each flowed pixel tends to 0
  (`flowPix_tendsto_fixed`). The bound has `1/δ` in it and says nothing as the hole stops.
- `psiLittleO_iff_uniformStop`: `ψ₀(x, χ) = o(√x log x)` iff the flowed pixels tend to 0 uniformly in `δ ∈ (0, 1]`. One
  direction averages a small function. The other lets `δ → 0⁺`, where `flowPix δ x → P(x)` because `ψ₀` is right-continuous
  (`flowPix_tendsto_pix`).
- `deepRH_iff_uniformStop`: deep RH in Euler product form, everywhere on the line, for every primitive character, is the
  uniform stop for every primitive character, from `EveryCharacter` and from the outside construction's two inputs.
-/

set_option autoImplicit false

namespace RH.StoppedHole

open Filter Topology RH.ZeroDist RH.IntegralConv RH.EulerLog RH.DeepEquiv Formalism.BasicNotions Formalism.MainNotions
  GlobalTheory.Fc

/-- **The pixel**: deep RH's one term at height 0, `ψ₀(v) v^{−½}/log v`. -/
noncomputable def pix {q : ℕ} (χ : DirichletCharacter ℂ q) (v : ℝ) : ℂ := GlobalTheoryTheory.psi0 χ v * Gw 0 v

/-- **The pixel flowed for time `δ`**: its average over the front `[x, (1 + δ) x]`. -/
noncomputable def flowPix {q : ℕ} (χ : DirichletCharacter ℂ q) (δ x : ℝ) : ℂ :=
  (1 / ((δ * x : ℝ) : ℂ)) * ∫ v in x..((1 + δ) * x), pix χ v

/-- **The stopped hole**: the flowed pixels tend to 0 uniformly in the flow time `δ ∈ (0, 1]`. -/
def UniformStop {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ‖flowPix χ δ x‖ ≤ ε

/-- The pixel's size: `|P(v)| = |ψ₀(v)|/(√v log v)` for `v > 1`. -/
theorem pix_norm {q : ℕ} (χ : DirichletCharacter ℂ q) {v : ℝ} (hv : 1 < v) :
    ‖pix χ v‖ = ‖GlobalTheoryTheory.psi0 χ v‖ / (Real.sqrt v * Real.log v) :=
  boundary_norm χ 0 hv

/-- The pixel is measurable. -/
theorem measurable_pix {q : ℕ} (χ : DirichletCharacter ℂ q) : Measurable (pix χ) := by
  unfold pix Gw
  exact (measurable_psi0 χ).mul ((Complex.measurable_ofReal.pow_const _).div
    (Complex.measurable_ofReal.comp Real.measurable_log))

/-- **As the flow time goes to 0 the flowed pixel is the pixel**: `flowPix δ x → P(x)` as `δ → 0⁺`, for `x > 1` (`ψ₀` is
right-continuous). -/
theorem flowPix_tendsto_pix {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 < x) :
    Tendsto (fun δ : ℝ => flowPix χ δ x) (𝓝[>] 0) (𝓝 (pix χ x)) := by
  have hx0 : 0 < x := by linarith
  have hc : ContinuousWithinAt (pix χ) (Set.Ioi x) x :=
    (continuousWithinAt_Ioi_psi0 χ hx0.le).mul (hasDerivAt_Gw 0 hx).continuousAt.continuousWithinAt
  have hD : HasDerivWithinAt (fun u => ∫ v in x..u, pix χ v) (pix χ x) (Set.Ioi x) x := by
    have h := intervalIntegral.integral_hasDerivWithinAt_right (a := x) (b := x) (s := Set.Ici x) (t := Set.Ioi x)
      IntervalIntegrable.refl (measurable_pix χ).aestronglyMeasurable.stronglyMeasurableAtFilter hc
    exact h.mono Set.Ioi_subset_Ici_self
  have hS := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).1 hD
  have hmap : Tendsto (fun δ : ℝ => (1 + δ) * x) (𝓝[>] 0) (𝓝[>] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun δ : ℝ => (1 + δ) * x) (𝓝 0) (𝓝 ((1 + 0) * x)) :=
        ((continuous_const.add continuous_id).mul continuous_const).tendsto 0
      rw [add_zero, one_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ0 : 0 < δ := hδ
      show x < (1 + δ) * x
      nlinarith
  refine (hS.comp hmap).congr fun δ => ?_
  simp only [Function.comp_apply, slope, intervalIntegral.integral_same, vsub_eq_sub, sub_zero, flowPix]
  rw [Complex.real_smul, show (1 + δ) * x - x = δ * x by ring, Complex.ofReal_inv, one_div]

/-- **Deep RH is the stopped hole**: `ψ₀(x, χ) = o(√x log x)` iff the flowed pixels tend to 0 uniformly in the flow time. On
the deep RH route: the one open statement, read as the uniform limit at the flip's fixed point. -/
theorem psiLittleO_iff_uniformStop {q : ℕ} (χ : DirichletCharacter ℂ q) :
    RH.ExplicitPull.PsiLittleO χ ↔ UniformStop χ := by
  constructor
  · intro hP ε hε
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (hP.eventually (eventually_lt_nhds hε))
    refine ⟨max X₀ 2, fun x hx δ hδ hδ1 => ?_⟩
    have hx2 : 2 ≤ x := le_of_max_le_right hx
    have hxX : X₀ ≤ x := le_of_max_le_left hx
    have hx0 : 0 < x := by linarith
    have hxy : x ≤ (1 + δ) * x := by nlinarith
    have hb : ‖∫ v in x..((1 + δ) * x), pix χ v‖ ≤ ε * |(1 + δ) * x - x| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
      rw [Set.uIoc_of_le hxy] at hv
      have hv1 : 1 < v := by linarith [hv.1]
      rw [pix_norm χ hv1]
      exact (hX₀ v (by linarith [hv.1])).le
    rw [show |(1 + δ) * x - x| = δ * x by rw [abs_of_nonneg (by nlinarith)]; ring] at hb
    have hδx : 0 < δ * x := mul_pos hδ hx0
    unfold flowPix
    rw [norm_mul, norm_div, norm_one, Complex.norm_of_nonneg hδx.le]
    calc 1 / (δ * x) * ‖∫ v in x..((1 + δ) * x), pix χ v‖ ≤ 1 / (δ * x) * (ε * (δ * x)) :=
          mul_le_mul_of_nonneg_left hb (one_div_pos.2 hδx).le
      _ = ε := by field_simp
  · intro hU
    unfold RH.ExplicitPull.PsiLittleO
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨X, hX⟩ := hU (ε / 2) (half_pos hε)
    refine ⟨max X 2, fun u hu => ?_⟩
    have hu2 : 2 ≤ u := le_of_max_le_right hu
    have huX : X ≤ u := le_of_max_le_left hu
    have hu1 : 1 < u := by linarith
    have hle : ‖pix χ u‖ ≤ ε / 2 := by
      refine le_of_tendsto (flowPix_tendsto_pix χ hu1).norm ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
      exact hX u huX δ hδ.1 hδ.2.le
    rw [pix_norm χ hu1] at hle
    have h0 : 0 ≤ ‖GlobalTheoryTheory.psi0 χ u‖ / (Real.sqrt u * Real.log u) :=
      div_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hu1.le))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    linarith

/-- **Every flowed pixel tends to 0 under GRH, with the price `1/δ`**: `|flowPix δ x| ≤ K/(δ log x)` for `δ ∈ (0, 1]` and
`x ≥ e`. -/
theorem flowPix_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ x : ℝ, 0 < δ → δ ≤ 1 → Real.exp 1 ≤ x → ‖flowPix χ δ x‖ ≤ K / (δ * Real.log x) := by
  obtain ⟨K, hK0, hK⟩ := RH.PsiOne.psiOne_bound χ hχ hG
  refine ⟨K * (‖sPt 0‖ + 4), mul_nonneg hK0 (by positivity), fun δ x hδ hδ1 hx => ?_⟩
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hx2 : 2 ≤ x := he2.trans hx
  have hx0 : 0 < x := by linarith
  have hxy : x ≤ (1 + δ) * x := by nlinarith
  have hy2 : (1 + δ) * x ≤ 2 * x := by nlinarith
  have hL : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
  have hL0 : 0 < Real.log x := by linarith
  have hpos : ∀ v ∈ Set.uIcc x ((1 + δ) * x), 1 < v := fun v hv => by
    rw [Set.uIcc_of_le hxy] at hv; linarith [hv.1]
  have hbp : ∫ v in x..((1 + δ) * x), pix χ v =
      Gw 0 ((1 + δ) * x) * RH.PsiOne.psiOne χ ((1 + δ) * x) - Gw 0 x * RH.PsiOne.psiOne χ x -
        ∫ v in x..((1 + δ) * x), (-kw 0 v) * RH.PsiOne.psiOne χ v := by
    rw [show (∫ v in x..((1 + δ) * x), pix χ v) =
      ∫ v in x..((1 + δ) * x), Gw 0 v * GlobalTheoryTheory.psi0 χ v from
        intervalIntegral.integral_congr fun v _ => mul_comm _ _]
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
      (u := Gw 0) (v := RH.PsiOne.psiOne χ) (u' := fun v => -kw 0 v)
      (continuousOn_Gw 0 hpos) ?_ ?_ ?_ ?_ (RH.SmoothedPsi.psi0_intervalIntegrable χ x ((1 + δ) * x))
    · exact (intervalIntegral.continuous_primitive
        (fun a b => RH.SmoothedPsi.psi0_intervalIntegrable χ a b) 1).continuousOn
    · intro v hv
      rw [min_eq_left hxy, max_eq_right hxy] at hv
      exact (hasDerivAt_Gw 0 (by linarith [hv.1])).hasDerivWithinAt
    · intro v hv
      rw [min_eq_left hxy, max_eq_right hxy] at hv
      exact hasDerivWithinAt_psiOne χ (by linarith [hv.1])
    · exact (continuousOn_kw 0 hpos).neg.intervalIntegrable
  have hb1 : ‖Gw 0 ((1 + δ) * x) * RH.PsiOne.psiOne χ ((1 + δ) * x)‖ ≤ K * (2 * x) / Real.log x :=
    (norm_Gw_mul_le 0 (by linarith) _ (hK _ (by linarith))).trans
      (div_le_div₀ (mul_nonneg hK0 (by linarith)) (mul_le_mul_of_nonneg_left hy2 hK0) hL0
        (Real.log_le_log hx0 hxy))
  have hb2 : ‖Gw 0 x * RH.PsiOne.psiOne χ x‖ ≤ K * x / Real.log x :=
    norm_Gw_mul_le 0 (by linarith) _ (hK x (by linarith))
  have hb3 : ‖∫ v in x..((1 + δ) * x), (-kw 0 v) * RH.PsiOne.psiOne χ v‖ ≤
      (‖sPt 0‖ + 1) * K / Real.log x * |(1 + δ) * x - x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [Set.uIoc_of_le hxy] at hv
    have hv1 : 1 < v := by linarith [hv.1]
    have hv0 : 0 < v := by linarith
    have hlv : Real.log x ≤ Real.log v := Real.log_le_log hx0 hv.1.le
    have hkw := norm_kw_le 0 hv1 (hL.trans hlv)
    have hk := hK v hv1.le
    have hsK : 0 ≤ (‖sPt 0‖ + 1) * K := mul_nonneg (by positivity) hK0
    rw [norm_mul, norm_neg]
    calc ‖kw 0 v‖ * ‖RH.PsiOne.psiOne χ v‖ ≤
          (v ^ (-(3 : ℝ) / 2) * ((‖sPt 0‖ + 1) / Real.log v)) * (K * v ^ ((3 : ℝ) / 2)) :=
          mul_le_mul hkw hk (norm_nonneg _)
            (mul_nonneg (Real.rpow_nonneg hv0.le _) (div_nonneg (by positivity) (by linarith)))
      _ = (‖sPt 0‖ + 1) * K / Real.log v * (v ^ (-(3 : ℝ) / 2) * v ^ ((3 : ℝ) / 2)) := by ring
      _ = (‖sPt 0‖ + 1) * K / Real.log v := by rw [← Real.rpow_add hv0]; norm_num
      _ ≤ (‖sPt 0‖ + 1) * K / Real.log x := div_le_div_of_nonneg_left hsK hL0 hlv
  rw [show |(1 + δ) * x - x| = δ * x by rw [abs_of_nonneg (by nlinarith)]; ring] at hb3
  have hN : ‖Gw 0 ((1 + δ) * x) * RH.PsiOne.psiOne χ ((1 + δ) * x) - Gw 0 x * RH.PsiOne.psiOne χ x -
      ∫ v in x..((1 + δ) * x), (-kw 0 v) * RH.PsiOne.psiOne χ v‖ ≤
      K * (2 * x) / Real.log x + K * x / Real.log x + (‖sPt 0‖ + 1) * K / Real.log x * (δ * x) :=
    (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hb1 hb2)) hb3)
  have hδx : 0 < δ * x := mul_pos hδ hx0
  unfold flowPix
  rw [norm_mul, norm_div, norm_one, Complex.norm_of_nonneg hδx.le, hbp]
  calc 1 / (δ * x) * ‖Gw 0 ((1 + δ) * x) * RH.PsiOne.psiOne χ ((1 + δ) * x) - Gw 0 x * RH.PsiOne.psiOne χ x -
        ∫ v in x..((1 + δ) * x), (-kw 0 v) * RH.PsiOne.psiOne χ v‖ ≤
        1 / (δ * x) * (K * (2 * x) / Real.log x + K * x / Real.log x +
          (‖sPt 0‖ + 1) * K / Real.log x * (δ * x)) :=
        mul_le_mul_of_nonneg_left hN (one_div_pos.2 hδx).le
    _ = (3 * K + (‖sPt 0‖ + 1) * K * δ) / (δ * Real.log x) := by field_simp; ring
    _ ≤ K * (‖sPt 0‖ + 4) / (δ * Real.log x) := by
      refine div_le_div_of_nonneg_right ?_ (mul_pos hδ hL0).le
      nlinarith [mul_nonneg (mul_nonneg (norm_nonneg (sPt 0)) hK0) (sub_nonneg.2 hδ1),
        mul_nonneg hK0 (sub_nonneg.2 hδ1)]

/-- **For a fixed flow time the flowed pixel tends to 0 under GRH.** -/
theorem flowPix_tendsto_fixed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Tendsto (fun x : ℝ => flowPix χ δ x) atTop (𝓝 0) := by
  obtain ⟨K, -, hK⟩ := flowPix_bound χ hχ hG
  have hlim : Tendsto (fun x : ℝ => K / (δ * Real.log x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.const_mul_atTop hδ)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  exact hK δ x hδ hδ1 hx

/-- **Deep RH everywhere on the line is the stopped hole for every primitive character**: under `EveryCharacter`, the sharp
Euler product converges at every non-zero point of the line for every primitive character iff every primitive character's
flowed pixels tend to 0 uniformly in the flow time. -/
theorem deepRH_iff_uniformStop (h : RH.AlpoClose.EveryCharacter) :
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ t : ℝ,
      DirichletCharacter.LFunction χ (sPt t) ≠ 0 → SharpEuler χ t) ↔
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → UniformStop χ) := by
  rw [deepRH_iff h]
  exact ⟨fun hD q _ χ hχ => (psiLittleO_iff_uniformStop χ).1 (hD q χ hχ),
    fun hU q _ χ hχ => (psiLittleO_iff_uniformStop χ).2 (hU q χ hχ)⟩

/-- **The same from the outside construction's two inputs**, through the compiled `TopShape` door. -/
theorem deepRH_iff_uniformStop_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (hH : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) :
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ t : ℝ,
      DirichletCharacter.LFunction χ (sPt t) ≠ 0 → SharpEuler χ t) ↔
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → UniformStop χ) :=
  deepRH_iff_uniformStop (RH.AlpoTopShape.everyCharacter_of_vWin_hyps hV hH)

end RH.StoppedHole
