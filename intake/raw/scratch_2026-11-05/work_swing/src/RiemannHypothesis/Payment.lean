import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import RiemannHypothesis.Target
import RiemannHypothesis.TaperCore

/-!
# The payment scaffold — clause 2's carrier and the band-split assembly

Campaign #60's frame (fed by #64/`ArchKernel`): `OneLinePayment`'s second
clause is `0 ≤ weilForm x d` for ONE distinguished window `d` per level —
not a for-all statement. This module fixes the carrier and the assembly:

* `mirrorMode` — the concrete mirror mode: the evenized pole leg
  `cosh(w/2)` under a smooth EDGE-PINNED taper (`SmoothTaper`, flat out to
  `L/2 − δ`, vanishing at `±L/2`, `δ = min(L/4, 3/20)`). The taper width is
  DICTATED by the payment pencil (ledger, 2026-07-03): the pole pays
  `~e^{L−2δ}/2` against the comb's leading `(c/4)e^L` (`c = 1.03883`,
  Rosser–Schoenfeld), so the race requires `e^{2δ} < 2/c ⟺ δ < 0.327`;
  a taper filling the outer half (the first draft's `rIn = L/4`) loses
  `e^{L/4}` and fails. Design ratified 2026-07-03 ("yeah try it"); its
  measured payment margin is order-one (receipt 158: `R_D ≈ +0.199`) —
  clause 2 lives far from the 4.8e-13 knife (that number is the
  minimizer's, a different vector).
* `isWindow_mirrorMode` — the carrier is a genuine window (PROVED).
* `farBand_nonneg` — beyond the crossing the arch kernel pays IN:
  `k ≥ 0` on `[τ₀, ∞)` from strict monotonicity + the root (PROVED, from
  hypotheses shaped exactly as `ArchKernel`'s outputs).
* `integral_Ioi_split` / `weilForm_nonneg_of_band_payment` — the
  band-split assembly (PROVED): integrability + far-band nonnegativity +
  the payment inequality (`comb + |near| ≤ pole`, stated signed) force
  `W_x(g) ≥ 0`. The open analysis is exactly the two named hypotheses:
  the integrability of the arch integrand on the window class, and the
  payment inequality itself — #60's d8 recipe (Wronskian sign + monotone
  ratio + exact boundary constant; receipt 159 measures the ratio
  `ρ_near < 1` at every window and level, monotone in `x`).
* `MirrorModePaid` — clause 2 for the concrete carrier, as one `Prop`.
* `oneLinePayment_of_confined_mirror` — the compose down to
  `OneLinePayment` (PROVED): line confinement to the mirror mode (clause
  1, THE MOUNTAIN) + `MirrorModePaid` discharge the strategy `Prop`.

## Physical reading (the disguise map)

The mirror mode is the photon's window: the zero-energy leg `e^{−w/2}` of
`−d²/dw² + ¼` (the bridge identity), evenized by the reflection — the one
direction the pole prepays. The far band is the region above one turn
(`τ₀ ≈ 2π`), where the smooth zero-density log is positive and the vacuum
collects; the near band is the deficit the mirror's square covers. The d8
twin of the payment inequality is `B > 0` in `IneqCommon` — a monotone
ratio never exceeding its boundary limit, with the constant DEFINED as
that limit (the design secret this scaffold imitates).

CARRIER SWAP (2026-08-31, ratified in the ledger's "THE DECISION"): the
taper is `RiemannHypothesis.SmoothTaper` (`TaperCore.lean`), NOT Mathlib's
`ContDiffBump`. Same data (`0 < rIn < rOut`, centre `0`), same radii, same
API member for member — every proof below and every consumer tree-wide is
unchanged — but the FUNCTION is now the explicit `Real.smoothTransition`
product, so its derivatives exist as computable objects. `ContDiffBump`'s
underlying `someContDiffBumpBase ℝ` is a `Classical.choice` witness exposing
no derivative magnitude at any order (`BumpSecondDeriv.lean:20-36` records
that search closed), which blocked every quantitative estimate on the mirror
carrier. The payoff lands in `TaperShape.lean`: `∫|β′| = 2` EXACTLY, and
`‖d′‖₁ ≤ (L/2)·sinh(L/4) + 2·cosh(L/4)` with `|d̂(τ)| ≤ ‖d′‖₁/τ` — closed
forms, no `∃ C`. Same move that beat the same wall in July (H3d →
`TaperWindow.lean`).

Audit (rebuild rule): stands on `RiemannHypothesis.SmoothTaper`
(`TaperCore.lean`, itself standing on the packing corpus's
`SpherePacking/ForMathlib/RadialSchwartz/Cutoff.lean` and Mathlib's
`SmoothTransition.lean`; formerly Mathlib's `ContDiffBump` — the window
witness idiom of `WeilForm.exists_window`), `Real.cosh` calculus
(`Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv`), and
`MeasureTheory.setIntegral_union/setIntegral_nonneg`; in-tree it stands
on `RiemannHypothesis/{WeilForm,Target,ArchKernel}.lean`. The packing
corpus's role here is the TEMPLATE (`Dim8/MagicFunction/g/CohnElkies/
IneqCommon.lean`, `ModularForms/FG/Inequalities.lean` — the
ratio-monotonicity method), not an import; no window/payment content
exists in the package to reuse (shown: the Poisson deep-dive grep — no
Mellin, no primes, no von Mangoldt package-wide).
-/

namespace RiemannHypothesis.Payment

open MeasureTheory

/-! ## The carrier -/

/-- The smooth edge-pinned taper: flat at `1` out to `L/2 − δ` with
`δ = min(L/4, 3/20)`, vanishing beyond `L/2`. The width `¼` is the payment
pencil's requirement `δ < 0.327` with margin (the pole's `e^{L−2δ}/2` vs
the comb's `(c/4)e^L`). -/
noncomputable def mirrorBump (x : ℝ) (hx : 1 < x) : SmoothTaper :=
  ⟨Real.log x / 2 - min (Real.log x / 4) (3 / 20), Real.log x / 2,
    by
      have h := Real.log_pos hx
      have hm : min (Real.log x / 4) (3 / 20 : ℝ) ≤ Real.log x / 4 :=
        min_le_left _ _
      linarith,
    by
      have h := Real.log_pos hx
      have hm : (0 : ℝ) < min (Real.log x / 4) (3 / 20) :=
        lt_min (by linarith) (by norm_num)
      linarith⟩

/-- **The mirror mode**: the evenized pole leg `cosh(w/2)` under the
smooth taper — clause 2's concrete carrier. -/
noncomputable def mirrorMode (x : ℝ) (hx : 1 < x) : ℝ → ℝ :=
  fun w => Real.cosh (w / 2) * mirrorBump x hx w

/-- The mirror mode is a genuine window: smooth, even, supported in
`[−L/2, L/2]`. -/
theorem isWindow_mirrorMode (x : ℝ) (hx : 1 < x) :
    IsWindow x (mirrorMode x hx) := by
  refine ⟨?_, ?_, ?_⟩
  · -- smooth: cosh(w/2) is smooth, the bump is smooth, products are smooth
    exact ((contDiff_id.div_const 2).cosh).mul (mirrorBump x hx).contDiff
  · -- even: cosh is even, the bump is centered
    intro w
    unfold mirrorMode
    rw [neg_div, Real.cosh_neg]
    congr 1
    exact (mirrorBump x hx).neg w
  · -- support: the bump vanishes beyond L/2
    intro w hw
    unfold mirrorMode
    have hzero : mirrorBump x hx w = 0 := by
      refine (mirrorBump x hx).zero_of_le_dist ?_
      show Real.log x / 2 ≤ dist w 0
      rw [Real.dist_eq, sub_zero]
      exact le_of_lt hw
    rw [hzero, mul_zero]

/-! ## The receipt identities, locked exact (receipt 161)

The two identities the 161 bench certified as identity checks
(rel dev < 1e-6 at every grid point), now kernel facts. -/

/-- The odd half of the pole leg dies against an even mode: for the
mirror mode, `∫ cosh(w/2)·sinh(w/2)·β(w) dw = 0` (the integrand is odd —
no integrability needed: `∫f = ∫f∘neg = −∫f`). -/
theorem integral_cosh_sinh_bump (x : ℝ) (hx : 1 < x) :
    (∫ w, Real.cosh (w / 2) * Real.sinh (w / 2) * mirrorBump x hx w) = 0 := by
  set g : ℝ → ℝ :=
    fun w => Real.cosh (w / 2) * Real.sinh (w / 2) * mirrorBump x hx w with hg
  have hodd : ∀ w, g (-w) = -g w := by
    intro w
    simp only [hg]
    rw [neg_div, Real.cosh_neg, Real.sinh_neg, (mirrorBump x hx).neg w]
    ring
  have h1 : (∫ w, g (-w)) = ∫ w, g w :=
    MeasureTheory.integral_neg_eq_self g MeasureTheory.volume
  have h2 : (∫ w, g (-w)) = -∫ w, g w := by
    simp_rw [hodd]
    exact integral_neg g
  exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp (h1.symm.trans h2))

/-- Continuity of the mirror mode's building blocks against the bump:
any continuous multiplier times the taper is integrable (compact
support). -/
theorem integrable_mul_bump (x : ℝ) (hx : 1 < x) {f : ℝ → ℝ}
    (hf : Continuous f) :
    MeasureTheory.Integrable (fun w => f w * mirrorBump x hx w) := by
  refine Continuous.integrable_of_hasCompactSupport
    (hf.mul (mirrorBump x hx).continuous) ?_
  exact ((mirrorBump x hx).hasCompactSupport).mul_left

/-- **The evenness identity (receipt 161, now exact)**: the mirror
mode's pole moment is the cosh² mass of the taper —
`M₀(d) = ∫ cosh²(w/2)·β(w) dw`. The pole leg `e^{−w/2}` splits as
`cosh(w/2) − sinh(w/2)`; the odd half dies against the even mode. -/
theorem poleMoment_mirrorMode (x : ℝ) (hx : 1 < x) :
    poleMoment (mirrorMode x hx)
      = ∫ w, Real.cosh (w / 2) ^ 2 * mirrorBump x hx w := by
  unfold poleMoment mirrorMode
  have hsplit : (fun w => Real.cosh (w / 2) * mirrorBump x hx w
        * Real.exp (-w / 2))
      = fun w => Real.cosh (w / 2) ^ 2 * mirrorBump x hx w
        - Real.cosh (w / 2) * Real.sinh (w / 2) * mirrorBump x hx w := by
    funext w
    have hexp : Real.exp (-w / 2) = Real.cosh (w / 2) - Real.sinh (w / 2) := by
      rw [Real.cosh_eq, Real.sinh_eq, neg_div]
      ring
    rw [hexp]
    ring
  rw [hsplit, MeasureTheory.integral_sub
      (integrable_mul_bump x hx (by continuity))
      (integrable_mul_bump x hx (by continuity)),
    integral_cosh_sinh_bump x hx, sub_zero]

/-- **The receipt inequality (161, now exact)**: the mirror mode's L²
mass is bounded by its own pole moment — `∫ d² ≤ M₀(d)`. A [0,1]-valued
taper has `β² ≤ β`; the evenness identity does the rest. -/
theorem sq_integral_le_poleMoment_mirrorMode (x : ℝ) (hx : 1 < x) :
    (∫ w, mirrorMode x hx w ^ 2) ≤ poleMoment (mirrorMode x hx) := by
  rw [poleMoment_mirrorMode]
  have hpt : ∀ w, mirrorMode x hx w ^ 2
      ≤ Real.cosh (w / 2) ^ 2 * mirrorBump x hx w := by
    intro w
    unfold mirrorMode
    have hb0 : 0 ≤ mirrorBump x hx w := (mirrorBump x hx).nonneg
    have hb1 : mirrorBump x hx w ≤ 1 := (mirrorBump x hx).le_one
    have hc : 0 ≤ Real.cosh (w / 2) ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg (mul_nonneg hc hb0) (sub_nonneg.mpr hb1)]
  have hint1 : MeasureTheory.Integrable (fun w => mirrorMode x hx w ^ 2) := by
    have : (fun w => mirrorMode x hx w ^ 2)
        = fun w => (Real.cosh (w / 2) ^ 2 * mirrorBump x hx w)
          * mirrorBump x hx w := by
      funext w
      unfold mirrorMode
      ring
    rw [this]
    exact integrable_mul_bump x hx
      ((by continuity : Continuous fun w : ℝ => Real.cosh (w / 2) ^ 2).mul
        (mirrorBump x hx).continuous)
  exact MeasureTheory.integral_mono hint1
    (integrable_mul_bump x hx (by continuity)) hpt

/-! ## The band split -/

/-- Beyond the crossing the arch kernel is nonnegative, so the far band
pays in: hypotheses shaped exactly as `ArchKernel`'s outputs
(`archKernel_strictMonoOn`, the root). -/
theorem farBand_nonneg (g : ℝ → ℝ) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (hroot : archKernel τ₀ = 0)
    (hmono : StrictMonoOn archKernel (Set.Ici 0)) :
    0 ≤ ∫ τ in Set.Ioi τ₀, cosTransform g τ ^ 2 * archKernel τ := by
  refine setIntegral_nonneg measurableSet_Ioi fun τ hτ => ?_
  have hτmem : τ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (hτ₀.trans (le_of_lt hτ))
  have hk : 0 ≤ archKernel τ := by
    have hlt := hmono (Set.mem_Ici.mpr hτ₀) hτmem hτ
    rw [hroot] at hlt
    exact hlt.le
  exact mul_nonneg (sq_nonneg _) hk

/-- Splitting the archimedean integral at the crossing (integrability
makes the split exact). -/
theorem integral_Ioi_split (F : ℝ → ℝ) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hInt : IntegrableOn F (Set.Ioi 0)) :
    ∫ τ in Set.Ioi (0 : ℝ), F τ
      = (∫ τ in Set.Ioc 0 τ₀, F τ) + ∫ τ in Set.Ioi τ₀, F τ := by
  rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hInt.mono_set Set.Ioc_subset_Ioi_self)
      (hInt.mono_set (Set.Ioi_subset_Ioi hτ₀.le)),
    Set.Ioc_union_Ioi_eq_Ioi hτ₀.le]

/-- **The band-split assembly**: integrability + a nonnegative far band +
the payment inequality (`2·comb ≤ 2·pole² + near`, near entering signed —
it is negative where it matters) force `W_x(g) ≥ 0`. The two named
hypotheses `hInt` and `hpay` are exactly #60's owed analysis. -/
theorem weilForm_nonneg_of_band_payment (x : ℝ) (g : ℝ → ℝ) {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀)
    (hInt : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ)
      (Set.Ioi 0))
    (hfar : 0 ≤ ∫ τ in Set.Ioi τ₀, cosTransform g τ ^ 2 * archKernel τ)
    (hpay : 2 * primeComb x g
      ≤ 2 * poleMoment g ^ 2
        + (1 / Real.pi) * ∫ τ in Set.Ioc 0 τ₀,
            cosTransform g τ ^ 2 * archKernel τ) :
    0 ≤ weilForm x g := by
  unfold weilForm
  rw [integral_Ioi_split _ hτ₀ hInt, mul_add]
  have hfar' : 0 ≤ (1 / Real.pi) *
      ∫ τ in Set.Ioi τ₀, cosTransform g τ ^ 2 * archKernel τ :=
    mul_nonneg (by positivity) hfar
  linarith

/-! ## Clause 2 as one Prop, and the compose -/

/-- **Clause 2 for the concrete carrier**: the mirror mode's vacuum
energy is nonnegative at every level. Measured ground: receipt 158's
`R_D ≈ +0.199` (order-one margin); receipt 159's `ρ_near < 1` everywhere,
monotone. The d8 recipe (monotone ratio + one boundary constant) is the
designated proof shape; the certified-numerics engine
(`Dim24/Inequalities` idiom) is the fallback. -/
def MirrorModePaid : Prop :=
  ∀ (x : ℝ) (hx : 1 < x), 0 ≤ weilForm x (mirrorMode x hx)

/-- **The compose**: line confinement to the mirror mode (clause 1 — THE
MOUNTAIN, the rigidity statement) plus the mirror mode's payment
discharge `OneLinePayment`, hence Stability, hence RH on the one cite
axiom. -/
theorem oneLinePayment_of_confined_mirror
    (hconf : ∀ (x : ℝ) (hx : 1 < x), ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g < 0 → ∃ t : ℝ, g = fun w => t * mirrorMode x hx w)
    (hpaid : MirrorModePaid) : OneLinePayment := by
  intro x hx
  exact ⟨mirrorMode x hx, hconf x hx, hpaid x hx⟩

/-! ## The pole's explicit floor (C2, landed 2026-07-05) -/

open MeasureTheory

theorem poleMoment_mirror_lower (x : ℝ) (hx : 1 < x) :
    Real.sinh (Real.log x / 2 - min (Real.log x / 4) (3/20))
      + (Real.log x / 2 - min (Real.log x / 4) (3/20))
      ≤ poleMoment (Payment.mirrorMode x hx) := by
  set a : ℝ := Real.log x / 2 - min (Real.log x / 4) (3 / 20) with ha
  have hlogpos : 0 < Real.log x := Real.log_pos hx
  have hmin_le : min (Real.log x / 4) (3 / 20 : ℝ) ≤ Real.log x / 4 := min_le_left _ _
  have ha_pos : 0 < a := by rw [ha]; linarith
  have hle : (-a) ≤ a := by linarith
  have hrIn : (mirrorBump x hx).rIn = a := ha.symm
  rw [poleMoment_mirrorMode]
  have hFint : Integrable (fun w => Real.cosh (w / 2) ^ 2 * mirrorBump x hx w) :=
    integrable_mul_bump x hx (f := fun w => Real.cosh (w / 2) ^ 2) (by fun_prop)
  have hFnonneg : 0 ≤ᵐ[volume] (fun w => Real.cosh (w / 2) ^ 2 * mirrorBump x hx w) :=
    Filter.Eventually.of_forall
      (fun w => mul_nonneg (sq_nonneg _) (mirrorBump x hx).nonneg)
  have hsub : (∫ w in Set.Icc (-a) a, Real.cosh (w / 2) ^ 2 * mirrorBump x hx w)
      ≤ ∫ w, Real.cosh (w / 2) ^ 2 * mirrorBump x hx w :=
    setIntegral_le_integral hFint hFnonneg
  have hcongr : (∫ w in Set.Icc (-a) a, Real.cosh (w / 2) ^ 2 * mirrorBump x hx w)
      = ∫ w in Set.Icc (-a) a, Real.cosh (w / 2) ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro w hw
    dsimp only
    have hball : w ∈ Metric.closedBall (0 : ℝ) (mirrorBump x hx).rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, hrIn, abs_le]
      exact ⟨hw.1, hw.2⟩
    rw [(mirrorBump x hx).one_of_mem_closedBall hball, mul_one]
  have hIcc : (∫ w in Set.Icc (-a) a, Real.cosh (w / 2) ^ 2)
      = ∫ w in (-a)..a, Real.cosh (w / 2) ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hle]
  have hHderiv : ∀ w ∈ Set.uIcc (-a) a,
      HasDerivAt (fun w => (w + Real.sinh w) / 2) (Real.cosh (w / 2) ^ 2) w := by
    intro w _
    have hd : HasDerivAt (fun w => (w + Real.sinh w) / 2) ((1 + Real.cosh w) / 2) w :=
      ((hasDerivAt_id w).add (Real.hasDerivAt_sinh w)).div_const 2
    have heq : (1 + Real.cosh w) / 2 = Real.cosh (w / 2) ^ 2 := by
      have h2 := Real.cosh_two_mul (w / 2)
      have h3 := Real.cosh_sq_sub_sinh_sq (w / 2)
      have hww : (2 : ℝ) * (w / 2) = w := by ring
      rw [hww] at h2
      nlinarith [h2, h3]
    rwa [heq] at hd
  have hintcosh : IntervalIntegrable (fun w => Real.cosh (w / 2) ^ 2) volume (-a) a :=
    (by fun_prop : Continuous fun w : ℝ => Real.cosh (w / 2) ^ 2).intervalIntegrable _ _
  have hval : (∫ w in (-a)..a, Real.cosh (w / 2) ^ 2) = a + Real.sinh a := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hHderiv hintcosh]
    rw [Real.sinh_neg]
    ring
  rw [hcongr, hIcc, hval] at hsub
  linarith [hsub]

end RiemannHypothesis.Payment
