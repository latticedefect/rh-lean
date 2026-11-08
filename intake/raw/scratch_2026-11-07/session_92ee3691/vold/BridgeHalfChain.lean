-- VENDORED from intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean@fadf030c (whole file; commit fadf030c, continuation margin arithmetic and the zero-free-region tool): the module laid out at Gate A as Plans.Nov01.BridgeHalfChain, minus the
-- declarations frozen in ['Def_RH_DoorsMisc_BridgeHalfChain'], namespaces {'ConnesVS': 'RH.ConnesVS', 'Doubling': 'RH.Doubling'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit42. Do not edit; regenerate.
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.Def_RH_DoorsMisc_BridgeHalfChain

/-
Ported from Tom Blackburn's OpenAI bridge (Tom, 2026-11-01: "I made the bridge", "so pull that stuff in"; HalfChain:
the clean, so-rry-free part only) together with the two OpenAI modules it stands on.
Sources (read-only; Lean v4.34.1):
* `RH.Bridge.Supremum`     <- new-physics/openai-math/lean/OAI/NumberTheory/DirichletL/Supremum.lean @ 1929cbe2b
                              (OpenAI's own; namespace `OAI.SevenEighths.Supremum`), whole file.
* `RH.Bridge.Continuation` <- new-physics/openai-math/lean/OAI/NumberTheory/DirichletL/Continuation.lean @ 1929cbe2b
                              (OpenAI's own; namespace `OAI.SevenEighths.Continuation`), whole file.
* `RH.Bridge.HalfChain.Supremum`, `RH.Bridge.HalfChain.Continuation` <- Tom's bridge
  intake/raw/openai_bridge/lean/OAI/Bridge/HalfChain/{Supremum,Continuation}.lean (byte-identical to the
  new-physics copy), whole files (the θ = ½ boundary copies, namespaces `OAI.SevenEighths.{Supremum,Continuation}`).
* `RH.Bridge.HalfChain.Parameters.exists_central_budget_half_vendored` <- Tom's bridge
  new-physics/openai-math/lean/OAI/Bridge/HalfChain/ParametersCentralBudget.lean @ 1929cbe2b (newer than the intake copy).
Not ported: every other HalfChain module (their proofs reach the θ = ½ Euler-region / source-margin / low-side /
band inputs, which are `so-rry` in the bridge, or OpenAI's 300-module detector cone). See NOTES.md.
Statements verbatim; drift fixes in NOTES.md. Intake file: not a lake target; checked with `lake env lean` at rh-lean's
pin (v4.33.1, Mathlib 0df444a).
-/
/-! ## OpenAI: `DirichletL/Supremum.lean` -/
namespace RH.Bridge.Supremum

noncomputable section




theorem continuationMargin_pos_vendored {β ω σ : ℝ}
    (hω : ω < β - 1749914039/2000000000) (hσ : 0 < σ) :
    0 < continuationMargin β ω σ := by
  exact lt_min (sub_pos.mpr hω) hσ

theorem continuationMargin_le_gap_vendored (β ω σ : ℝ) :
    continuationMargin β ω σ ≤ β - 1749914039/2000000000 - ω :=
  min_le_left _ _

theorem continuationMargin_le_sigma_vendored (β ω σ : ℝ) :
    continuationMargin β ω σ ≤ σ :=
  min_le_right _ _

theorem continuation_boundary_gt_vendored {β ω σ : ℝ} (hω : 0 < ω) :
    1749914039/2000000000 < β - continuationMargin β ω σ := by
  have h := continuationMargin_le_gap_vendored β ω σ
  linarith

theorem max_signal_exponents_vendored (β ω σ c : ℝ) :
    max (1749914039/2000000000 + c + ω) (β + c - σ) =
      β + c - continuationMargin β ω σ := by
  unfold continuationMargin
  rcases le_total (β - 1749914039/2000000000 - ω) σ with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    linarith
  · rw [min_eq_right h, max_eq_right (by linarith)]

theorem max_normalized_signal_exponents_vendored (β ω σ : ℝ) :
    max (10137320947/54000000000 + ω) (β - 18555179053/27000000000 - σ) =
      β - 18555179053/27000000000 - continuationMargin β ω σ := by
  have h : (1749914039/2000000000 : ℝ) + -(18555179053/27000000000) = 10137320947/54000000000 := by norm_num
  simpa only [sub_eq_add_neg, h] using max_signal_exponents_vendored β ω σ (-(18555179053/27000000000))

theorem exists_gt_supremum_sub_vendored {S : Set ℝ} (hne : S.Nonempty)
    (hbounded : BddAbove S) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ S, sSup S - ε < x := by
  apply (lt_csSup_iff hbounded hne).mp
  linarith

theorem uniform_bound_below_supremum_false_vendored {S : Set ℝ}
    (hne : S.Nonempty) (hbounded : BddAbove S) {ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ x ∈ S, x ≤ sSup S - ε) : False := by
  obtain ⟨x, hx, hlt⟩ := exists_gt_supremum_sub_vendored hne hbounded hε
  exact (not_lt_of_ge (hbound x hx)) hlt

theorem exists_gt_supremum_sub_of_insert_vendored {S : Set ℝ} {a ε : ℝ}
    (hbounded : BddAbove (insert a S)) (hε : 0 < ε)
    (ha : a ≤ sSup (insert a S) - ε) :
    ∃ x ∈ S, sSup (insert a S) - ε < x := by
  obtain ⟨x, hx, hlt⟩ :=
    exists_gt_supremum_sub_vendored (Set.insert_nonempty a S) hbounded hε
  rcases Set.mem_insert_iff.mp hx with hxa | hxS
  · subst x
    exact False.elim ((not_lt_of_ge ha) hlt)
  · exact ⟨x, hxS, hlt⟩

theorem seven_eighths_of_uniform_margin_vendored {S : Set ℝ}
    (hne : S.Nonempty) (hbounded : BddAbove S)
    (hbound : 1749914039/2000000000 < sSup S →
      ∃ ω σ : ℝ, ω < sSup S - 1749914039/2000000000 ∧ 0 < σ ∧
        ∀ x ∈ S, x ≤ sSup S - continuationMargin (sSup S) ω σ) :
    sSup S ≤ 1749914039/2000000000 := by
  by_contra h
  obtain ⟨ω, σ, hω, hσ, hbound⟩ := hbound (lt_of_not_ge h)
  exact uniform_bound_below_supremum_false_vendored hne hbounded
    (continuationMargin_pos_vendored hω hσ) hbound

theorem seven_eighths_of_uniform_margin_with_sentinel_vendored {S : Set ℝ}
    (hbounded : BddAbove (insert (1 / 2 : ℝ) S))
    (hbound : 1749914039/2000000000 < sSup (insert (1 / 2 : ℝ) S) →
      ∃ ω σ : ℝ, 0 < ω ∧ ω < sSup (insert (1 / 2 : ℝ) S) - 1749914039/2000000000 ∧
        0 < σ ∧ ∀ x ∈ S, x ≤ sSup (insert (1 / 2 : ℝ) S) -
          continuationMargin (sSup (insert (1 / 2 : ℝ) S)) ω σ) :
    sSup (insert (1 / 2 : ℝ) S) ≤ 1749914039/2000000000 := by
  by_contra h
  obtain ⟨ω, σ, hω0, hω, hσ, hbound⟩ := hbound (lt_of_not_ge h)
  have hε := continuationMargin_pos_vendored hω hσ
  have hboundary := continuation_boundary_gt_vendored (β := sSup (insert (1 / 2 : ℝ) S))
    (σ := σ) hω0
  have hsentinel : (1 / 2 : ℝ) ≤ sSup (insert (1 / 2 : ℝ) S) -
      continuationMargin (sSup (insert (1 / 2 : ℝ) S)) ω σ := by
    linarith
  obtain ⟨x, hx, hlt⟩ := exists_gt_supremum_sub_of_insert_vendored hbounded hε hsentinel
  exact (not_lt_of_ge (hbound x hx)) hlt

end

end RH.Bridge.Supremum

/-! ## OpenAI: `DirichletL/Continuation.lean` -/

noncomputable section
open Filter Asymptotics MeasureTheory
open scoped Topology
namespace RH.Bridge.Continuation







theorem rpow_isBigO_atTop_of_le_vendored {a b : ℝ} (h : a ≤ b) :
    (fun x : ℝ => x ^ a) =O[atTop] (fun x : ℝ => x ^ b) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simpa only [one_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using
    Real.rpow_le_rpow_of_exponent_le hx h

theorem common_signal_bound_vendored (J f : ℝ → ℂ) (a b : ℝ)
    (hJ : J =O[atTop] (fun x : ℝ => x ^ a))
    (herror : (fun x => J x - f x) =O[atTop] (fun x : ℝ => x ^ b)) :
    f =O[atTop] (fun x : ℝ => x ^ max a b) := by
  have h₁ := hJ.trans (rpow_isBigO_atTop_of_le_vendored (le_max_left a b))
  have h₂ := herror.trans (rpow_isBigO_atTop_of_le_vendored (le_max_right a b))
  simpa only [sub_sub_cancel] using h₁.sub h₂

theorem common_signal_bound_with_margin_vendored (J f : ℝ → ℂ) (β ω σ c : ℝ)
    (hJ : J =O[atTop] (fun x : ℝ => x ^ (1749914039/2000000000 + c + ω)))
    (herror : (fun x => J x - f x) =O[atTop]
      (fun x : ℝ => x ^ (β + c - σ))) :
    f =O[atTop] (fun x : ℝ =>
      x ^ (β + c - Supremum.continuationMargin β ω σ)) := by
  simpa only [Supremum.max_signal_exponents_vendored] using
    common_signal_bound_vendored J f (1749914039/2000000000 + c + ω) (β + c - σ) hJ herror

theorem signalMellin_convergent_vendored (f : ℝ → ℂ) (a c : ℝ)
    (hlocal : LocallyIntegrableOn f (Set.Ioi 0))
    (htop : f =O[atTop] (fun x : ℝ => x ^ (a + c)))
    (hzero : RapidDecayAtZero f) {s : ℂ} (hs : a < s.re) :
    MellinConvergent f (-(s + (c : ℂ))) := by
  apply mellinConvergent_of_isBigO_rpow (a := -(a+c))
    (b := (-(s + (c : ℂ))).re - 1) hlocal
  · simpa only [neg_neg_vendored] using htop
  · simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    linarith
  · exact hzero _
  · linarith

theorem signalMellin_analytic_vendored (f : ℝ → ℂ) (a c : ℝ)
    (hlocal : LocallyIntegrableOn f (Set.Ioi 0))
    (htop : f =O[atTop] (fun x : ℝ => x ^ (a + c)))
    (hzero : RapidDecayAtZero f) :
    AnalyticOnNhd ℂ (signalMellin f c) {s : ℂ | a < s.re} := by
  apply (Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_re_gt a)).2
  intro s hs
  have hd : DifferentiableAt ℂ (mellin f) (-(s + (c : ℂ))) := by
    apply mellin_differentiableAt_of_isBigO_rpow (a := -(a+c))
      (b := (-(s + (c : ℂ))).re - 1) hlocal
    · simpa only [neg_neg_vendored] using htop
    · simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
      change a < s.re at hs
      linarith
    · exact hzero _
    · linarith
  exact (hd.comp s ((differentiableAt_id.add_const (c : ℂ)).neg_vendored)).differentiableWithinAt

theorem product_identity_on_halfPlane_vendored (a b : ℝ) (L M W : ℂ → ℂ)
    (hL : AnalyticOnNhd ℂ L {s : ℂ | a < s.re})
    (hM : AnalyticOnNhd ℂ M {s : ℂ | a < s.re})
    (hW : AnalyticOnNhd ℂ W {s : ℂ | a < s.re})
    (heq : ∀ s : ℂ, max a b < s.re → L s * M s = W s) :
    Set.EqOn (fun s => L s * M s) W {s : ℂ | a < s.re} := by
  let z : ℂ := (max a b + 1 : ℝ)
  have hz : a < z.re := by dsimp [z]; linarith [le_max_left a b]
  have hz' : max a b < z.re := by dsimp [z]; simp
  have hev : (fun s => L s * M s) =ᶠ[𝓝 z] W := by
    filter_upwards [(Complex.isOpen_re_gt (max a b)).mem_nhds hz'] with s hs
    exact heq s hs
  exact (hL.mul hM).eqOn_of_preconnected_of_eventuallyEq hW
    (convex_halfSpace_re_gt a).isPreconnected hz hev

theorem nonzero_of_regularized_signal_vendored (a b c : ℝ)
    (L Lregular R W : ℂ → ℂ) (f : ℝ → ℂ)
    (hL : AnalyticOnNhd ℂ Lregular {s : ℂ | a < s.re})
    (hR : AnalyticOnNhd ℂ R {s : ℂ | a < s.re})
    (hW : AnalyticOnNhd ℂ W {s : ℂ | a < s.re})
    (hlocal : LocallyIntegrableOn f (Set.Ioi 0))
    (htop : f =O[atTop] (fun x : ℝ => x ^ (a + c)))
    (hzero : RapidDecayAtZero f)
    (heq : ∀ s : ℂ, max a b < s.re →
      Lregular s * signalMellin f c s = R s * W s)
    {ρ : ℂ} (hρ : a < ρ.re)
    (hregular : Lregular ρ = R ρ * L ρ)
    (hRρ : R ρ ≠ 0) (hWρ : W ρ ≠ 0) : L ρ ≠ 0 := by
  have hid := product_identity_on_halfPlane_vendored a b Lregular (signalMellin f c)
    (fun s => R s * W s) hL (signalMellin_analytic_vendored f a c hlocal htop hzero)
    (hR.mul hW) heq hρ
  intro hz
  change Lregular ρ * signalMellin f c ρ = R ρ * W ρ at hid
  rw [hregular, hz, mul_zero, zero_mul] at hid
  exact (mul_ne_zero hRρ hWρ) hid.symm_vendored

theorem multiplier_ne_zero_vendored {H : ℂ → ℂ} {s : ℂ}
    (h : ‖H s - 1‖ ≤ (1 / 2 : ℝ)) : H s ≠ 0 := by
  intro hz
  simp [hz] at h
  norm_num at h




theorem gaussianMultiplier_analytic_vendored {H : ℂ → ℂ} {U : Set ℂ}
    (hH : AnalyticOnNhd ℂ H U) : AnalyticOnNhd ℂ (gaussianMultiplier H) U := by
  exact ((analyticOnNhd_id.sub analyticOnNhd_const).pow 2).cexp.mul hH

theorem gaussianMultiplier_ne_zero_vendored {H : ℂ → ℂ} {s : ℂ}
    (hH : ‖H s - 1‖ ≤ (1 / 2 : ℝ)) : gaussianMultiplier H s ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (multiplier_ne_zero_vendored hH)

theorem nonzero_of_common_signal_vendored (β ω σ c : ℝ) (hω : 0 < ω)
    (L Lregular R H : ℂ → ℂ) (J f : ℝ → ℂ)
    (hL : AnalyticOnNhd ℂ Lregular
      {s : ℂ | β - Supremum.continuationMargin β ω σ < s.re})
    (hR : AnalyticOnNhd ℂ R
      {s : ℂ | β - Supremum.continuationMargin β ω σ < s.re})
    (hH : AnalyticOnNhd ℂ H {s : ℂ | 1749914039/2000000000 < s.re})
    (hcontract : ∀ s : ℂ, 1749914039/2000000000 < s.re → ‖H s - 1‖ ≤ (1 / 2 : ℝ))
    (hlocal : LocallyIntegrableOn f (Set.Ioi 0))
    (hzero : RapidDecayAtZero f)
    (hJ : J =O[atTop] (fun x : ℝ => x ^ (1749914039/2000000000 + c + ω)))
    (herror : (fun x => J x - f x) =O[atTop]
      (fun x : ℝ => x ^ (β + c - σ)))
    (heq : ∀ s : ℂ, max (β - Supremum.continuationMargin β ω σ) 1 < s.re →
      Lregular s * signalMellin f c s = R s * gaussianMultiplier H s)
    {ρ : ℂ} (hρ : β - Supremum.continuationMargin β ω σ < ρ.re)
    (hregular : Lregular ρ = R ρ * L ρ) (hRρ : R ρ ≠ 0) : L ρ ≠ 0 := by
  have hboundary := Supremum.continuation_boundary_gt_vendored (β := β) (σ := σ) hω
  have hH' : AnalyticOnNhd ℂ H
      {s : ℂ | β - Supremum.continuationMargin β ω σ < s.re} :=
    hH.mono (fun s hs => lt_trans hboundary hs)
  have htop : f =O[atTop] (fun x : ℝ =>
      x ^ ((β - Supremum.continuationMargin β ω σ) + c)) := by
    have hexp : (β - Supremum.continuationMargin β ω σ) + c =
        β + c - Supremum.continuationMargin β ω σ := by ring
    simpa only [hexp] using common_signal_bound_with_margin_vendored J f β ω σ c hJ herror
  exact nonzero_of_regularized_signal_vendored _ 1 c L Lregular R (gaussianMultiplier H) f
    hL hR (gaussianMultiplier_analytic_vendored hH') hlocal htop hzero heq hρ hregular
    hRρ (gaussianMultiplier_ne_zero_vendored (hcontract ρ (lt_trans hboundary hρ)))

end RH.Bridge.Continuation
end

/-! ## Tom's bridge: `HalfChain/Supremum.lean` (θ = ½) -/
namespace RH.Bridge.HalfChain.Supremum

noncomputable section




theorem continuationMargin_pos_half_vendored {β ω σ : ℝ}
    (hω : ω < β - 1/2) (hσ : 0 < σ) :
    0 < continuationMargin_half β ω σ := by
  exact lt_min (sub_pos.mpr hω) hσ

theorem continuationMargin_le_gap_half_vendored (β ω σ : ℝ) :
    continuationMargin_half β ω σ ≤ β - 1/2 - ω :=
  min_le_left _ _

theorem continuation_boundary_gt_half_vendored {β ω σ : ℝ} (hω : 0 < ω) :
    1/2 < β - continuationMargin_half β ω σ := by
  have h := continuationMargin_le_gap_half_vendored β ω σ
  linarith

theorem max_signal_exponents_half_vendored (β ω σ c : ℝ) :
    max (1/2 + c + ω) (β + c - σ) =
      β + c - continuationMargin_half β ω σ := by
  unfold continuationMargin_half
  rcases le_total (β - 1/2 - ω) σ with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    linarith
  · rw [min_eq_right h, max_eq_right (by linarith)]

end

end RH.Bridge.HalfChain.Supremum

/-! ## Tom's bridge: `HalfChain/Continuation.lean` (θ = ½) -/

noncomputable section
open Filter Asymptotics MeasureTheory
open scoped Topology
namespace RH.Bridge.HalfChain.Continuation
open RH.Bridge.Continuation

theorem common_signal_bound_with_margin_half_vendored (J f : ℝ → ℂ) (β ω σ c : ℝ)
    (hJ : J =O[atTop] (fun x : ℝ => x ^ (1/2 + c + ω)))
    (herror : (fun x => J x - f x) =O[atTop]
      (fun x : ℝ => x ^ (β + c - σ))) :
    f =O[atTop] (fun x : ℝ =>
      x ^ (β + c - Supremum.continuationMargin_half β ω σ)) := by
  simpa only [Supremum.max_signal_exponents_half_vendored] using
    common_signal_bound_vendored J f (1/2 + c + ω) (β + c - σ) hJ herror

theorem nonzero_of_common_signal_half_vendored (β ω σ c : ℝ) (hω : 0 < ω)
    (L Lregular R H : ℂ → ℂ) (J f : ℝ → ℂ)
    (hL : AnalyticOnNhd ℂ Lregular
      {s : ℂ | β - Supremum.continuationMargin_half β ω σ < s.re})
    (hR : AnalyticOnNhd ℂ R
      {s : ℂ | β - Supremum.continuationMargin_half β ω σ < s.re})
    (hH : AnalyticOnNhd ℂ H {s : ℂ | 1/2 < s.re})
    (hcontract : ∀ s : ℂ, 1/2 < s.re → ‖H s - 1‖ ≤ (1 / 2 : ℝ))
    (hlocal : LocallyIntegrableOn f (Set.Ioi 0))
    (hzero : RapidDecayAtZero f)
    (hJ : J =O[atTop] (fun x : ℝ => x ^ (1/2 + c + ω)))
    (herror : (fun x => J x - f x) =O[atTop]
      (fun x : ℝ => x ^ (β + c - σ)))
    (heq : ∀ s : ℂ, max (β - Supremum.continuationMargin_half β ω σ) 1 < s.re →
      Lregular s * signalMellin f c s = R s * gaussianMultiplier H s)
    {ρ : ℂ} (hρ : β - Supremum.continuationMargin_half β ω σ < ρ.re)
    (hregular : Lregular ρ = R ρ * L ρ) (hRρ : R ρ ≠ 0) : L ρ ≠ 0 := by
  have hboundary := Supremum.continuation_boundary_gt_half_vendored (β := β) (σ := σ) hω
  have hH' : AnalyticOnNhd ℂ H
      {s : ℂ | β - Supremum.continuationMargin_half β ω σ < s.re} :=
    hH.mono (fun s hs => lt_trans hboundary hs)
  have htop : f =O[atTop] (fun x : ℝ =>
      x ^ ((β - Supremum.continuationMargin_half β ω σ) + c)) := by
    have hexp : (β - Supremum.continuationMargin_half β ω σ) + c =
        β + c - Supremum.continuationMargin_half β ω σ := by ring
    simpa only [hexp] using common_signal_bound_with_margin_half_vendored J f β ω σ c hJ herror
  exact nonzero_of_regularized_signal_vendored _ 1 c L Lregular R (gaussianMultiplier H) f
    hL hR (gaussianMultiplier_analytic_vendored hH') hlocal htop hzero heq hρ hregular
    hRρ (gaussianMultiplier_ne_zero_vendored (hcontract ρ (lt_trans hboundary hρ)))

end RH.Bridge.HalfChain.Continuation
end

/-! ## Tom's bridge: `HalfChain/ParametersCentralBudget.lean` (θ = ½) -/

noncomputable section
namespace RH.Bridge.HalfChain.Parameters

theorem exists_central_budget_half_vendored (Δ : ℝ) (hΔ : 0<Δ) :
    ∃ t : ℝ,0< t ∧ t<Δ/4 ∧ t≤1/1000000000000 ∧
      (0:ℝ)<1/200 ∧ (1/200:ℝ)<1/100 ∧
      (2923/3600:ℝ)+t+2*t≤1749914039/2000000000 ∧ (1749914039/2000000000:ℝ)≤37/42 ∧ t≤677/3600 ∧
      0<Δ-t/4 ∧ Δ-t/4<Δ ∧
      (-5055179053/27000000000+Δ-t+t/8+t/8 : ℝ)≤10137320947/54000000000+(Δ-t/4) ∧
      ∀N : ℕ,∃allowance : ℝ,0< allowance ∧
      ∀ε e eps : ℝ,0≤ε → ε≤ allowance → 0≤ e → e≤ allowance →
        0≤ eps → eps≤ allowance →
        159*ε+t+t+7*t≤1/32 ∧
        (2923/3600)*(159*ε+t+t+7*t)+2*t+(3/2)*(2*t)+
          (26*e+(N+8)*eps+t+(250257883/1500000000)*t)+(t+t+t)+t≤1/10000000000 := by
  let t := min (Δ/8) (1/1000000000000)
  have ht : 0< t := lt_min (by positivity) (by norm_num)
  have htΔ : t≤Δ/8 := min_le_left _ _
  have ht1 : t≤1/1000000000000 := min_le_right _ _
  refine ⟨t,ht,by linarith,ht1,by norm_num,by norm_num,by linarith,
    by norm_num,by linarith,by linarith,by linarith,by linarith,?_⟩
  intro N
  let allowance := t/((N:ℝ)+2000)
  have hden : 0<(N:ℝ)+2000 := by positivity
  have ha : 0< allowance := div_pos ht hden
  have ha0 : allowance≤ t/2000 := div_le_div_of_nonneg_left ht.le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have hap : allowance*((N:ℝ)+2000)=t := by dsimp [allowance];field_simp
  refine ⟨allowance,ha,?_⟩
  intro ε e eps hε hεa he hea heps hepsa
  have hεt : 2000*ε≤ t := by linarith
  have het : 2000*e≤ t := by linarith
  have hepsN : ((N:ℝ)+2000)*eps≤ t := by
    have h := mul_le_mul_of_nonneg_left hepsa hden.le
    nlinarith
  have heps8 : ((N:ℝ)+8)*eps≤ t := by nlinarith
  constructor <;> nlinarith
end RH.Bridge.HalfChain.Parameters
end

#print axioms RH.Bridge.Continuation.nonzero_of_regularized_signal_vendored
#print axioms RH.Bridge.Continuation.nonzero_of_common_signal_vendored
#print axioms RH.Bridge.Supremum.seven_eighths_of_uniform_margin_with_sentinel_vendored
#print axioms RH.Bridge.HalfChain.Supremum.max_signal_exponents_half_vendored
#print axioms RH.Bridge.HalfChain.Continuation.common_signal_bound_with_margin_half_vendored
#print axioms RH.Bridge.HalfChain.Continuation.nonzero_of_common_signal_half_vendored
#print axioms RH.Bridge.HalfChain.Parameters.exists_central_budget_half_vendored
