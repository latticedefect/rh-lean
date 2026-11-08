import OriginalMellinRH

/-!
V298 development: actual-zeta endpoint for a family of multiplier continuations.
Every analytic and coverage premise is explicit. The intended projected reader
must still supply these premises. This theorem does not assert its signed bound.
-/

noncomputable section
open Complex Filter Topology Set

namespace DesertTargetAudit.V298
open Generations

/-- Continuations of multiplied compensated Dirichlet series suffice if their
multipliers cover the half-plane, apart from the removed pole at one. -/
theorem riemannHypothesis_of_multiplier_continuations {ι : Type*}
    (M G : ι → ℂ → ℂ)
    (hM : ∀ i, DifferentiableOn ℂ (M i) {s | 1 / 2 < s.re})
    (hG : ∀ i, DifferentiableOn ℂ (G i) {s | 1 / 2 < s.re})
    (hseries : ∀ i s, 1 < s.re →
      G i s = M i s * (LSeries vonM s - LSeries 1 s))
    (hcover : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → ∃ i, M i s ≠ 0) :
    RiemannHypothesis := by
  let U : Set ℂ := {s | 1 / 2 < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have h2U : (2 : ℂ) ∈ U := by norm_num [U]
  have hext (i : ι) : EqOn (fun s => M i s * deriv zetaReg s)
      (fun s => -zetaReg s * (M i s * zetaSing s + G i s)) U := by
    have hder : DifferentiableOn ℂ (deriv zetaReg) U := by
      intro s _
      exact (differentiable_zetaReg.analyticAt s).deriv.differentiableAt.differentiableWithinAt
    have ha1 : AnalyticOnNhd ℂ (fun s => M i s * deriv zetaReg s) U :=
      ((hM i).mul hder).analyticOnNhd hUo
    have ha2 : AnalyticOnNhd ℂ
        (fun s => -zetaReg s * (M i s * zetaSing s + G i s)) U :=
      (differentiable_zetaReg.differentiableOn.neg.mul
        (((hM i).mul differentiable_zetaSing.differentiableOn).add (hG i))).analyticOnNhd hUo
    refine ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hUc h2U ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    rw [deriv_zetaReg hs, hseries i s hs]
    ring
  intro ρ hρ htriv h1
  by_contra hre
  obtain ⟨ρ', hz', h1', hgt⟩ := exists_zero_re_gt hρ htriv h1 hre
  have hρU : ρ' ∈ U := hgt
  obtain ⟨i, hi⟩ := hcover ρ' hgt h1'
  have hMc : ContinuousAt (M i) ρ' :=
    ((hM i).differentiableAt (hUo.mem_nhds hρU)).continuousAt
  have hGc : ContinuousAt (G i) ρ' :=
    ((hG i).differentiableAt (hUo.mem_nhds hρU)).continuousAt
  have hq : ContinuousAt (fun s => -(zetaSing s + G i s / M i s)) ρ' :=
    ((differentiable_zetaSing ρ').continuousAt.add (hGc.div hMc hi)).neg
  have h0 : zetaReg ρ' = 0 := by
    rw [zetaReg_of_ne h1', hz', mul_zero]
  have hloc : ∀ᶠ s in 𝓝 ρ', zetaReg s = 0 := by
    apply eventually_eq_zero_of_deriv_eq_mul
      (q := fun s => -(zetaSing s + G i s / M i s))
      (differentiable_zetaReg.analyticAt ρ') hq _ h0
    filter_upwards [hUo.mem_nhds hρU, hMc.eventually_ne hi] with s hs hms
    apply mul_left_cancel₀ hms
    calc
      M i s * deriv zetaReg s =
          -zetaReg s * (M i s * zetaSing s + G i s) := hext i hs
      _ = M i s * (-(zetaSing s + G i s / M i s) * zetaReg s) := by
        field_simp
  have hzero : EqOn zetaReg 0 U :=
    (differentiable_zetaReg.differentiableOn.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hUc hρU hloc
  exact zetaReg_ne_zero_of_one_le_re (by norm_num : 1 ≤ (2 : ℂ).re) (hzero h2U)

end DesertTargetAudit.V298
