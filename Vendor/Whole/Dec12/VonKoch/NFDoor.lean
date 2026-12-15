-- MOVED from intake/raw/plans_2026-12-12/von_koch/NFDoor.lean@b75b7a677 (whole file, raw).
import Theorems.Thm_RH_Collab_Mellin_differentiableOn_mellinCont
import Theorems.Thm_RH_Collab_Mellin_LSeries_eq_mellinCont
import Theorems.Thm_RH_Collab_Mellin_eventually_eq_zero_of_deriv_eq_mul
import Theorems.Thm_RH_Collab_Mellin_differentiable_zetaSing
import Theorems.Thm_RH_Collab_Mellin_zetaSing_of_ne
import Mathlib

/-!
# The analytic door for any Dirichlet series with an entire continuation

Let `g` be entire with `g(1) ≠ 0` and `g' = g · (1/(s − 1) − L(Λ, s))` on `Re s > 1`, the log-derivative of
`g = (s − 1) Z(s)` when `−Z'/Z = L(Λ)` (for `Z = ζ_K`, `Λ = Λ_K`). If the prime sum is `x + O(x^{½+ε})`, i.e.
`Σ_{n ≤ x} (Λ(n) − 1) = O(x^{½+ε})`, then `g` has no zero on `Re s > ½ + ε` (`ne_zero_of_psum_bound`).

The proof uses the record's Mellin toolkit (`RH.Collab.Mellin`). `mellinCont (Λ − 1)` continues `L(Λ − 1)` analytically to
`Re s > ½ + ε` (`differentiableOn_mellinCont`, `LSeries_eq_mellinCont`). So `q = −zetaSing − mellinCont (Λ − 1)`, which
equals `1/(s − 1) − L(Λ)` on `Re s > 1`, is analytic there, and `g' = q g` holds on the whole half-plane (identity theorem).
At a zero of `g` the record's `eventually_eq_zero_of_deriv_eq_mul` makes `g` vanish near it, hence everywhere, against
`g(1) ≠ 0`. The same argument as the record's sharp door for `ζ`, for any `g`.
-/

set_option autoImplicit false

namespace RH.NFDoor

open Complex Filter Topology Asymptotics RH.Collab.Mellin

/-- **The analytic door.** -/
theorem ne_zero_of_psum_bound (Λ : ℕ → ℂ) (g : ℂ → ℂ) (hg : Differentiable ℂ g) (hg1 : g 1 ≠ 0)
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable Λ s)
    (hode : ∀ s : ℂ, 1 < s.re → deriv g s = g s * (1 / (s - 1) - LSeries Λ s))
    {ε : ℝ} (hε : 0 ≤ ε) (hO : psum (Λ - 1) =O[atTop] fun x => x ^ (1 / 2 + ε))
    (s : ℂ) (hs : 1 / 2 + ε < s.re) : g s ≠ 0 := by
  set U : Set ℂ := {w | 1 / 2 + ε < w.re} with hUdef
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt (1 / 2 + ε)).isPreconnected
  set q : ℂ → ℂ := fun w => -zetaSing w - mellinCont (Λ - 1) w with hqdef
  have hmc : DifferentiableOn ℂ (mellinCont (Λ - 1)) U := differentiableOn_mellinCont (Λ - 1) hO
  have hq : DifferentiableOn ℂ q U := (differentiable_zetaSing.neg.differentiableOn).sub hmc
  have hq_eq : ∀ w : ℂ, 1 < w.re → 1 / 2 + ε < w.re → 1 / (w - 1) - LSeries Λ w = q w := by
    intro w hw hw'
    have hw1 : w ≠ 1 := by
      rintro rfl
      simp at hw
    have hs1 : LSeriesSummable (1 : ℕ → ℂ) w := LSeriesSummable_one_iff.2 hw
    have hsub : LSeries (Λ - 1) w = LSeries Λ w - LSeries 1 w := LSeries_sub (hsum w hw) hs1
    have hmce : LSeries (Λ - 1) w = mellinCont (Λ - 1) w :=
      LSeries_eq_mellinCont (Λ - 1) (by linarith) hO hw' ((hsum w hw).sub hs1)
    rw [LSeries_one_eq_riemannZeta hw] at hsub
    simp only [hqdef]
    rw [← hmce, hsub, zetaSing_of_ne hw1]
    ring
  have hgd : Differentiable ℂ (deriv g) := fun z => (hg.analyticAt z).deriv.differentiableAt
  have hF : AnalyticOnNhd ℂ (fun w => deriv g w - q w * g w) U :=
    ((hgd.differentiableOn).sub (hq.mul hg.differentiableOn)).analyticOnNhd hUo
  set w0 : ℂ := ((2 + ε : ℝ) : ℂ)
  have hw0re : w0.re = 2 + ε := by simp [w0]
  have hw0U : w0 ∈ U := by
    show 1 / 2 + ε < w0.re
    rw [hw0re]; linarith
  have hev : (fun w => deriv g w - q w * g w) =ᶠ[𝓝 w0] 0 := by
    have hnhds : ∀ᶠ w in 𝓝 w0, 1 < w.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show 1 < w0.re; rw [hw0re]; linarith)
    have hnhds' : ∀ᶠ w in 𝓝 w0, 1 / 2 + ε < w.re := hUo.mem_nhds hw0U
    filter_upwards [hnhds, hnhds'] with w hw hw'
    rw [hode w hw, hq_eq w hw hw']
    simp only [Pi.zero_apply]
    ring
  have hzero := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hw0U hev
  intro hgs
  have hsU : s ∈ U := hs
  have hode_U : ∀ᶠ w in 𝓝 s, deriv g w = q w * g w := by
    filter_upwards [hUo.mem_nhds hsU] with w hw
    have := hzero hw
    simp only [Pi.zero_apply] at this
    exact sub_eq_zero.1 this
  have hloc := eventually_eq_zero_of_deriv_eq_mul (hg.analyticAt s)
    ((hq.differentiableAt (hUo.mem_nhds hsU)).continuousAt) hode_U hgs
  have hgA : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  have hall := hgA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ s) hloc
  exact hg1 (hall (Set.mem_univ 1))

end RH.NFDoor
