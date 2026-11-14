-- rh-lean's own. RH gives stationary positivity at every length, so the Levinson door's hypotheses are RH and no more.
-- The odd sector comes from the thesis's explicit formula on windows, `RiemannHypothesis.Assembly.explicit_formula_windows_weighted`
-- (the thesis layout `plans_2026-11-12/thesis_unit11_layout/`, whose definitions equal the sealed `RH.Thesis` ones by `rfl`),
-- applied to three even windows. This file cannot be imported together with `OddSectorTwo` or `CrossPairing`: they import the
-- level-three vendor modules, which declare thesis names again.
import RiemannHypothesis.Assembly
import LevinsonStep
import Theorems.Thm_RH_Thesis_TheSwing_stability_of_rh
import Theorems.Thm_RH_Hub_mathlibRH_imp_thesisRH

set_option autoImplicit false
noncomputable section

namespace RH.LevinsonEquiv

open MeasureTheory RH.Thesis RH.OddPrimeTwo RH.LevinsonStep
open scoped ArithmeticFunction

variable {x : ℝ} {g : ℝ → ℝ}

/-! ### The stationary form of an odd window from three even windows, at every level -/

lemma combS_of_oddWindow (hx : 0 < x) (hg : IsOddWindow x g) : combS g = primeComb x g := by
  have hh := isWindow_anti hg
  have hdg := deriv_anti hg
  unfold combS primeComb
  apply tsum_eq_sum
  intro n hn
  simp only [Finset.mem_Icc, not_and_or, not_le] at hn
  rcases hn with hn | hn
  · have : n = 0 := by omega
    subst this; simp
  · have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt hn
    have hz := autocorr_deriv_far hh (Real.log_lt_log hx hxn)
    rw [hdg] at hz
    rw [hz, mul_zero]

/-- **The stationary form of an odd window from three even windows.** For an odd window `g` of level `x`, with
`h = anti x g` its even antiderivative, `weilS g = (W_x(h) + W_x(h″) − W_x(h + h″)) / 2`. -/
theorem weilS_odd_eq (hx : 1 < x) (hg : IsOddWindow x g) :
    weilS g = (weilForm x (anti x g) + weilForm x (deriv (deriv (anti x g)))
      - weilForm x (fun w => anti x g w + deriv (deriv (anti x g)) w)) / 2 := by
  have hh : IsWindow x (anti x g) := isWindow_anti hg
  have hdg : deriv (anti x g) = g := deriv_anti hg
  have h2 := isWindow_deriv2 hh
  have hs := isWindow_add hh h2
  -- the archimedean term
  have j1 := RH.Bet.integrableOn_sq_arch hh
  have j2 := RH.Bet.integrableOn_sq_arch h2
  have j3 := RH.Bet.integrableOn_sq_arch hs
  have e : (fun τ => (cosTransform g τ ^ 2 + sinTransform g τ ^ 2) * archKernel τ)
      = fun τ => (1 / 2) * ((cosTransform (anti x g) τ ^ 2 * archKernel τ
          + cosTransform (deriv (deriv (anti x g))) τ ^ 2 * archKernel τ)
        - cosTransform (fun w => anti x g w + deriv (deriv (anti x g)) w) τ ^ 2 * archKernel τ) := by
    funext τ
    have hS : sinTransform g τ = -τ * cosTransform (anti x g) τ := by
      have := sinTransform_deriv hh τ
      rwa [hdg] at this
    rw [cosTransform_of_odd hg.odd, hS]
    have ht := tau_sq_mul_sq hh τ
    linear_combination (archKernel τ) * ht
  have j12 : IntegrableOn (fun τ => cosTransform (anti x g) τ ^ 2 * archKernel τ
      + cosTransform (deriv (deriv (anti x g))) τ ^ 2 * archKernel τ) (Set.Ioi 0) := j1.add j2
  have hA : (∫ τ in Set.Ioi (0 : ℝ), (cosTransform g τ ^ 2 + sinTransform g τ ^ 2) * archKernel τ)
      = (1 / 2) * ((∫ τ in Set.Ioi (0 : ℝ), cosTransform (anti x g) τ ^ 2 * archKernel τ)
          + (∫ τ in Set.Ioi (0 : ℝ), cosTransform (deriv (deriv (anti x g))) τ ^ 2 * archKernel τ)
        - ∫ τ in Set.Ioi (0 : ℝ),
            cosTransform (fun w => anti x g w + deriv (deriv (anti x g)) w) τ ^ 2 * archKernel τ) := by
    rw [e, integral_const_mul, integral_sub j12 j3, integral_add j1 j2]
  -- the pole term
  have m2 := poleMoment_deriv2_window hh
  have m3 : poleMoment (fun w => anti x g w + deriv (deriv (anti x g)) w)
      = poleMoment (anti x g) + poleMoment (deriv (deriv (anti x g))) := by
    unfold poleMoment
    rw [← integral_add (window_integrable_mul hh (by fun_prop)) (window_integrable_mul h2 (by fun_prop))]
    congr 1; funext w; ring
  have q1 : poleP g = -(1 / 2) * poleMoment (anti x g) := by
    have := poleP_deriv_window hh
    rw [hdg] at this
    rw [this, poleP_of_even hh.even]
  have q2 : poleMoment g = (1 / 2) * poleMoment (anti x g) := by
    have := poleMoment_deriv_window hh
    rw [hdg] at this
    exact this
  -- the comb
  have hC : combS g = (primeComb x (anti x g) + primeComb x (deriv (deriv (anti x g)))
      - primeComb x (fun w => anti x g w + deriv (deriv (anti x g)) w)) / 2 := by
    rw [combS_of_oddWindow (by linarith) hg]
    unfold primeComb
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    have p := autocorr_polar hh (Real.log (n : ℝ))
    rw [show autocorr (deriv (anti x g)) (Real.log (n : ℝ)) = autocorr g (Real.log (n : ℝ)) by rw [hdg]] at p
    linear_combination (-(1 / 2) * (Λ n / Real.sqrt (n : ℝ))) * p
  unfold weilS weilForm
  rw [hA, hC, q1, q2, m3, m2]
  ring

/-! ### RH gives the odd sector -/

lemma toThesis {f : ℝ → ℝ} (hf : IsWindow x f) : _root_.RiemannHypothesis.IsWindow x f :=
  ⟨hf.smooth, hf.even, hf.support⟩

/-- On the critical line a window's zero transform is the square of its cosine transform. -/
lemma zeroTransform_re_onLine (hRH : _root_.RiemannHypothesis.RiemannHypothesis)
    (ρ : _root_.RiemannHypothesis.Xi.XiZeros) {f : ℝ → ℝ} (hf : IsWindow x f) :
    (_root_.RiemannHypothesis.ExplicitFormulaWindows.zeroTransform f ρ.val).re = cosTransform f ρ.val.im ^ 2 := by
  have hnz : _root_.RiemannHypothesis.IsNontrivialZero ρ.val :=
    (_root_.RiemannHypothesis.Xi.xi_zero_iff ρ.val).mp ρ.property
  have hre : ρ.val.re = 1 / 2 := hRH ρ.val hnz
  have hρ : ρ.val = 1 / 2 + (ρ.val.im : ℂ) * Complex.I := by
    rw [show (1 / 2 : ℂ) + (ρ.val.im : ℂ) * Complex.I
        = (ρ.val.re : ℂ) + (ρ.val.im : ℂ) * Complex.I from by rw [hre]; norm_num]
    exact (Complex.re_add_im ρ.val).symm
  have hm := _root_.RiemannHypothesis.ExplicitFormulaWindows.mellinWindow_critical x f (toThesis hf) ρ.val.im
  rw [← hρ] at hm
  rw [_root_.RiemannHypothesis.ExplicitFormulaWindows.zeroTransform_sq x f (toThesis hf), hm]
  rw [show ((_root_.RiemannHypothesis.cosTransform f ρ.val.im : ℝ) : ℂ) ^ 2
      = (((_root_.RiemannHypothesis.cosTransform f ρ.val.im) ^ 2 : ℝ) : ℂ) from by push_cast; ring,
    Complex.ofReal_re]
  rfl

/-- **RH gives the odd sector at every level.** Proof path: the Levinson door's hypotheses are RH and no more. -/
theorem oddPos_of_rh (hRH : _root_.RiemannHypothesis) (hx : 1 < x) : OddPos x := by
  intro g hg
  have hT : _root_.RiemannHypothesis.RiemannHypothesis := RH.Hub.mathlibRH_imp_thesisRH hRH
  have hh : IsWindow x (anti x g) := isWindow_anti hg
  have h2 := isWindow_deriv2 hh
  have hs := isWindow_add hh h2
  obtain ⟨s1, e1⟩ := _root_.RiemannHypothesis.Assembly.explicit_formula_windows_weighted x hx _ (toThesis hh)
  obtain ⟨s2, e2⟩ := _root_.RiemannHypothesis.Assembly.explicit_formula_windows_weighted x hx _ (toThesis h2)
  obtain ⟨s3, e3⟩ := _root_.RiemannHypothesis.Assembly.explicit_formula_windows_weighted x hx _ (toThesis hs)
  have e1' : weilForm x (anti x g) = _ := e1
  have e2' : weilForm x (deriv (deriv (anti x g))) = _ := e2
  have e3' : weilForm x (fun w => anti x g w + deriv (deriv (anti x g)) w) = _ := e3
  rw [weilS_odd_eq hx hg, e1', e2', e3', ← Summable.tsum_add s1 s2, ← Summable.tsum_sub (s1.add s2) s3]
  refine div_nonneg (tsum_nonneg fun ρ => ?_) (by norm_num)
  rw [zeroTransform_re_onLine hT ρ hh, zeroTransform_re_onLine hT ρ h2, zeroTransform_re_onLine hT ρ hs]
  have ht := tau_sq_mul_sq hh ρ.val.im
  have hm := _root_.RiemannHypothesis.Xi.xiDivisor_nonneg ρ.val
  have hpos : 0 ≤ (_root_.RiemannHypothesis.Xi.xiDivisor ρ.val : ℝ)
      * (2 * (ρ.val.im ^ 2 * cosTransform (anti x g) ρ.val.im ^ 2)) := mul_nonneg hm (by positivity)
  rw [ht] at hpos
  nlinarith [hpos]

/-! ### The door is an equivalence -/

/-- **RH gives stationary positivity at every length.** -/
theorem statPos_of_rh (hRH : _root_.RiemannHypothesis) {L : ℝ} (hL : 0 < L) : StatPos L := by
  have hx : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
  have h := statPos_of_sectors hx
    (fun g hg => RH.Thesis.TheSwing.stability_of_rh (RH.Hub.mathlibRH_imp_thesisRH hRH) _ hx g hg)
    (oddPos_of_rh hRH hx)
  rwa [Real.log_exp] at h

/-- **RH ⇔ stationary positivity at every length**: the Weil form is nonnegative on every smooth function of compact
support, even or not. -/
theorem rh_iff_statPos : _root_.RiemannHypothesis ↔ ∀ L : ℝ, 0 < L → StatPos L :=
  ⟨fun h _ hL => statPos_of_rh h hL, fun h =>
    RH.riemann_hypothesis_of_zeta_ne_zero
      (RH.Window.leaf_of_thesisRH (TheSwing.stability_iff_rh.mp (stability_of_statPos h)))⟩

/-- RH gives every cross inequality of the Levinson door. -/
theorem cross_of_rh (hRH : _root_.RiemannHypothesis) (n : ℕ) (hn : 2 ≤ n) :
    Cross (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact cross_of_statPos (Real.log_le_log (by linarith) (by linarith))
    (statPos_of_rh hRH (Real.log_pos (by linarith)))

/-- **The Levinson door is an equivalence**: RH holds iff stationary positivity holds at length `log 2` and the cross
inequality holds for every `n ≥ 2`. (`RH.OddSectorTwo.statPos_log_two` proves the first conjunct.) -/
theorem rh_iff_base_and_cross : _root_.RiemannHypothesis ↔
    StatPos (Real.log 2) ∧ ∀ n : ℕ, 2 ≤ n → Cross (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)) :=
  ⟨fun h => ⟨statPos_of_rh h (Real.log_pos one_lt_two), cross_of_rh h⟩,
    fun h => riemannHypothesis_of_cross (m := 2) le_rfl (by simpa using h.1) h.2⟩

end RH.LevinsonEquiv

#print axioms RH.LevinsonEquiv.weilS_odd_eq
#print axioms RH.LevinsonEquiv.oddPos_of_rh
#print axioms RH.LevinsonEquiv.rh_iff_statPos
#print axioms RH.LevinsonEquiv.cross_of_rh
#print axioms RH.LevinsonEquiv.rh_iff_base_and_cross
