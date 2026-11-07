import Theorems
import Vendor.Nov01.Polya
import Scan.plans_2026_11_01.connect_leeyang.RealZeroDoor

open RH.ConnectLeeYang

theorem xl (t : ℂ) : xiLine t = RH.Thesis.Polya.xiLine t := by
  unfold xiLine; rw [RH.Thesis.Polya.xiLine_eq_xi_vendored, mul_comm]
theorem xl' : xiLine = RH.Thesis.Polya.xiLine := funext xl
-- toT & co
example : toT = RH.Thesis.Polya.toT := rfl
example : Continuous toT := RH.Thesis.Polya.toT_continuous
example : ∀ ρ : ℂ, 1 / 2 + toT ρ * Complex.I = ρ := RH.Thesis.Polya.affine_inverse
example : ∀ ρ : ℂ, (toT ρ).im = 1 / 2 - ρ.re := RH.Thesis.Polya.toT_im
example : ∀ s, xiLine (toT s) = RH.Thesis.Xi.xi s := RH.Thesis.Polya.xiLine_toT
example : RH.Thesis.Xi.xi 2 ≠ 0 := RH.Thesis.Polya.xi_two_ne_zero
example : ∀ {s : ℂ}, 1 / 2 < s.re → riemannZeta s = 0 → RH.Thesis.Xi.xi s = 0 := RH.Thesis.Polya.xi_eq_zero_of_zeta_zero
example : ∀ ρ : ℂ, RH.Thesis.Xi.xi ρ = 0 ↔ RH.Thesis.IsNontrivialZero ρ := RH.Thesis.Xi.xi_zero_iff
example : Differentiable ℂ RH.Thesis.Xi.xi := RH.Thesis.Xi.xi_differentiable
example : RH.Thesis.Xi.xi 0 = 1/2 := RH.Thesis.Xi.xi_zero
example : RH.Thesis.Xi.xi 1 = 1/2 := RH.Thesis.Xi.xi_one
example : ∀ {s : ℂ}, s ≠ 0 → s ≠ 1 → RH.Thesis.Xi.xi s = s * (s - 1) / 2 * completedRiemannZeta s := @RH.Thesis.Xi.xi_eq_completed
-- the door
example : ∀ (F : ℕ → ℂ → ℂ), (∀ k, Differentiable ℂ (F k)) → (∀ k z, F k z = 0 → z.im = 0) →
    TendstoLocallyUniformly F xiLine Filter.atTop → RiemannHypothesis := by
  intro F h1 h2 h3; rw [xl'] at h3; exact RH.Thesis.Polya.rh_of_realRooted_approximants F h1 h2 h3
-- deBruijn sequence via smul
example : ∀ (H : ℝ → ℂ → ℂ) (t : ℕ → ℝ) (c : ℂ), c ≠ 0 → (∀ x, Differentiable ℂ (H x)) →
    (∀ k z, H (t k) z = 0 → z.im = 0) →
    TendstoLocallyUniformly (fun k z => H (t k) z) (fun z => c * xiLine z) Filter.atTop → RiemannHypothesis := by
  intro H t c hc hd hz hconv; rw [xl'] at hconv
  exact RH.Thesis.Polya.rh_of_realRooted_approximants_smul c hc (fun k z => H (t k) z) (fun k => hd _) hz hconv
-- polynomials
example : ∀ (p : ℕ → Polynomial ℂ), (∀ k z, Polynomial.eval z (p k) = 0 → z.im = 0) →
    TendstoLocallyUniformly (fun k z => Polynomial.eval z (p k)) xiLine Filter.atTop → RiemannHypothesis := by
  intro p hz hconv; rw [xl'] at hconv
  exact RH.Thesis.Polya.rh_of_realRooted_approximants _ (fun k => Polynomial.differentiable _) hz hconv
-- siteProd uses sealed prod_sites
#print axioms RH.ConnectLeeYang.siteProd_LY
#print axioms RH.ConnectLeeYang.rh_of_siteProd_approximants
#check @RH.ConnectLeeYang.siteProd
#print RH.ConnectLeeYang.siteProd
