import Theorems
import Vendor.Nov01.Polya
import Scan.plans_2026_11_01.connect_leeyang.XiHub

open RH.ConnectLeeYang

theorem xl (t : ℂ) : xiLine t = RH.Thesis.Polya.xiLine t := by
  unfold xiLine; rw [RH.Thesis.Polya.xiLine_eq_xi_vendored, mul_comm]
example : Differentiable ℂ xiLine := by
  have : xiLine = RH.Thesis.Polya.xiLine := funext xl
  rw [this]; unfold RH.Thesis.Polya.xiLine; exact (RH.Thesis.Xi.xi_differentiable.comp (by fun_prop))
example : ∀ (F : ℕ → ℂ → ℂ), (∀ k, DifferentiableOn ℂ (F k) {s | 1 / 2 < s.re}) →
    (∀ k s, 1 / 2 < s.re → F k s ≠ 0) → TendstoLocallyUniformlyOn F RH.Thesis.Xi.xi Filter.atTop {s | 1 / 2 < s.re} → RiemannHypothesis := by
  intro F hd hne hc
  exact RH.Hurwitz.riemannHypothesis_of_zeroFree_limit RH.Thesis.Xi.xi
    (fun s _ => RH.Thesis.Xi.xi_differentiable.analyticAt s) (RH.Thesis.Polya.xi_two_ne_zero)
    (fun s hs _ hz => RH.Thesis.Polya.xi_eq_zero_of_zeta_zero hs hz) F hd hne hc
example : ∀ {s : ℂ}, RH.Thesis.Xi.xi s = 0 → riemannZeta s = 0 := fun {s} h => ((RH.Thesis.Xi.xi_zero_iff s).1 h).1
