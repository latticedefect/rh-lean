import OAI.Thesis.ClassicalRH.Confluence.CloseTarget
import OAI.Bridge.GramPhotonSplit

/-!
# The thesis close's payment, on the photon line (2026-10-22)

The ported thesis close (`OAI/Thesis/ClassicalRH/Confluence/CloseTarget.lean`) has the payment lemma
`psd_of_one_line_payment`: a real symmetric form whose negative set is one line `ℝ·d`, plus a rank-one payment
`c·d dᵀ` covering that line, is positive semidefinite. `GramPhotonSplit.photon v` is the projection onto the photon
family `v`. For one unit vector `d`, `‖photon d w‖² = |⟪d, w⟫|²`, so the rank-one payment **is** the photon energy.
This file states the payment on `GramPhotonSplit`'s photon and joins it to the thesis close:

* `photon_single`, `norm_photon_single` (**proved**): `photon d w = ⟪d, w⟫·d` and `‖photon d w‖² = ‖⟪d, w⟫‖²` for
  `‖d‖ = 1`.
* `paid_nonneg` (**proved**, standard axioms): a homogeneous real form `Q` on a complex inner-product space whose negative
  set lies on the photon line `ℂ·d`, with payment `Q(d) + c ≥ 0`, gives `Q + c‖P_d‖² ≥ 0` everywhere. This is
  `psd_of_one_line_payment` with the rank-one term read as the photon's energy.
* `rh_of_photon_payment` (**proved**, through the thesis's cited axiom `weil_criterion_windows`, Weil 1952): if, at every
  level, the Weil form on windows is such a paid form, `W_x(g) = Q_x(Φ_x g) + c_x‖P_{d_x}(Φ_x g)‖²`, every nontrivial
  zero of `ζ` has real part `½`.

Open: the decomposition hypothesis `hW` (the one-relation law, measured `n_neg(A − P) = 1`, and the pole payment, for the
actual Weil form). Not proved here.
-/

namespace OAI

noncomputable section
open scoped InnerProductSpace ComplexConjugate

namespace Bridge.PaymentPhoton
open Bridge.GramPhotonSplit ClassicalRH.Confluence.StabilityTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem photon_single (d w : E) : photon (fun _ : Unit => d) w = ⟪d, w⟫_ℂ • d := by
  simp [photon]

theorem norm_photon_single {d : E} (hd : ‖d‖ = 1) (w : E) :
    ‖photon (fun _ : Unit => d) w‖ ^ 2 = ‖⟪d, w⟫_ℂ‖ ^ 2 := by
  rw [photon_single, norm_smul, hd, mul_one]

/-- **The payment lemma on the photon line.** -/
theorem paid_nonneg (Q : E → ℝ) (hQ : ∀ (t : ℂ) (w : E), Q (t • w) = ‖t‖ ^ 2 * Q w)
    {d : E} (hd : ‖d‖ = 1) {c : ℝ} (hc : 0 ≤ c)
    (hline : ∀ w, Q w < 0 → ∃ t : ℂ, w = t • d) (hpay : 0 ≤ Q d + c) (w : E) :
    0 ≤ Q w + c * ‖photon (fun _ : Unit => d) w‖ ^ 2 := by
  by_cases hw : 0 ≤ Q w
  · exact add_nonneg hw (mul_nonneg hc (sq_nonneg _))
  · push_neg at hw
    obtain ⟨t, rfl⟩ := hline w hw
    have hdd : ⟪d, d⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hd]; simp
    rw [hQ, norm_photon_single hd, inner_smul_right, hdd, mul_one]
    have : ‖t‖ ^ 2 * Q d + c * ‖t‖ ^ 2 = ‖t‖ ^ 2 * (Q d + c) := by ring
    rw [this]
    exact mul_nonneg (sq_nonneg _) hpay

/-- **RH from the photon payment on windows**, through the thesis close (`vacuum_stability_implies_rh`, whose one
project axiom is the cited `weil_criterion_windows`). -/
theorem rh_of_photon_payment (Φ : ℝ → (ℝ → ℝ) → E) (Q : ℝ → E → ℝ)
    (hQ : ∀ x (t : ℂ) (w : E), Q x (t • w) = ‖t‖ ^ 2 * Q x w)
    (d : ℝ → E) (hd : ∀ x, ‖d x‖ = 1) (c : ℝ → ℝ) (hc : ∀ x, 0 ≤ c x)
    (hline : ∀ x w, Q x w < 0 → ∃ t : ℂ, w = t • d x) (hpay : ∀ x, 0 ≤ Q x (d x) + c x)
    (hW : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g = Q x (Φ x g) + c x * ‖photon (fun _ : Unit => d x) (Φ x g)‖ ^ 2) :
    ∀ s : ℂ, ClassicalRH.Confluence.Transport.IsNontrivialZero s → s.re = 1 / 2 :=
  vacuum_stability_implies_rh fun x hx g hg => by
    rw [hW x hx g hg]
    exact paid_nonneg (Q x) (hQ x) (hd x) (hc x) (hline x) (hpay x) _

end Bridge.PaymentPhoton

end

end OAI

#print axioms OAI.Bridge.PaymentPhoton.paid_nonneg
#print axioms OAI.Bridge.PaymentPhoton.rh_of_photon_payment
