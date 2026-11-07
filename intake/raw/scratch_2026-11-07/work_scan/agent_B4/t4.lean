import Scan.plans_2026_11_01.ccfill.CCFill
import Theorems.Thm_RH_Thesis_CC_Skel_sonin_trace_identity
import Theorems.Thm_RH_Thesis_CC_Skel_eps_form_bound
open RH.Thesis.CC.Skel
-- N1 of the two parts is exactly the frozen open statement
example (h3 : Fill.SonTrFinite) (h5 : Fill.SonTrIdentity) : (∃ ε : ℝ → ℝ, Continuous ε ∧ (∀ t, ε (-t) = ε t) ∧
      ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g → RH.Thesis.poleMoment g = 0 →
        sonTr g ≠ ⊤ ∧ (sonTr g).toReal = archPart g + epsForm ε g) := Fill.N1_of_M3_M5 h3 h5
-- converse direction: sealed N1 gives M3∧M5?  M3 from N1:
example (h : ∃ ε : ℝ → ℝ, Continuous ε ∧ (∀ t, ε (-t) = ε t) ∧
      ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g → RH.Thesis.poleMoment g = 0 →
        sonTr g ≠ ⊤ ∧ (sonTr g).toReal = archPart g + epsForm ε g) : Fill.SonTrFinite ∧ Fill.SonTrIdentity := by
  obtain ⟨ε, h1, h2, h3⟩ := h
  exact ⟨fun x a b g hg hp => (h3 x a b g hg hp).1, ⟨ε, h1, h2, fun x a b g hg hp => (h3 x a b g hg hp).2⟩⟩
-- N2 from sonTrUpper: sealed eps_form_bound
example (hU : Fill.SonTrUpper) : ∀ ε : ℝ → ℝ, Continuous ε → (∀ t, ε (-t) = ε t) →
    (∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g → RH.Thesis.poleMoment g = 0 →
        sonTr g ≠ ⊤ ∧ (sonTr g).toReal = archPart g + epsForm ε g) →
    ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g → RH.Thesis.poleMoment g = 0 →
      epsForm ε g ≤ 17 * (∫ w, g w) ^ 2 := fun ε _ _ hid => Fill.N2_of_U hU ε hid
