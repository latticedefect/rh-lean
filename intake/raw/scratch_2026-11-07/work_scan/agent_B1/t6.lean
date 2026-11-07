import Scan.plans_2026_11_01.hodge.Hodge
import Theorems.Thm_RH_E8Hodge_hodge_index_abstract
import Theorems.Thm_RH_E8Hodge_photonFree_iff_hodgeHyp
import Vendor.Nov01.ConnectWeil
import Vendor.Nov02.E8Hodge
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
example (A₀ : Matrix n n ℝ) (hsym : A₀ᵀ = A₀) (c x₀ : n → ℝ)
    (hx : A₀ *ᵥ x₀ = c) (hR : c ⬝ᵥ x₀ < 0)
    (hidx : ∀ u w : n → ℝ, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ 0 ≤ (a • u + b • w) ⬝ᵥ (A₀ *ᵥ (a • u + b • w))) :
    ∀ w : n → ℝ, c ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (A₀ *ᵥ w) :=
  (RH.ConnectWeil.pf_iff_index_le_one A₀ hsym c x₀ hx hR).mpr hidx
example (A₀ : Matrix n n ℝ) (hsym : A₀ᵀ = A₀) (c x₀ : n → ℝ)
    (hx : A₀ *ᵥ x₀ = c) (hR : c ⬝ᵥ x₀ < 0) :
    RH.Hodge.HodgeHyp (RH.Hodge.negForm A₀) x₀ ↔ ∀ u w : n → ℝ, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      0 ≤ (a • u + b • w) ⬝ᵥ (A₀ *ᵥ (a • u + b • w)) :=
  (RH.E8Hodge.photonFree_iff_hodgeHyp A₀ c x₀ hx).symm.trans (RH.ConnectWeil.pf_iff_index_le_one A₀ hsym c x₀ hx hR)
example (A₀ : Matrix n n ℝ) (hsym : A₀ᵀ = A₀) (c x₀ : n → ℝ)
    (hx : A₀ *ᵥ x₀ = c) (hR : c ⬝ᵥ x₀ < 0)
    (hpf : ∀ w : n → ℝ, c ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (A₀ *ᵥ w)) :
    (∀ W : Submodule ℝ (n → ℝ), (∀ w ∈ W, w ≠ 0 → 0 < RH.E8Hodge.negForm A₀ w w) → Module.finrank ℝ W ≤ 1) ∧
      (∃ W : Submodule ℝ (n → ℝ), (∀ w ∈ W, w ≠ 0 → 0 < RH.E8Hodge.negForm A₀ w w) ∧ Module.finrank ℝ W = 1) := by
  have hh := (RH.E8Hodge.photonFree_iff_hodgeHyp A₀ c x₀ hx).mp hpf
  have hH : 0 < RH.E8Hodge.negForm A₀ x₀ x₀ := by rw [RH.E8Hodge.negForm_photon A₀ c x₀ hx]; linarith
  have := RH.E8Hodge.hodge_index_abstract (RH.E8Hodge.negForm_symm A₀ hsym) hH ((RH.E8Hodge.hodgeHyp_iff_not_exists _ _).mp hh)
  exact ⟨this.2.2.1, this.2.2.2⟩
