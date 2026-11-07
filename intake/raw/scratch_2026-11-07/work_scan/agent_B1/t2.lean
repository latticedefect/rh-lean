import Scan.plans_2026_11_01.hodge.Hodge
import Theorems.Thm_RH_E8Hodge_hodge_index_abstract
import Theorems.Thm_RH_E8Hodge_photonFree_iff_hodgeHyp
import Theorems.Thm_RH_E8Hodge_hodge_perp_negSemidef
import Theorems.Thm_RH_ConnectWeil_pfSpan_iff_pfMat
open Matrix
section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
-- A1 hodge_index_abstract
example [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} {H : V}
    (hsym : ∀ x y, B x y = B y x) (hH : 0 < B H H) (h : ¬ ∃ D : V, B D H = 0 ∧ 0 < B D D) :
    (∀ D, B D H = 0 → B D D ≤ 0) ∧ (∀ D, B D D * B H H ≤ B D H ^ 2) ∧
      (∀ W : Submodule ℝ V, (∀ w ∈ W, w ≠ 0 → 0 < B w w) → Module.finrank ℝ W ≤ 1) ∧
      (∃ W : Submodule ℝ V, (∀ w ∈ W, w ≠ 0 → 0 < B w w) ∧ Module.finrank ℝ W = 1) :=
  RH.E8Hodge.hodge_index_abstract hsym hH h
-- hodge_inequality via sealed hodge_index_abstract
example [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} {H : V} (hsym : ∀ x y, B x y = B y x) (hH : 0 < B H H) (h : RH.Hodge.HodgeHyp B H) (D : V) : B D D * B H H ≤ B D H ^ 2 :=
  (RH.E8Hodge.hodge_index_abstract hsym hH ((RH.Hodge.hodgeHyp_iff_not_exists B H).mp h)).2.1 D
example [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} {H : V} (hsym : ∀ x y, B x y = B y x) (hH : 0 < B H H) (h : RH.Hodge.HodgeHyp B H) (W : Submodule ℝ V) (hW : ∀ w ∈ W, w ≠ 0 → 0 < B w w) : Module.finrank ℝ W ≤ 1 :=
  (RH.E8Hodge.hodge_index_abstract hsym hH ((RH.Hodge.hodgeHyp_iff_not_exists B H).mp h)).2.2.1 W hW
end
-- photonFree_iff_hodgeHyp -> pfMat
example {n : Type*} [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ) (c x₀ : n → ℝ) (hx : A₀ *ᵥ x₀ = c) :
    (∀ w : n → ℝ, c ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (A₀ *ᵥ w)) ↔ RH.Hodge.HodgeHyp (RH.Hodge.negForm A₀) x₀ :=
  RH.E8Hodge.photonFree_iff_hodgeHyp A₀ c x₀ hx
open RH.Thesis RH.ConnectWeil in
example {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℝ) (φ : ι → ℝ → ℝ) (x₀ : ι → ℝ)
    (hx : gram x φ *ᵥ x₀ = poleVec φ) :
    PFMat x φ ↔ RH.Hodge.HodgeHyp (RH.Hodge.negForm (gram x φ)) x₀ :=
  RH.E8Hodge.photonFree_iff_hodgeHyp (gram x φ) (poleVec φ) x₀ hx
open RH.Thesis RH.ConnectWeil in
example {ι : Type*} [Fintype ι] [DecidableEq ι] {y : ℝ} {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, IsWindow y (φ i)) (hA : ArchInt φ) (x : ℝ) (x₀ : ι → ℝ)
    (hx : gram x φ *ᵥ x₀ = poleVec φ) :
    PFSpan x φ ↔ RH.Hodge.HodgeHyp (RH.Hodge.negForm (gram x φ)) x₀ :=
  (pfSpan_iff_pfMat hφ hA x).trans (RH.E8Hodge.photonFree_iff_hodgeHyp (gram x φ) (poleVec φ) x₀ hx)
