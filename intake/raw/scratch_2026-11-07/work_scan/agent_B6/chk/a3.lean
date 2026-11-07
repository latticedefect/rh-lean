import Mathlib
import Theorems
import Vendor
import Definitions
#check @RH.LocalWeil.orbitGram_card_negEigen_le_one
example : ∀ {p : ℕ} (B : RH.BrandtTower p) (ℓ : ℕ), Nat.Prime ℓ → ℓ.Coprime p → 0 < B.H → ∀ (v : Fin B.H → ℂ) (m : ℕ), ∃ (hQ : (Matrix.of fun j k : Fin m => B.pen ℓ ((B.T (ℓ ^ (j : ℕ))).mulVec v) ((B.T (ℓ ^ (k : ℕ))).mulVec v)).IsHermitian), (Finset.univ.filter fun i => hQ.eigenvalues i < 0).card ≤ 1 := by
  intro p B ℓ hℓ hcop hH v m
  exact RH.LocalWeil.orbitGram_card_negEigen_le_one B ℓ hℓ hcop hH v m
