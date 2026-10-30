import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

namespace RH.Golden
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
noncomputable def chi5 : DirichletCharacter ℂ 5 :=
  (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)
def GoldenRH : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s * DirichletCharacter.LFunction chi5 s ≠ 0
theorem zeta_ne_zero_of_goldenRH (h : GoldenRH) (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  left_ne_zero_of_mul (h s hs)
theorem goldenRH_iff : GoldenRH ↔ (∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) ∧
    (∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction chi5 s ≠ 0) :=
  ⟨fun h => ⟨zeta_ne_zero_of_goldenRH h, fun s hs => right_ne_zero_of_mul (h s hs)⟩,
   fun ⟨h1, h2⟩ s hs => mul_ne_zero (h1 s hs) (h2 s hs)⟩
theorem chi5_two : chi5 (2 : ZMod 5) = -1 := by
  have : quadraticChar (ZMod 5) 2 = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare]; decide
  simp [chi5, this]
theorem chi5_ne_one : chi5 ≠ 1 := by
  intro h
  have h2 := chi5_two
  rw [h, MulChar.one_apply (by decide)] at h2
  norm_num at h2
theorem golden_ne_zero_of_one_le_re (s : ℂ) (hs : 1 ≤ s.re) :
    riemannZeta s * DirichletCharacter.LFunction chi5 s ≠ 0 :=
  mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hs)
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re chi5 (Or.inl chi5_ne_one) hs)
end RH.Golden
