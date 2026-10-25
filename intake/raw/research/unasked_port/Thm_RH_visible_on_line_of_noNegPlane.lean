-- theorem_name: RH.visible_on_line_of_noNegPlane   (module slug Thm_RH_visible_on_line_of_noNegPlane)
-- Tier: Theorem (finite linear algebra). A level in zero-sum shape with the partner property `Ξ s = 0 → Ξ(1 − s̄) = 0`
-- whose form has no negative-definite plane has every visible zero on `Re s = ½`: an off-line pair would give a
-- second negative square (the finite Sylvester lemma).
import Definitions.Def_RH_Kappa

universe u

theorem RH.visible_on_line_of_noNegPlane {Ξ : ℂ → ℂ} {H : ℝ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (hpartner : ∀ s, Ξ s = 0 → Ξ (1 - (starRingEnd ℂ) s) = 0) (Z : RH.LevelZeroSum Ξ H V)
    (hκ : ∀ u v, ¬ RH.NegPlaneG Z.Q u v) :
    ∀ s, |s.im| < H → Ξ s = 0 → s.re = 1 / 2 := by sorry
