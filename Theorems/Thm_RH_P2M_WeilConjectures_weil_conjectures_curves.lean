-- GENERATED statement from Prove2me e03db1bf-9bea-406e-b9e5-1dab71eb84d6 (accepted submission c2fed667-e86d-4d2d-9848-b4bbbd283351, Idealson; statement by Lucas) :: WeilConjectures.weil_conjectures_curves
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/WeilConjectures/Theorems/Thm_WeilConjectures_weil_conjectures_curves.lean; its proof is the vendored theorem WeilConjectures.weil_conjectures_curves of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.WeilConjectures.weil_conjectures_curves.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_WeilConjectures_weil_conjectures_curves
import Mathlib
import Vendor.P2M.Definitions.Def_WeilConjectures_projectiveSpace
import Vendor.P2M.Definitions.Def_WeilConjectures_zetaFunction

open AlgebraicGeometry CategoryTheory Polynomial

open WeilConjectures

namespace RH.P2M

@[blueprint "thm:rh-p2m-weilconjectures-weil-conjectures-curves"]
theorem WeilConjectures.weil_conjectures_curves (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [GeometricallyIrreducible f]
    (hproj : IsProjectiveOver k f) :
    ∃ (P : ℕ → ℤ[X]) (α : ℕ → Multiset ℂ),
      zetaFunction p f *
          (∏ i ∈ (Finset.range (2 * 1 + 1)).filter Even,
            ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ)) =
        ∏ i ∈ (Finset.range (2 * 1 + 1)).filter Odd,
            ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ) ∧
      P 0 = 1 - Polynomial.X ∧
      P (2 * 1) = 1 - C ((Nat.card k : ℤ) ^ 1) * Polynomial.X ∧
      (∀ i, 1 ≤ i → i ≤ 2 * 1 - 1 →
        (P i).map (Int.castRingHom ℂ) = ((α i).map fun a => 1 - C a * Polynomial.X).prod ∧
        ∀ a ∈ α i, a ≠ 0) ∧
      (∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
        ∀ t : ℂ, t ≠ 0 →
          (∏ i ∈ (Finset.range (2 * 1 + 1)).filter Even, aeval t (P i)) ≠ 0 →
          (∏ i ∈ (Finset.range (2 * 1 + 1)).filter Even,
              aeval (((Nat.card k : ℂ) ^ 1 * t)⁻¹) (P i)) ≠ 0 →
          (∏ i ∈ (Finset.range (2 * 1 + 1)).filter Odd,
                aeval (((Nat.card k : ℂ) ^ 1 * t)⁻¹) (P i)) /
              (∏ i ∈ (Finset.range (2 * 1 + 1)).filter Even,
                aeval (((Nat.card k : ℂ) ^ 1 * t)⁻¹) (P i)) =
            ε * (((Nat.card k : ℝ) ^ ((1 : ℝ) *
                ((∑ i ∈ Finset.range (2 * 1 + 1), (-1 : ℤ) ^ i * ((P i).natDegree : ℤ) : ℤ) : ℝ)
                  / 2) : ℝ) : ℂ) *
              t ^ (∑ i ∈ Finset.range (2 * 1 + 1), (-1 : ℤ) ^ i * ((P i).natDegree : ℤ)) *
              ((∏ i ∈ (Finset.range (2 * 1 + 1)).filter Odd, aeval t (P i)) /
                (∏ i ∈ (Finset.range (2 * 1 + 1)).filter Even, aeval t (P i)))) ∧
      (∀ i, 1 ≤ i → i ≤ 2 * 1 - 1 →
        α (2 * 1 - i) = (α i).map fun a => (Nat.card k : ℂ) ^ 1 / a) ∧
      (∀ i, 1 ≤ i → i ≤ 2 * 1 - 1 → ∀ a ∈ α i,
        ‖a‖ = (Nat.card k : ℝ) ^ ((i : ℝ) / 2)) := by p2m_exact_reverting @P2MW.S_RH_P2M_WeilConjectures_weil_conjectures_curves.solution

end RH.P2M
