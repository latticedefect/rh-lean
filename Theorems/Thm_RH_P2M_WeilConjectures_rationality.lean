-- GENERATED statement from Prove2me 315db308-e768-4c19-9e77-a98e5b7024f3 (accepted submission d57eb252-3621-4127-8185-918346915302, Idealson; statement by Lucas) :: WeilConjectures.rationality
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/WeilConjectures/Theorems/Thm_WeilConjectures_rationality.lean; its proof is the vendored theorem WeilConjectures.rationality of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.WeilConjectures.rationality.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_WeilConjectures_rationality
import Mathlib
import Vendor.P2M.Definitions.Def_WeilConjectures_projectiveSpace
import Vendor.P2M.Definitions.Def_WeilConjectures_zetaFunction

open AlgebraicGeometry CategoryTheory Polynomial

open WeilConjectures

namespace RH.P2M

@[blueprint "thm:rh-p2m-weilconjectures-rationality"]
theorem WeilConjectures.rationality (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p]
    (n : ℕ) (X : Scheme.{0}) (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension n f] [GeometricallyIrreducible f]
    (hproj : IsProjectiveOver k f) :
    ∃ P Q : ℚ[X], Q ≠ 0 ∧ zetaFunction p f * (Q : PowerSeries ℚ) = (P : PowerSeries ℚ) := by p2m_exact_reverting @P2MW.S_RH_P2M_WeilConjectures_rationality.solution

end RH.P2M
