-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/Andreief.lean@01dd1d1 (whole file, lines 1-201: the closing #print axioms lines left out; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/Andreief.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.Andreief.andreief_finite
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/Andreief.lean; laid out at the pin as module Plans.Nov01.Andreief = config preamble + lines 1-201 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Andreief_andreief_finite
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.Andreief

section
open MeasureTheory Finset Equiv
variable {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] {n : ℕ}

/-- **Andréief's identity, finite weighted form**, over any commutative ring. -/
@[blueprint "thm:thesis-andreief-andreief-finite"]
theorem andreief_finite (c : κ → R) (f g : Fin n → κ → R) :
    (n.factorial : R) * (Matrix.of fun i j => ∑ k, c k * f i k * g j k).det =
      ∑ x : Fin n → κ, (∏ i, c (x i)) *
        (Matrix.of fun i j => f i (x j)).det * (Matrix.of fun i j => g i (x j)).det := by p2m_exact_reverting @P2MW.S_RH_Thesis_Andreief_andreief_finite.solution

end

end RH.Thesis.Andreief
