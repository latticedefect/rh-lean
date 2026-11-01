-- GENERATED statement from intake/raw/plans_2026-11-01/connect_flt/Connect167.lean@ccc75e8 (lines 32-38 and 199-534: Parts A and B; lines 1-198 are flt167/Brandt167Isogeny.lean verbatim, imported as the module Plans.Nov01.Brandt167Isogeny instead of pasted) :: RH.Thesis.FLT167.veluQuotient2_j_count_unconditional
-- (intake copy intake/raw/plans_2026-11-01/connect_flt/Connect167.lean; laid out at the pin as module Plans.Nov01.Connect167 = config preamble + lines 32-38, 199-534 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_FLT167_veluQuotient2_j_count_unconditional
import Definitions.Def_RH_Thesis_FLT167
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.ZMod.Defs
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
import Vendor.FLT.Definitions.Def_WeierstrassCurve_Velu
import Vendor.FLT.Definitions.Def_WeierstrassCurve_VeluOrderTwo

namespace RH.Thesis.FLT167

section
open Polynomial ModularCurve Finset
open RH.Thesis.Ramanujan167

/-- **`veluQuotient2_j_count`, unconditional at every vertex.** For each supersingular vertex `i` there is an explicit
elliptic curve `W` over `𝔽₁₆₇[i]` with `j(W) = ssJ i` and three explicit 2-torsion points `P` with all of FLT's
hypotheses (`veluGy = 0`, `Δ(W/⟨P l⟩) ≠ 0`, injectivity) discharged, and the number of Vélu quotients `W/⟨P l⟩` with
`j = ssJ j` is `brandt167 i j`. -/
@[blueprint "thm:thesis-flt167-veluquotient2-j-count-unconditional"]
theorem veluQuotient2_j_count_unconditional (i j : Fin 15) :
    ∃ (W : WeierstrassCurve F167) (_ : W.IsElliptic) (P : Fin 3 → F167 × F167),
      W.j = ssJ i ∧ Function.Injective P ∧ (∀ l, W.toAffine.Equation (P l).1 (P l).2) ∧
      (∀ l, W.veluGy (P l).1 (P l).2 = 0) ∧
      (∃ hΔ : ∀ l, (W.veluQuotient2 (P l).1 (P l).2).Δ ≠ 0,
        ((univ.filter fun l => @WeierstrassCurve.j F167 _ (W.veluQuotient2 (P l).1 (P l).2)
          ⟨isUnit_iff_ne_zero.mpr (hΔ l)⟩ = ssJ j).card : ℤ) = brandt167 i j) := by p2m_exact_reverting @P2MW.S_RH_Thesis_FLT167_veluQuotient2_j_count_unconditional.solution

end

end RH.Thesis.FLT167
