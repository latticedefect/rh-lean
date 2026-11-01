-- GENERATED statement from intake/raw/plans_2026-11-01/flt167/Brandt167Isogeny.lean@864e3fa (whole file; namespace RH.Thesis.FLT167; brandt167 = the frozen RH.Thesis.Ramanujan167.brandt167 by the recorded source patches) :: RH.Thesis.FLT167.veluQuotient2_j_count
-- (intake copy intake/raw/plans_2026-11-01/flt167/Brandt167Isogeny.lean; laid out at the pin as module Plans.Nov01.Brandt167Isogeny = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_FLT167_veluQuotient2_j_count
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
import Mathlib.Data.Fintype.Card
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

/-- **The 2-isogenies of a supersingular curve mod 167 are counted by `B₂(167)`.** Let `W` be an elliptic curve over
`𝔽₁₆₇[i]` with `j(W) = ssJ i`, and `P` its three (distinct) points of order 2. Then for each `j`, the number of
Vélu quotients `W/⟨P l⟩` (FLT's `veluQuotient2`) with `j`-invariant `ssJ j` is `brandt167 i j`. -/
@[blueprint "thm:thesis-flt167-veluquotient2-j-count"]
theorem veluQuotient2_j_count (i : Fin 15) (W : WeierstrassCurve F167) [W.IsElliptic]
    (hj : W.j = ssJ i) {ι : Type*} [Fintype ι] (hι : Fintype.card ι = 3) (P : ι → F167 × F167)
    (hP : Function.Injective P) (hPeq : ∀ l, W.toAffine.Equation (P l).1 (P l).2)
    (hPgy : ∀ l, W.veluGy (P l).1 (P l).2 = 0)
    (hΔ : ∀ l, (W.veluQuotient2 (P l).1 (P l).2).Δ ≠ 0) (j : Fin 15) :
    ((univ.filter fun l => @WeierstrassCurve.j F167 _ (W.veluQuotient2 (P l).1 (P l).2)
        ⟨isUnit_iff_ne_zero.mpr (hΔ l)⟩ = ssJ j).card : ℤ) = brandt167 i j := by p2m_exact_reverting @P2MW.S_RH_Thesis_FLT167_veluQuotient2_j_count.solution

end

end RH.Thesis.FLT167
