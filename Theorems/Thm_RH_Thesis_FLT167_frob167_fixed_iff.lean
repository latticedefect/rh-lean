-- GENERATED statement from intake/raw/plans_2026-11-01/connect_flt/Connect167.lean@ccc75e8 (lines 32-38 and 199-534: Parts A and B; lines 1-198 are flt167/Brandt167Isogeny.lean verbatim, imported as the module Plans.Nov01.Brandt167Isogeny instead of pasted) :: RH.Thesis.FLT167.frob167_fixed_iff
-- (intake copy intake/raw/plans_2026-11-01/connect_flt/Connect167.lean; laid out at the pin as module Plans.Nov01.Connect167 = config preamble + lines 32-38, 199-534 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_FLT167_frob167_fixed_iff
import Definitions.Def_RH_Thesis_FLT167
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Equiv.Defs
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials

namespace RH.Thesis.FLT167

section
open Polynomial ModularCurve Finset
open RH.Thesis.Ramanujan167

/-- **The flip-fixed rows are the `j ∈ 𝔽₁₆₇`**: `Frob (e_r) = e_r` iff `ssJ r` has zero `i`-part iff `r ∉ {4,6,7,8}`. -/
@[blueprint "thm:thesis-flt167-frob167-fixed-iff"]
theorem frob167_fixed_iff (r : Fin 15) : frob167 r = r ↔ (ssJ r).im = 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_FLT167_frob167_fixed_iff.solution

end

end RH.Thesis.FLT167
