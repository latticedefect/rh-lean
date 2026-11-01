-- GENERATED statement from intake/raw/plans_2026-11-01/connect_flt/Connect167.lean@ccc75e8 (lines 32-38 and 199-534: Parts A and B; lines 1-198 are flt167/Brandt167Isogeny.lean verbatim, imported as the module Plans.Nov01.Brandt167Isogeny instead of pasted) :: RH.Thesis.FLT167.brandt167_frob_invariant
-- (intake copy intake/raw/plans_2026-11-01/connect_flt/Connect167.lean; laid out at the pin as module Plans.Nov01.Connect167 = config preamble + lines 32-38, 199-534 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_FLT167_brandt167_frob_invariant
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Logic.Equiv.Defs
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials

namespace RH.Thesis.FLT167

section
open Polynomial ModularCurve Finset
open RH.Thesis.Ramanujan167

/-- **Frobenius is a symmetry of `B₂(167)`**, proved from `Φ₂`'s Galois-equivariance (not by computing `frob167_comm`). -/
@[blueprint "thm:thesis-flt167-brandt167-frob-invariant"]
theorem brandt167_frob_invariant (i j : Fin 15) : brandt167 (frob167 i) (frob167 j) = brandt167 i j := by p2m_exact_reverting @P2MW.S_RH_Thesis_FLT167_brandt167_frob_invariant.solution

end

end RH.Thesis.FLT167
