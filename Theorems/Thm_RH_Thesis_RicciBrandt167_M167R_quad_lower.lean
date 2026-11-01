-- GENERATED statement from intake/raw/plans_2026-11-01/ricci_brandt/Ricci167.lean@ccc75e8 (whole file; imports the sealed unit-23 vendored module Vendor.Nov01.Ramanujan167 as it is) :: RicciBrandt167.M167R_quad_lower
-- (intake copy intake/raw/plans_2026-11-01/ricci_brandt/Ricci167.lean; laid out at the pin as module Plans.Nov01.RicciBrandt.Ricci167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_RicciBrandt167_M167R_quad_lower
import Definitions.Def_RH_Thesis_DelignePSD167
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.RicciBrandt167

section
open Matrix RH.Thesis.Ramanujan167
open RH.Thesis.DelignePSD167

/-- **The spectral gap of the RicciClip operator `H = (3I - B) D`**, on the Euclidean complement of its kernel
(the photon `1/w = mass/6`, i.e. `Σ massᵢ xᵢ = 0`): `x ⬝ H x ≥ (3 - 2√2) (x ⬝ x)`. -/
@[blueprint "thm:thesis-riccibrandt167-m167r-quad-lower"]
theorem M167R_quad_lower (x : Fin 15 → ℝ) (hx : (fun i => (mass167 i : ℝ)) ⬝ᵥ x = 0) :
    (3 - 2 * Real.sqrt 2) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M167R *ᵥ x) := by p2m_exact_reverting @P2MW.S_RH_Thesis_RicciBrandt167_M167R_quad_lower.solution

end

end RH.Thesis.RicciBrandt167
