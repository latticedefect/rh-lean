-- GENERATED statement from intake/raw/plans_2026-11-01/ricci_brandt/Ricci167.lean@ccc75e8 (whole file; imports the sealed unit-23 vendored module Vendor.Nov01.Ramanujan167 as it is) :: RicciBrandt167.ricci_fixed_space_167
-- (intake copy intake/raw/plans_2026-11-01/ricci_brandt/Ricci167.lean; laid out at the pin as module Plans.Nov01.RicciBrandt.Ricci167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_RicciBrandt167_ricci_fixed_space_167
import Definitions.Def_RH_Thesis_RicciBrandt167
import Definitions.Def_RH_Thesis_RicciPhotonProjection
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.RicciBrandt167

section
open Matrix RH.Thesis.Ramanujan167

open RH.Thesis.RicciPhotonProjection in
/-- **WIRE (a). The Ricci fixed space at level 167 is exactly the photon line**, by the thesis'
`normalizedLaplacian_kernel_eq_photon` with its explicit cusp-Ramanujan hypothesis discharged by
`brandt167_ramanujan_vendored` (via the spectral theorem, `QuadBound`). `normalizedLaplacian A167 2 = 3 I - A167`
is the Eichler-symmetrized `3 - B`, the unit photon is `√mass / √83`. -/
@[blueprint "thm:thesis-riccibrandt167-ricci-fixed-space-167"]
theorem ricci_fixed_space_167 (w : Fin 15 → ℝ) :
    normalizedLaplacian A167 2 *ᵥ w = 0 ↔ photonProjector (unitPhoton m167) *ᵥ w = w := by p2m_exact_reverting @P2MW.S_RH_Thesis_RicciBrandt167_ricci_fixed_space_167.solution

end

end RH.Thesis.RicciBrandt167
