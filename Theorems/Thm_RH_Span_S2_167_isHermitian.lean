-- GENERATED statement from intake/raw/plans_2026-11-01/span/Span.lean@84795f27 (whole file; commit 84795f27, scaffold_Tm167 and free_representation_iff) :: RH.Span.S2_167_isHermitian
-- (intake copy intake/raw/plans_2026-11-01/span/Span.lean; laid out at the pin as module Plans.Nov01.Span = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Span_S2_167_isHermitian
import Definitions.Def_RH_DoorsMisc_Span
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Span

section
open Matrix Filter Topology
open RH.Thesis

/-- `S2_167` is Hermitian. -/
@[blueprint "thm:rh-span-s2-167-ishermitian"]
theorem S2_167_isHermitian : S2_167.IsHermitian := by p2m_exact_reverting @P2MW.S_RH_Span_S2_167_isHermitian.solution

end

end RH.Span
