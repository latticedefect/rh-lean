-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/BrandtGolden.lean@3fa75e06 (whole file; commit 3fa75e06, Brandt-golden link) :: RH.Connect.BrandtGolden.brandt_on_golden
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/BrandtGolden.lean; laid out at the pin as module Plans.Nov01.BrandtGolden = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_BrandtGolden_brandt_on_golden
import Definitions.Def_RH_Lattice_BrandtGolden
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.BrandtGolden

section
open Matrix

/-- The Brandt matrix sends gold1 to -gold2 and gold2 to -gold1-gold2. -/
@[blueprint "thm:rh-connect-brandtgolden-brandt-on-golden"]
theorem brandt_on_golden : brandt167 *ᵥ gold1 = -gold2 ∧ brandt167 *ᵥ gold2 = -gold1 - gold2 := by p2m_exact_reverting @P2MW.S_RH_Connect_BrandtGolden_brandt_on_golden.solution

end

end RH.Connect.BrandtGolden
