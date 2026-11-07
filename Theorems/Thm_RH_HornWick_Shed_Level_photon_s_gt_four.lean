-- GENERATED statement from intake/raw/plans_2026-11-03/horn_v2/HornWick.lean@348a7cff (whole file; commit 348a7cff, the jitterbug / photon-shedding / Brandt-level route: rh_of_shedIsWeil, rh_of_door (kept whole; Part A, a copy of ArchSplit, stays as unnoded helpers)) :: RH.Plans.HornWick.Shed.Level.photon_s_gt_four
-- (intake copy intake/raw/plans_2026-11-03/horn_v2/HornWick.lean; laid out at the pin as module Plans.Nov03.HornWick = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HornWick_Shed_Level_photon_s_gt_four
import Definitions.Def_RH_Triangle_HornWick
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.HornWick.Shed.Level

section
open scoped Real
open Matrix
variable (L : Level)

/-- For a level, 4 < μ²/ℓ. Proof path: rh_of_cascadeBridge (a cascade bridge implies RH; ShedIsWeil is its weaker existential form) — photon shedding on a Brandt-type level: only the photon is hyperbolic, odd vectors vanish at fixed vertices, and the shed Hodge form is nonpositive. -/
@[blueprint "thm:rh-hornwick-shed-level-photon-s-gt-four"]
theorem photon_s_gt_four : 4 < L.μ ^ 2 / (L.ℓ : ℝ) := by p2m_exact_reverting @P2MW.S_RH_HornWick_Shed_Level_photon_s_gt_four.solution

end

end RH.HornWick.Shed.Level
