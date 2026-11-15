-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Bounds) :: RH.DoorH3.levyCos_ge
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean; laid out at the pin as module Plans.Nov12.Bounds = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_levyCos_ge
import Definitions.Def_U63_Bounds
import Definitions.Def_U63_LevelTwoForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.DoorH3

noncomputable section
open MeasureTheory Real

/-- **The Lévy entries are at least `Cin(πk) + R_k`.** For `k ≠ 0` and `L = log 2`,
`Cin(π|k|) + L/2 − L²/48 − L³/48 − (1/24 − (1/24 + L/8)(−1)^k) L²/(π²k²) ≤ W_k`. -/
@[blueprint "thm:rh-doorh3-levycos-ge"]
lemma levyCos_ge {k : ℤ} (hk : k ≠ 0) :
    Cin (π * |(k : ℝ)|) + (Real.log 2 / 2 - Real.log 2 ^ 2 / 48 - Real.log 2 ^ 3 / 48
      - (1 / 24 - (1 / 24 + Real.log 2 / 8) * (-1 : ℝ) ^ k) / (π * k / Real.log 2) ^ 2)
      ≤ levyCos (Real.log 2) k := by p2m_exact_reverting @P2MW.S_RH_DoorH3_levyCos_ge.solution

end

end RH.DoorH3
