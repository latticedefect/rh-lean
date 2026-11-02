-- GENERATED statement from intake/raw/plans_2026-11-02/band_hM/BandHM.lean@7231fb1f (whole file; commit 7231fb1f, the band base hM reduction) :: RH.BandHM.combMass_x0
-- (intake copy intake/raw/plans_2026-11-02/band_hM/BandHM.lean; laid out at the pin as module Plans.Nov02.BandHM = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit28 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BandHM_combMass_x0
import Definitions.Def_RH_BandHM
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.BandHM

section
open MeasureTheory
open RH.Thesis

/-- the comb mass is `Λ(2)·2^{-1/2} = log 2 / √2`. -/
@[blueprint "thm:rh-bandhm-combmass-x0"]
theorem combMass_x0 : combMass x₀ = Real.log 2 / Real.sqrt 2 := by p2m_exact_reverting @P2MW.S_RH_BandHM_combMass_x0.solution

end

end RH.BandHM
