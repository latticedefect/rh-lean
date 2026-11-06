-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/PrimonStages.lean@3fa75e06 (whole file; commit 3fa75e06, rh_of_primon_stages) :: RH.ConnectRuelle.primeFugacity_eq_wFug
-- (intake copy intake/raw/plans_2026-11-01/ruelle/PrimonStages.lean; laid out at the pin as module Plans.Nov01.Ruelle.PrimonStages = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_primeFugacity_eq_wFug
import Definitions.Def_RH_LeeYangDoors_LeeYangFamily
import Definitions.Def_RH_LeeYangDoors_PrimonFerromagnet
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnectRuelle

noncomputable section
open Complex Filter Topology RH.ConnectRuelle RH.Ruelle.PrimonFerromagnet

/-- For positive `p i`, the prime fugacities `p i ^ (1/2 - s)` equal `wFug 1 (log p) (I * (s - 1/2))`. -/
@[blueprint "thm:rh-connectruelle-primefugacity-eq-wfug"]
theorem primeFugacity_eq_wFug {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (s : ℂ) :
    primeFugacity p s = wFug 1 (fun i => Real.log (p i)) (I * (s - 1 / 2)) := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_primeFugacity_eq_wFug.solution

end

end RH.ConnectRuelle
