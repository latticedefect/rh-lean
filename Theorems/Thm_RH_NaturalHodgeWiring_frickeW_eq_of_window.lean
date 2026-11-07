-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean@75b0533e (whole file; commit 75b0533e, the natural Hodge route wired: Hodge hypothesis on a Brandt level, window realisation tower to NaturalHodgeRealisation, fibre maps, the open input and its composition with rh_of_natural) :: RH.NaturalHodgeWiring.frickeW_eq_of_window
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean; laid out at the pin as module Plans.Nov07.NaturalHodgeWiring = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit44 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodgeWiring_frickeW_eq_of_window
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.NaturalHodgeWiring

section
open Matrix
open RH.Thesis RH.NaturalHodge

/-- A window is fixed by the Fricke reflection of the log chart. Proof path: the natural Hodge route; turns the Fricke-fixedness of `v x g` into the `F_U` field of the natural Hodge level. -/
@[blueprint "thm:rh-naturalhodgewiring-frickew-eq-of-window"]
lemma frickeW_eq_of_window (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) : frickeW g = g := by p2m_exact_reverting @P2MW.S_RH_NaturalHodgeWiring_frickeW_eq_of_window.solution

end

end RH.NaturalHodgeWiring
