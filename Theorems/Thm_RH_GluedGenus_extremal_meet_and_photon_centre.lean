-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/MyersPerry.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: MyersPerry) :: RH.GluedGenus.extremal_meet_and_photon_centre
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/MyersPerry.lean; laid out at the pin as module Plans.Dec12.MyersPerry = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_extremal_meet_and_photon_centre
import Definitions.Def_U64_KerrOrbits
import Definitions.Def_U64_Ladder
import Definitions.Def_U64_MyersPerry
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic

namespace RH.GluedGenus

section
open Finset

/-- **The extremal touch beside the photon's centre.** For every mass `M`: at the extremal spin `a = M²` the Kerr horizon
and the photon orbit meet at `M` (`YangMills.KerrOrbits.extremal_meet`, applied); and for `n ≥ 1`, `p = s²`, `s ≠ 0`, the
genus photon `[2n−1] ⊕ [1]` centred at `rotationPlanes (2n)` has eigenvalue `1 + ⋯ + p^{2n−2} + p^{rotationPlanes (2n)}`
(`photon_centre_rotationPlanes`). The Lean states the two side by side; reading the photon as the extremal hole is an
interpretation, not a theorem. On the proof path it is the door that puts the record's extremal touch and the genus's
photon centre in one statement. -/
@[blueprint "thm:rh-gluedgenus-extremal-meet-and-photon-centre"]
theorem extremal_meet_and_photon_centre (M : ℝ) (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : s ≠ 0) :
    (YangMills.KerrOrbits.kerrHorizon M (M ^ 2) M = 0 ∧ YangMills.KerrOrbits.PhotonOrbit M (M ^ 2) M) ∧
    (s ^ 2) ^ rotationPlanes (2 * n) * (ladder (2 * n - 1) s + ladder 1 s) =
      ∑ j ∈ range (2 * n - 1), (s ^ 2) ^ j + (s ^ 2) ^ rotationPlanes (2 * n) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_extremal_meet_and_photon_centre.solution

end

end RH.GluedGenus
