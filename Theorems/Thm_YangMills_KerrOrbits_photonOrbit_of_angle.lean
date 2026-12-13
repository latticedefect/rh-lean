-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: KerrOrbits) :: YangMills.KerrOrbits.photonOrbit_of_angle
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean; laid out at the pin as module Plans.Nov17.KerrOrbits = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_KerrOrbits_photonOrbit_of_angle
import Definitions.Def_U64_KerrOrbits
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration YangMills.EvenOddTrace

/-- **The orbit solves the cubic at a real angle**: if `cos² 3φ = a²/M²` then `r = 4M cos² φ` is a photon
orbit. -/
@[blueprint "thm:yangmills-kerrorbits-photonorbit-of-angle"]
theorem photonOrbit_of_angle {M aSq φ : ℝ} (hM : M ≠ 0) (h : Real.cos (3 * φ) ^ 2 = aSq / M ^ 2) :
    PhotonOrbit M aSq (4 * M * Real.cos φ ^ 2) := by p2m_exact_reverting @P2MW.S_YangMills_KerrOrbits_photonOrbit_of_angle.solution

end

end YangMills.KerrOrbits
