-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: KerrOrbits) :: YangMills.KerrOrbits.orbit_param
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean; laid out at the pin as module Plans.Nov17.KerrOrbits = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_KerrOrbits_orbit_param
import Definitions.Def_U64_KerrOrbits
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration YangMills.EvenOddTrace

/-- **The two angles of the hole of two eigenvalues**: with `x = g e^τ`, `y = g e^{−τ}`, a real angle `φ` with
`cos² 3φ · cosh² τ = 1` gives a photon orbit at `r = 4M cos² φ`. -/
@[blueprint "thm:yangmills-kerrorbits-orbit-param"]
theorem orbit_param {g : ℝ} (hg : 0 < g) (τ φ : ℝ) (h : Real.cos (3 * φ) ^ 2 * Real.cosh τ ^ 2 = 1) :
    PhotonOrbit (mass (g * Real.exp τ) (g * Real.exp (-τ))) (spinSq (g * Real.exp τ) (g * Real.exp (-τ)))
      (4 * mass (g * Real.exp τ) (g * Real.exp (-τ)) * Real.cos φ ^ 2) := by p2m_exact_reverting @P2MW.S_YangMills_KerrOrbits_orbit_param.solution

end

end YangMills.KerrOrbits
