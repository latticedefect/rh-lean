-- GENERATED statement from intake/raw/plans_2026-11-22/hecke_touch/HeckeTouch.lean@7bb6abe26 (whole file; commit 7bb6abe26, plans 2026-11-22/hecke touch: HeckeTouch) :: RH.HeckeTouch.cusp_abs_le
-- (intake copy intake/raw/plans_2026-11-22/hecke_touch/HeckeTouch.lean; laid out at the pin as module Plans.Nov22.HeckeTouch = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HeckeTouch_cusp_abs_le
import Definitions.Def_U64_LatticeClasses
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.HeckeTouch

section
open YangMills RH.TouchStep
variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **A photon-free Hecke value is at most `2√q`.** -/
@[blueprint "thm:rh-hecketouch-cusp-abs-le"]
theorem cusp_abs_le (hram : F.Ramanujan) (v : ι → ℝ) (lam : ℝ)
    (hv : ∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, F.mass i * v i = 0) (hne : v ≠ 0) :
    |lam| ≤ 2 * Real.sqrt F.q := by p2m_exact_reverting @P2MW.S_RH_HeckeTouch_cusp_abs_le.solution

end

end RH.HeckeTouch
