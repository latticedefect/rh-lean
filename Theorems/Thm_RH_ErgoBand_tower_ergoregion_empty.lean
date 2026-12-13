-- GENERATED statement from intake/raw/plans_2026-11-22/hecke_touch/ErgoBand.lean@f555487d8 (whole file; commit f555487d8, plans 2026-11-22/hecke touch: ErgoBand) :: RH.ErgoBand.tower_ergoregion_empty
-- (intake copy intake/raw/plans_2026-11-22/hecke_touch/ErgoBand.lean; laid out at the pin as module Plans.Nov22.ErgoBand = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ErgoBand_tower_ergoregion_empty
import Definitions.Def_U64_LatticeClasses
import Definitions.Def_U64_TowerDoors
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.ErgoBand

section
open YangMills RH.TouchStep RH.TowerDoors
variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **The tower's ergoregion is empty on every layer**: every eigenvalue of every page of a tower at `q` is `q + 1` or has
`|λ| ≤ 2√q`. -/
@[blueprint "thm:rh-ergoband-tower-ergoregion-empty"]
theorem tower_ergoregion_empty {q : ℕ} (T : Tower q) (n : ℕ) (v : T.ι n → ℝ) (lam : ℝ)
    (hv : ∀ i, ∑ j, ((T.page n).count i j : ℝ) * v j = lam * v i) (hne : v ≠ 0) :
    lam = (q : ℝ) + 1 ∨ |lam| ≤ 2 * Real.sqrt q := by p2m_exact_reverting @P2MW.S_RH_ErgoBand_tower_ergoregion_empty.solution

end

end RH.ErgoBand
