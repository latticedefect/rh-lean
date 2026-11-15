-- GENERATED statement from intake/raw/plans_2026-11-12/weil_criterion_k/ChiZeroFamily.lean@3b734e16 (whole file; commit 3b734e16, plans 2026-11-12/weil criterion k: ChiZeroFamily) :: RH.WCK.lZero_re_pos
-- (intake copy intake/raw/plans_2026-11-12/weil_criterion_k/ChiZeroFamily.lean; laid out at the pin as module Plans.Nov12.ChiZeroFamily = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WCK_lZero_re_pos
import Definitions.Def_U63_DedekindGaussian
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.DirichletContinuation

namespace RH.WCK

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian

/-- Every zero of `Λ(·, χ₋₄)` has `Re ρ > 0`: the functional equation `Λ(χ, 1 − s) = 4^{s−½} ε Λ(χ⁻¹, s)` moves it to
`Re ≥ 1`, where `Λ(χ⁻¹, ·)` does not vanish (`ε ≠ 0` read off the same equation at `s = −1`). Proof path: the strip
property of `ChiZeroFamily`. -/
@[blueprint "thm:rh-wck-lzero-re-pos"]
theorem lZero_re_pos {u : ℂ} (hu : DirichletCharacter.completedLFunction chiC u = 0) : 0 < u.re := by p2m_exact_reverting @P2MW.S_RH_WCK_lZero_re_pos.solution

end

end RH.WCK
