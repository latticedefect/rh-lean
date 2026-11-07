-- GENERATED statement from intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean@3a1e6d34 (whole file; commit 3a1e6d34, the Keiper-Li door: RH iff bounds on the Li coefficients) :: RH.Plans.DoorDeBruijn.Li.ZeroData.finite_norm_w_ge
-- (intake copy intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean; laid out at the pin as module Plans.Nov03.DoorDeBruijn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorDeBruijn_Li_ZeroData_finite_norm_w_ge
import Definitions.Def_RH_Jensen_DoorDeBruijn
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DoorDeBruijn.Li.ZeroData

section
open Complex Finset Filter Topology
variable {ι : Type*} (D : ZeroData ι)

/-- For `1 < s`, only finitely many indices `i` of the zero data `D` have `s <= ‖wOf (D.rho i)‖`. Proof path: NEW-door Li: riemannHypothesis_of_li_subexp_lower [hyp: ∀ b>1, ∃ C, ∀ n, -C·b^n ≤ liCoeff n] → RiemannHypothesis; not in ROUTES — finitely many zeros with |w|≥s>1 -/
@[blueprint "thm:rh-doordebruijn-li-zerodata-finite-norm-w-ge"]
theorem finite_norm_w_ge {s : ℝ} (hs : 1 < s) : {i | s ≤ ‖wOf (D.ρ i)‖}.Finite := by p2m_exact_reverting @P2MW.S_RH_DoorDeBruijn_Li_ZeroData_finite_norm_w_ge.solution

end

end RH.DoorDeBruijn.Li.ZeroData
