-- GENERATED statement from intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean@3a1e6d34 (whole file; commit 3a1e6d34, the Keiper-Li door: RH iff bounds on the Li coefficients) :: RH.Plans.DoorDeBruijn.LiXi.thesisRH_iff_li_subexp_lower
-- (intake copy intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean; laid out at the pin as module Plans.Nov03.DoorDeBruijn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorDeBruijn_LiXi_thesisRH_iff_li_subexp_lower
import Definitions.Def_RH_Jensen_DoorDeBruijn
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DoorDeBruijn.LiXi

section
open Complex Finset Filter Topology
open RH.Thesis RH.Thesis.Xi

/-- RH is equivalent to the Li coefficients satisfying $\lambda_n\ge -C_bb^n$ for every $b>1$. Proof path: NEW-door Li: riemannHypothesis_of_li_subexp_lower [hyp: ∀ b>1, ∃ C, ∀ n, -C·b^n ≤ liCoeff n] → RiemannHypothesis; not in ROUTES — EQUIVALENCE: RH.Thesis.RiemannHypothesis ↔ ∀b>1 ∃C ∀n, -C b^n ≤ λ_n -/
@[blueprint "thm:rh-doordebruijn-lixi-thesisrh-iff-li-subexp-lower"]
theorem thesisRH_iff_li_subexp_lower :
    RH.Thesis.RiemannHypothesis ↔ ∀ b : ℝ, 1 < b → ∃ C : ℝ, ∀ n : ℕ, -C * b ^ n ≤ liCoeff n := by p2m_exact_reverting @P2MW.S_RH_DoorDeBruijn_LiXi_thesisRH_iff_li_subexp_lower.solution

end

end RH.DoorDeBruijn.LiXi
