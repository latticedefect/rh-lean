-- GENERATED statement from intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean@3a1e6d34 (whole file; commit 3a1e6d34, the Keiper-Li door: RH iff bounds on the Li coefficients) :: RH.Plans.DoorDeBruijn.LiXi.riemannHypothesis_of_li_subexp_lower
-- (intake copy intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean; laid out at the pin as module Plans.Nov03.DoorDeBruijn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorDeBruijn_LiXi_riemannHypothesis_of_li_subexp_lower
import Definitions.Def_RH_Jensen_DoorDeBruijn
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DoorDeBruijn.LiXi

section
open Complex Finset Filter Topology
open RH.Thesis RH.Thesis.Xi

/-- If for every `b > 1` there is `C` with `-C * b^n <= liCoeff n` for all `n`, then Mathlib's `RiemannHypothesis` holds. Proof path: NEW-door Li: riemannHypothesis_of_li_subexp_lower [hyp: ∀ b>1, ∃ C, ∀ n, -C·b^n ≤ liCoeff n] → RiemannHypothesis; not in ROUTES — DOOR: ∀b>1 ∃C ∀n, -C b^n ≤ λ_n ⇒ Mathlib RiemannHypothesis -/
@[blueprint "thm:rh-doordebruijn-lixi-riemannhypothesis-of-li-subexp-lower"]
theorem riemannHypothesis_of_li_subexp_lower
    (hC : ∀ b : ℝ, 1 < b → ∃ C : ℝ, ∀ n : ℕ, -C * b ^ n ≤ liCoeff n) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_DoorDeBruijn_LiXi_riemannHypothesis_of_li_subexp_lower.solution

end

end RH.DoorDeBruijn.LiXi
