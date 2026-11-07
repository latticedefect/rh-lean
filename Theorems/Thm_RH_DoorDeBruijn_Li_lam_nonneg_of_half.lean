-- GENERATED statement from intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean@3a1e6d34 (whole file; commit 3a1e6d34, the Keiper-Li door: RH iff bounds on the Li coefficients) :: RH.Plans.DoorDeBruijn.Li.lam_nonneg_of_half
-- (intake copy intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean; laid out at the pin as module Plans.Nov03.DoorDeBruijn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorDeBruijn_Li_lam_nonneg_of_half
import Definitions.Def_RH_Jensen_DoorDeBruijn
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DoorDeBruijn.Li

section
open Complex Finset Filter Topology

/-- If every zero has real part 1/2, all Li coefficients of the zero data are nonnegative. Proof path: NEW-door Li: riemannHypothesis_of_li_subexp_lower [hyp: ∀ b>1, ∃ C, ∀ n, -C·b^n ≤ liCoeff n] → RiemannHypothesis; not in ROUTES — abstract: all Re ρ=½ ⇒ λ_n ≥ 0 (easy direction) -/
@[blueprint "thm:rh-doordebruijn-li-lam-nonneg-of-half"]
theorem lam_nonneg_of_half {ι : Type*} (D : ZeroData ι) (h : ∀ i, (D.ρ i).re = 1 / 2) (n : ℕ) :
    0 ≤ D.lam n := by p2m_exact_reverting @P2MW.S_RH_DoorDeBruijn_Li_lam_nonneg_of_half.solution

end

end RH.DoorDeBruijn.Li
