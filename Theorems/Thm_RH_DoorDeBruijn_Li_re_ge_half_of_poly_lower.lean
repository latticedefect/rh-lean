-- GENERATED statement from intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean@3a1e6d34 (whole file; commit 3a1e6d34, the Keiper-Li door: RH iff bounds on the Li coefficients) :: RH.Plans.DoorDeBruijn.Li.re_ge_half_of_poly_lower
-- (intake copy intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean; laid out at the pin as module Plans.Nov03.DoorDeBruijn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorDeBruijn_Li_re_ge_half_of_poly_lower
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

/-- If the Li coefficients of zero data satisfy a polynomial lower bound $\lambda_n\ge -C(n+1)^K$, then every zero has real part at least 1/2. Proof path: NEW-door Li: riemannHypothesis_of_li_subexp_lower [hyp: ∀ b>1, ∃ C, ∀ n, -C·b^n ≤ liCoeff n] → RiemannHypothesis; not in ROUTES — abstract: poly lower bound on λ_n ⇒ all Re ρ ≥ ½ -/
@[blueprint "thm:rh-doordebruijn-li-re-ge-half-of-poly-lower"]
theorem re_ge_half_of_poly_lower {ι : Type*} (D : ZeroData ι)
    (hC : ∃ (C : ℝ) (K : ℕ), ∀ n : ℕ, -C * ((n : ℝ) + 1) ^ K ≤ D.lam n) :
    ∀ i, 1 / 2 ≤ (D.ρ i).re := by p2m_exact_reverting @P2MW.S_RH_DoorDeBruijn_Li_re_ge_half_of_poly_lower.solution

end

end RH.DoorDeBruijn.Li
