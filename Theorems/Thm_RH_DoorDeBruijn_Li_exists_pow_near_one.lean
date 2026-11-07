-- GENERATED statement from intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean@3a1e6d34 (whole file; commit 3a1e6d34, the Keiper-Li door: RH iff bounds on the Li coefficients) :: RH.Plans.DoorDeBruijn.Li.exists_pow_near_one
-- (intake copy intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean; laid out at the pin as module Plans.Nov03.DoorDeBruijn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorDeBruijn_Li_exists_pow_near_one
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DoorDeBruijn.Li

section
open Complex Finset Filter Topology

/-- For finitely many unit complex numbers there are arbitrarily large $n$ with every $u_i^n$ within $\varepsilon$ of 1. Proof path: riemannHypothesis_of_li_subexp_lower (a subexponential lower bound on the Li coefficients implies RH) — simultaneous Dirichlet approximation by pigeonhole: unit-modulus numbers u_i have a common n with u_i^n close to 1. -/
@[blueprint "thm:rh-doordebruijn-li-exists-pow-near-one"]
theorem exists_pow_near_one {ι : Type*} (S : Finset ι) (u : ι → ℂ) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∀ i ∈ S, ‖u i ^ n - 1‖ < ε := by p2m_exact_reverting @P2MW.S_RH_DoorDeBruijn_Li_exists_pow_near_one.solution

end

end RH.DoorDeBruijn.Li
