-- GENERATED statement from intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean@3a1e6d34 (whole file; commit 3a1e6d34, the Keiper-Li door: RH iff bounds on the Li coefficients) :: RH.Plans.DoorDeBruijn.Li.lam_upper_of_near
-- (intake copy intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean; laid out at the pin as module Plans.Nov03.DoorDeBruijn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorDeBruijn_Li_lam_upper_of_near
import Definitions.Def_RH_Jensen_DoorDeBruijn
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.DoorDeBruijn.Li

section
open Complex Finset Filter Topology

/-- For zero data with a dominant finite set `S` of zeros with `‖w‖ = r` and all others `<= q`, if `(w_i/r)^n` is within 1/2 of 1 for all i in `S`, then `D.lam n <= (∑ m_i over S) - r^n/2 + (n + n^2 q^n) * ∑' m_i/‖rho_i‖^2`. Proof path: NEW-door Li: riemannHypothesis_of_li_subexp_lower [hyp: ∀ b>1, ∃ C, ∀ n, -C·b^n ≤ liCoeff n] → RiemannHypothesis; not in ROUTES — λ_n ≤ M - r^n/2 + O(n²q^n) along good n -/
@[blueprint "thm:rh-doordebruijn-li-lam-upper-of-near"]
theorem lam_upper_of_near {ι : Type*} (D : ZeroData ι) (S : Finset ι) {r q : ℝ} (hr0 : 0 < r) (hq1 : 1 ≤ q)
    (hSne : S.Nonempty) (hSr : ∀ i ∈ S, ‖wOf (D.ρ i)‖ = r) (hSq : ∀ i ∉ S, ‖wOf (D.ρ i)‖ ≤ q) (n : ℕ)
    (hn : ∀ i ∈ S, ‖(wOf (D.ρ i) / (r : ℂ)) ^ n - 1‖ < 1 / 2) :
    D.lam n ≤ (∑ i ∈ S, (D.m i : ℝ)) - r ^ n / 2
      + ((n : ℝ) + (n : ℝ) ^ 2 * q ^ n) * ∑' i, (D.m i : ℝ) / ‖D.ρ i‖ ^ 2 := by p2m_exact_reverting @P2MW.S_RH_DoorDeBruijn_Li_lam_upper_of_near.solution

end

end RH.DoorDeBruijn.Li
