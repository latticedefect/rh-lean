-- GENERATED statement from intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean@3a1e6d34 (whole file; commit 3a1e6d34, the Keiper-Li door: RH iff bounds on the Li coefficients) :: RH.Plans.DoorDeBruijn.Li.ZeroData.exists_dominant
-- (intake copy intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean; laid out at the pin as module Plans.Nov03.DoorDeBruijn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorDeBruijn_Li_ZeroData_exists_dominant
import Definitions.Def_RH_Jensen_DoorDeBruijn
import Mathlib.Algebra.Group.Defs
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
import Mathlib.Topology.Defs.Filter

namespace RH.DoorDeBruijn.Li.ZeroData

section
open Complex Finset Filter Topology
variable {ι : Type*} (D : ZeroData ι)

/-- If some zero has $\mathrm{Re}\rho<1/2$, there is a finite nonempty set of zeros with $|w|=r>1$ and all others bounded by $q<r$. Proof path: NEW-door Li: riemannHypothesis_of_li_subexp_lower [hyp: ∀ b>1, ∃ C, ∀ n, -C·b^n ≤ liCoeff n] → RiemannHypothesis; not in ROUTES — off-line zero ⇒ dominant |w|=r>q on finite set S -/
@[blueprint "thm:rh-doordebruijn-li-zerodata-exists-dominant"]
theorem exists_dominant (h : ∃ i, (D.ρ i).re < 1 / 2) :
    ∃ (r q : ℝ) (S : Finset ι), 1 < q ∧ q < r ∧ S.Nonempty ∧
      (∀ i ∈ S, ‖wOf (D.ρ i)‖ = r) ∧ (∀ i ∉ S, ‖wOf (D.ρ i)‖ ≤ q) := by p2m_exact_reverting @P2MW.S_RH_DoorDeBruijn_Li_ZeroData_exists_dominant.solution

end

end RH.DoorDeBruijn.Li.ZeroData
