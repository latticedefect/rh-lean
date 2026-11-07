-- GENERATED statement from intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean@3a1e6d34 (whole file; commit 3a1e6d34, the Keiper-Li door: RH iff bounds on the Li coefficients) :: RH.Plans.DoorDeBruijn.LiXi.liCoeff_nonneg_of_thesisRH
-- (intake copy intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean; laid out at the pin as module Plans.Nov03.DoorDeBruijn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorDeBruijn_LiXi_liCoeff_nonneg_of_thesisRH
import Definitions.Def_RH_Jensen_DoorDeBruijn
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DoorDeBruijn.LiXi

section
open Complex Finset Filter Topology
open RH.Thesis RH.Thesis.Xi

/-- If the Riemann Hypothesis holds then every Li coefficient is nonnegative. Proof path: NEW-door Li: riemannHypothesis_of_li_subexp_lower [hyp: ∀ b>1, ∃ C, ∀ n, -C·b^n ≤ liCoeff n] → RiemannHypothesis; not in ROUTES — RH ⇒ λ_n ≥ 0 (Li easy direction) -/
@[blueprint "thm:rh-doordebruijn-lixi-licoeff-nonneg-of-thesisrh"]
theorem liCoeff_nonneg_of_thesisRH (h : RH.Thesis.RiemannHypothesis) (n : ℕ) : 0 ≤ liCoeff n := by p2m_exact_reverting @P2MW.S_RH_DoorDeBruijn_LiXi_liCoeff_nonneg_of_thesisRH.solution

end

end RH.DoorDeBruijn.LiXi
