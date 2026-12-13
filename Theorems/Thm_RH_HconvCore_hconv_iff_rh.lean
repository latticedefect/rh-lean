-- GENERATED statement from intake/raw/plans_2026-11-21/hconv/HconvCore.lean@d15c74e78 (whole file; commit d15c74e78, plans 2026-11-21/hconv: HconvCore) :: RH.HconvCore.hconv_iff_rh
-- (intake copy intake/raw/plans_2026-11-21/hconv/HconvCore.lean; laid out at the pin as module Plans.Nov21.HconvCore = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HconvCore_hconv_iff_rh
import Definitions.Def_U64_HconvCore
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.HconvCore

noncomputable section
open Filter Topology RH.Thesis RH.BrandtLatch RH.BoundGivesHeat

/-- **The convergence is RH.** At any prime `q`. -/
@[blueprint "thm:rh-hconvcore-hconv-iff-rh"]
theorem hconv_iff_rh {q : ℕ} (hq : q.Prime) : DeficitLimit q ↔ _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_HconvCore_hconv_iff_rh.solution

end

end RH.HconvCore
