-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean@3fa75e06 (whole file; commit 3fa75e06, xi as a Lee-Yang limit of Ising partition functions) :: RH.ConnectRuelle.rh_of_xiIsLeeYangLimit
-- (intake copy intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean; laid out at the pin as module Plans.Nov01.Ruelle.LeeYangFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_rh_of_xiIsLeeYangLimit
import Definitions.Def_RH_LeeYangDoors_LeeYangFamily
import Mathlib.Data.Complex.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnectRuelle

noncomputable section
open Complex Filter Topology

/-- If `XiIsLeeYangLimit` holds (`xiLine` is a locally uniform limit of centered Lee-Yang Ising approximants), then the Riemann Hypothesis holds. Proof path: rh_of_leeYang_ising_approximants (locally uniform convergence of centered ferromagnetic Ising partition functions to xiLine implies RH) — the same conclusion with the hypothesis packaged as the predicate XiIsLeeYangLimit. -/
@[blueprint "thm:rh-connectruelle-rh-of-xiisleeyanglimit"]
theorem rh_of_xiIsLeeYangLimit (h : XiIsLeeYangLimit) : _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_rh_of_xiIsLeeYangLimit.solution

end

end RH.ConnectRuelle
