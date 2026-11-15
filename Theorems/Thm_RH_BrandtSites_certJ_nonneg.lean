-- GENERATED statement from intake/raw/plans_2026-11-11/brandt_sites/BrandtSites.lean@85a4e3cf (whole file; commit 85a4e3cf, plans 2026-11-11/brandt sites: BrandtSites) :: RH.BrandtSites.certJ_nonneg
-- (intake copy intake/raw/plans_2026-11-11/brandt_sites/BrandtSites.lean; laid out at the pin as module Plans.Nov11.BrandtSites = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtSites_certJ_nonneg
import Definitions.Def_U63_BrandtSites
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.BrandtSites

noncomputable section
open Complex Filter Topology Metric Set Matrix RH.FillM8

/-- On a certified level the Brandt ferromagnet is nonnegative. Proof path: the free coupling hypothesis of the
diagonal Ising door. -/
@[blueprint "thm:rh-brandtsites-certj-nonneg"]
theorem certJ_nonneg {n : ℕ} (c : BrandtCert n) {q : ℕ} (hg : c.Good q) (i j : Fin n) : 0 ≤ certJ c i j := by p2m_exact_reverting @P2MW.S_RH_BrandtSites_certJ_nonneg.solution

end

end RH.BrandtSites
