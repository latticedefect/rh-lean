-- GENERATED statement from intake/raw/plans_2026-11-11/brandt_sites/BrandtSites.lean@85a4e3cf (whole file; commit 85a4e3cf, plans 2026-11-11/brandt sites: BrandtSites) :: RH.BrandtSites.site_sq_le_four
-- (intake copy intake/raw/plans_2026-11-11/brandt_sites/BrandtSites.lean; laid out at the pin as module Plans.Nov11.BrandtSites = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtSites_site_sq_le_four
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.BrandtSites

noncomputable section
open Complex Filter Topology Metric Set Matrix

/-- A real `λ` with `λ² ≤ 8` gives `(λ/√2)² ≤ 4`. Proof path: Ramanujan at the Hecke prime 2 is the squeezed-site
condition of the Lee–Yang site door. -/
@[blueprint "thm:rh-brandtsites-site-sq-le-four"]
theorem site_sq_le_four {lam : ℝ} (h : lam ^ 2 ≤ 8) : (lam / Real.sqrt 2) ^ 2 ≤ 4 := by p2m_exact_reverting @P2MW.S_RH_BrandtSites_site_sq_le_four.solution

end

end RH.BrandtSites
