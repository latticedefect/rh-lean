-- GENERATED statement from intake/raw/plans_2026-11-11/brandt_sites/BrandtSites.lean@85a4e3cf (whole file; commit 85a4e3cf, plans 2026-11-11/brandt sites: BrandtSites) :: RH.BrandtSites.brandtCert_site_sq_le_four
-- (intake copy intake/raw/plans_2026-11-11/brandt_sites/BrandtSites.lean; laid out at the pin as module Plans.Nov11.BrandtSites = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtSites_brandtCert_site_sq_le_four
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.BrandtSites

noncomputable section
open Complex Filter Topology Metric Set Matrix RH.FillM8

/-- On a certified Brandt level, every photon-orthogonal real eigenvector `v ≠ 0` of `B₂(q)` with eigenvalue `λ` gives
the site `λ/√2` with `(λ/√2)² ≤ 4`. Proof path: the Brandt sites satisfy the site door's free hypothesis. -/
@[blueprint "thm:rh-brandtsites-brandtcert-site-sq-le-four"]
theorem brandtCert_site_sq_le_four {n : ℕ} (c : BrandtCert n) {q : ℕ} (hg : c.Good q) (r : RamCert n)
    (hr : r.Good c) (v : Fin n → ℝ) (lam : ℝ)
    (hv : (Matrix.of c.B).map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (c.mass i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) :
    (lam / Real.sqrt 2) ^ 2 ≤ 4 := by p2m_exact_reverting @P2MW.S_RH_BrandtSites_brandtCert_site_sq_le_four.solution

end

end RH.BrandtSites
