-- GENERATED statement from intake/raw/plans_2026-11-11/brandt_sites/BrandtSites.lean@85a4e3cf (whole file; commit 85a4e3cf, plans 2026-11-11/brandt sites: BrandtSites) :: RH.BrandtSites.rh_of_brandtCert_ferromagnets
-- (intake copy intake/raw/plans_2026-11-11/brandt_sites/BrandtSites.lean; laid out at the pin as module Plans.Nov11.BrandtSites = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtSites_rh_of_brandtCert_ferromagnets
import Definitions.Def_U63_BrandtSites
import Definitions.Def_RH_LeeYangDoors_LeeYangFamily
import Definitions.Def_RH_LeeYangDoors_RealZeroDoor
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.BrandtSites

noncomputable section
open Complex Filter Topology Metric Set Matrix RH.FillM8
open RH.ConnectLeeYang (xiLine siteProd)

/-- **The Brandt ferromagnet door.** If the centred diagonal Ising approximants of the Brandt ferromagnets of certified
levels converge locally uniformly to `Ξ`, RH holds. Proof path: the Lee–Yang route with the Brandt couplings; its open
input is the convergence. -/
@[blueprint "thm:rh-brandtsites-rh-of-brandtcert-ferromagnets"]
theorem rh_of_brandtCert_ferromagnets (n : ℕ → ℕ) (c : ∀ k, BrandtCert (n k)) (q : ℕ → ℕ)
    (hg : ∀ k, (c k).Good (q k)) (β σ : ℕ → ℝ) (C : ℕ → ℂ) (hβ : ∀ k, 0 < β k) (hσ : ∀ k, 0 < σ k)
    (hC : ∀ k, C k ≠ 0)
    (hconv : TendstoLocallyUniformly
      (fun k t => RH.ConnectRuelle.wZ (n k) (certJ (c k)) (β k) (σ k) (fun _ => 1) (C k) t) xiLine atTop) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_BrandtSites_rh_of_brandtCert_ferromagnets.solution

end

end RH.BrandtSites
