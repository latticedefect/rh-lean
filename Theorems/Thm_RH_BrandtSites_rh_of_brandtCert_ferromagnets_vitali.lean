-- GENERATED statement from intake/raw/plans_2026-11-11/brandt_sites/BrandtSites.lean@85a4e3cf (whole file; commit 85a4e3cf, plans 2026-11-11/brandt sites: BrandtSites) :: RH.BrandtSites.rh_of_brandtCert_ferromagnets_vitali
-- (intake copy intake/raw/plans_2026-11-11/brandt_sites/BrandtSites.lean; laid out at the pin as module Plans.Nov11.BrandtSites = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtSites_rh_of_brandtCert_ferromagnets_vitali
import Definitions.Def_U63_BrandtSites
import Definitions.Def_RH_LeeYangDoors_LeeYangFamily
import Definitions.Def_RH_LeeYangDoors_RealZeroDoor
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.BrandtSites

noncomputable section
open Complex Filter Topology Metric Set Matrix RH.FillM8
open RH.ConnectLeeYang (xiLine siteProd)

/-- **The Brandt ferromagnet door, by Vitali.** As `rh_of_brandtCert_ferromagnets`, with the convergence replaced by
`hbd` and `hseg`. Proof path: the Lee–Yang route's open input on the Brandt couplings, split in two. -/
@[blueprint "thm:rh-brandtsites-rh-of-brandtcert-ferromagnets-vitali"]
theorem rh_of_brandtCert_ferromagnets_vitali (n : ℕ → ℕ) (c : ∀ k, BrandtCert (n k)) (q : ℕ → ℕ)
    (hg : ∀ k, (c k).Good (q k)) (β σ : ℕ → ℝ) (C : ℕ → ℂ) (hβ : ∀ k, 0 < β k) (hσ : ∀ k, 0 < σ k)
    (hC : ∀ k, C k ≠ 0)
    (hbd : ∀ x, ∃ ρ : ℝ, 0 < ρ ∧ ∃ D : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x ρ,
      ‖RH.ConnectRuelle.wZ (n k) (certJ (c k)) (β k) (σ k) (fun _ => 1) (C k) z‖ ≤ D)
    {a b : ℝ} (hab : a < b)
    (hseg : ∀ t ∈ Ioo a b, Tendsto
      (fun k => RH.ConnectRuelle.wZ (n k) (certJ (c k)) (β k) (σ k) (fun _ => 1) (C k) t) atTop (𝓝 (xiLine t))) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_BrandtSites_rh_of_brandtCert_ferromagnets_vitali.solution

end

end RH.BrandtSites
