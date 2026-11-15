-- GENERATED statement from intake/raw/plans_2026-11-11/brandt_sites/BrandtSites.lean@85a4e3cf (whole file; commit 85a4e3cf, plans 2026-11-11/brandt sites: BrandtSites) :: RH.BrandtSites.rh_of_brandtCert_sites
-- (intake copy intake/raw/plans_2026-11-11/brandt_sites/BrandtSites.lean; laid out at the pin as module Plans.Nov11.BrandtSites = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtSites_rh_of_brandtCert_sites
import Definitions.Def_RH_LeeYangDoors_RealZeroDoor
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs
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

/-- **The Brandt site door.** Take at each stage `k` a certified level (`c k` with `Good (q k)`, `r k` with `Good`) and
finitely many photon-orthogonal real eigenpairs `(λ k i, v k i)` of its `B₂`, `i ∈ F k`. If
`C k · ∏_{i ∈ F k} (1 − (λ k i/√2) z + z²)` at `z = e^{iσ_k t}` converges locally uniformly to `Ξ`, RH holds. Proof
path: the Lee–Yang route with the Brandt spectra as its sites; its open input is the convergence. -/
@[blueprint "thm:rh-brandtsites-rh-of-brandtcert-sites"]
theorem rh_of_brandtCert_sites (n : ℕ → ℕ) (c : ∀ k, BrandtCert (n k)) (q : ℕ → ℕ)
    (hg : ∀ k, (c k).Good (q k)) (r : ∀ k, RamCert (n k)) (hr : ∀ k, (r k).Good (c k))
    (F : ℕ → Finset ℕ) (lam : ℕ → ℕ → ℝ) (v : ∀ k, ℕ → Fin (n k) → ℝ)
    (hv : ∀ k, ∀ i ∈ F k, (Matrix.of (c k).B).map (Int.cast : ℤ → ℝ) *ᵥ v k i = lam k i • v k i)
    (hperp : ∀ k, ∀ i ∈ F k, (fun j => ((c k).mass j : ℝ)) ⬝ᵥ v k i = 0)
    (hne : ∀ k, ∀ i ∈ F k, v k i ≠ 0)
    (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (C : ℕ → ℂ) (hC : ∀ k, C k ≠ 0)
    (hconv : TendstoLocallyUniformly
      (fun k t => C k * siteProd (F k) (fun i => lam k i / Real.sqrt 2) (Complex.exp (I * (σ k : ℂ) * t)))
      xiLine atTop) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_BrandtSites_rh_of_brandtCert_sites.solution

end

end RH.BrandtSites
