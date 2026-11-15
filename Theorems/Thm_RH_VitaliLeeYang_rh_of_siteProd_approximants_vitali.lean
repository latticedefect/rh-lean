-- GENERATED statement from intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean@1b6325c2 (whole file; commit 1b6325c2, plans 2026-11-11/vitali leeyang: VitaliLeeYang) :: RH.VitaliLeeYang.rh_of_siteProd_approximants_vitali
-- (intake copy intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean; laid out at the pin as module Plans.Nov11.VitaliLeeYang = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_VitaliLeeYang_rh_of_siteProd_approximants_vitali
import Definitions.Def_RH_LeeYangDoors_RealZeroDoor
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.VitaliLeeYang

noncomputable section
open Complex Filter Topology Metric Set
open RH.ConnectLeeYang (xiLine)

/-- Site products `C k · ∏_{i ∈ F k} (1 − c_{k,i} z + z²)` at `z = e^{i σ_k t}` (`c_{k,i}² ≤ 4`), locally bounded at
every point, converging to `Ξ` on a real segment, give RH.
Proof path: `RH.ConnectLeeYang.rh_of_siteProd_approximants` with its convergence from Vitali. -/
@[blueprint "thm:rh-vitalileeyang-rh-of-siteprod-approximants-vitali"]
theorem rh_of_siteProd_approximants_vitali (F : ℕ → Finset ℕ) (c : ℕ → ℕ → ℝ)
    (hc : ∀ k, ∀ i ∈ F k, c k i ^ 2 ≤ 4) (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (C : ℕ → ℂ)
    (hC : ∀ k, C k ≠ 0)
    (hbd : ∀ x, ∃ r : ℝ, 0 < r ∧ ∃ D : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r,
      ‖C k * RH.ConnectLeeYang.siteProd (F k) (c k) (Complex.exp (I * (σ k : ℂ) * z))‖ ≤ D)
    {a b : ℝ} (hab : a < b)
    (hseg : ∀ t ∈ Ioo a b, Tendsto
      (fun k => C k * RH.ConnectLeeYang.siteProd (F k) (c k) (Complex.exp (I * (σ k : ℂ) * t))) atTop
      (𝓝 (xiLine t))) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_VitaliLeeYang_rh_of_siteProd_approximants_vitali.solution

end

end RH.VitaliLeeYang
