-- GENERATED statement from intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean@1b6325c2 (whole file; commit 1b6325c2, plans 2026-11-11/vitali leeyang: VitaliLeeYang) :: RH.VitaliLeeYang.rh_of_leeYang_ising_diagonal_vitali
-- (intake copy intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean; laid out at the pin as module Plans.Nov11.VitaliLeeYang = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_VitaliLeeYang_rh_of_leeYang_ising_diagonal_vitali
import Definitions.Def_RH_LeeYangDoors_LeeYangFamily
import Definitions.Def_RH_LeeYangDoors_RealZeroDoor
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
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

/-- Diagonal ferromagnets (`ω = 1`), locally bounded at every point, converging to `Ξ` on a real segment, give RH.
Proof path: `RH.ConnectRuelle.rh_of_leeYang_ising_diagonal` with its convergence from Vitali. -/
@[blueprint "thm:rh-vitalileeyang-rh-of-leeyang-ising-diagonal-vitali"]
theorem rh_of_leeYang_ising_diagonal_vitali
    (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β σ : ℕ → ℝ) (c : ℕ → ℂ)
    (hβ : ∀ k, 0 < β k) (hJnn : ∀ k i j, 0 ≤ J k i j) (hJsymm : ∀ k i j, J k i j = J k j i)
    (hσ : ∀ k, 0 < σ k) (hc : ∀ k, c k ≠ 0)
    (hbd : ∀ x, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r,
      ‖RH.ConnectRuelle.wZ (n k) (J k) (β k) (σ k) (fun _ => 1) (c k) z‖ ≤ C)
    {a b : ℝ} (hab : a < b)
    (hseg : ∀ t ∈ Ioo a b, Tendsto (fun k => RH.ConnectRuelle.wZ (n k) (J k) (β k) (σ k) (fun _ => 1) (c k) t)
      atTop (𝓝 (xiLine t))) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_VitaliLeeYang_rh_of_leeYang_ising_diagonal_vitali.solution

end

end RH.VitaliLeeYang
