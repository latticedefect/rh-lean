-- GENERATED statement from intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean@1b6325c2 (whole file; commit 1b6325c2, plans 2026-11-11/vitali leeyang: VitaliLeeYang) :: RH.VitaliLeeYang.rh_of_primon_stages_vitali
-- (intake copy intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean; laid out at the pin as module Plans.Nov11.VitaliLeeYang = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_VitaliLeeYang_rh_of_primon_stages_vitali
import Definitions.Def_RH_LeeYangDoors_PrimonFerromagnet
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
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

/-- Primon ferromagnet partition functions (fugacities `p_i^{½ − s}`, `p_i > 1`), locally bounded at every point of
`Re s > ½`, converging on a real segment `(u, v)`, `½ < u`, to an analytic `L` with `L 2 ≠ 0` vanishing at the zeros
of `ζ` there, give RH. Proof path: `RH.ConnectRuelle.rh_of_primon_stages` with its convergence from Vitali. -/
@[blueprint "thm:rh-vitalileeyang-rh-of-primon-stages-vitali"]
theorem rh_of_primon_stages_vitali (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re})
    (hL2 : L 2 ≠ 0) (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β : ℕ → ℝ) (p : ∀ k, Fin (n k) → ℝ)
    (hβ : ∀ k, 0 < β k) (hJnn : ∀ k i j, 0 ≤ J k i j) (hJsymm : ∀ k i j, J k i j = J k j i)
    (hp : ∀ k i, 1 < p k i)
    (hbd : ∀ x ∈ {s : ℂ | 1 / 2 < s.re}, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r,
      ‖RH.Ruelle.PrimonFerromagnet.primonZ (n k) (J k) (β k) (p k) z‖ ≤ C)
    {u v : ℝ} (hu : 1 / 2 < u) (huv : u < v)
    (hseg : ∀ t ∈ Ioo u v,
      Tendsto (fun k => RH.Ruelle.PrimonFerromagnet.primonZ (n k) (J k) (β k) (p k) t) atTop (𝓝 (L t))) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_VitaliLeeYang_rh_of_primon_stages_vitali.solution

end

end RH.VitaliLeeYang
