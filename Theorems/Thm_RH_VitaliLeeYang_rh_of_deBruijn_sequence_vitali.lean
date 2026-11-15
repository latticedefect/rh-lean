-- GENERATED statement from intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean@1b6325c2 (whole file; commit 1b6325c2, plans 2026-11-11/vitali leeyang: VitaliLeeYang) :: RH.VitaliLeeYang.rh_of_deBruijn_sequence_vitali
-- (intake copy intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean; laid out at the pin as module Plans.Nov11.VitaliLeeYang = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_VitaliLeeYang_rh_of_deBruijn_sequence_vitali
import Definitions.Def_RH_LeeYangDoors_RealZeroDoor
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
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

/-- Entire functions `H (t k)` with only real zeros, locally bounded at every point, converging to `c Ξ` (`c ≠ 0`) on
a real segment, give RH. Proof path: `RH.ConnectLeeYang.rh_of_deBruijn_sequence` with its convergence from Vitali. -/
@[blueprint "thm:rh-vitalileeyang-rh-of-debruijn-sequence-vitali"]
theorem rh_of_deBruijn_sequence_vitali (H : ℝ → ℂ → ℂ) (t : ℕ → ℝ) (c : ℂ) (hc : c ≠ 0)
    (hd : ∀ x, Differentiable ℂ (H x)) (hreal : ∀ k z, H (t k) z = 0 → z.im = 0)
    (hbd : ∀ x, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r, ‖H (t k) z‖ ≤ C)
    {a b : ℝ} (hab : a < b)
    (hseg : ∀ τ ∈ Ioo a b, Tendsto (fun k => H (t k) τ) atTop (𝓝 (c * xiLine τ))) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_VitaliLeeYang_rh_of_deBruijn_sequence_vitali.solution

end

end RH.VitaliLeeYang
