-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean@3fa75e06 (whole file; commit 3fa75e06, xi as a Lee-Yang limit of Ising partition functions) :: RH.ConnectRuelle.realRooted_limit_realZeros
-- (intake copy intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean; laid out at the pin as module Plans.Nov01.Ruelle.LeeYangFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_realRooted_limit_realZeros
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.ConnectRuelle

noncomputable section
open Complex Filter Topology

/-- **Newman's closure (the limit half of the Lee-Yang bridge).**  A locally uniform limit `F` of entire functions
`G k` with only real zeros has only real zeros, unless `F ≡ 0`.  (Sealed Hurwitz on each open half plane.) -/
@[blueprint "thm:rh-connectruelle-realrooted-limit-realzeros"]
theorem realRooted_limit_realZeros {G : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hGd : ∀ k, Differentiable ℂ (G k)) (hGreal : ∀ k z, G k z = 0 → z.im = 0)
    (hconv : TendstoLocallyUniformly G F atTop) (hne : ∃ w, F w ≠ 0) :
    ∀ z, F z = 0 → z.im = 0 := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_realRooted_limit_realZeros.solution

end

end RH.ConnectRuelle
