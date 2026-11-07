-- GENERATED statement from intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and real-zero approximant doors) :: RH.ConnectLeeYang.rh_of_deBruijn_sequence
-- (intake copy intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean; laid out at the pin as module Plans.Nov01.Ruelle.RealZeroDoor = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectLeeYang_rh_of_deBruijn_sequence
import Definitions.Def_RH_LeeYangDoors_RealZeroDoor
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
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.ConnectLeeYang

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)

/-- If entire `H (t k)` with only real zeros converge locally uniformly to `c * xiLine` with `c ≠ 0`, then the Riemann Hypothesis holds. Proof path: rh_of_leeYang_ising_approximants (locally uniform convergence of centered ferromagnetic Ising partition functions to xiLine implies RH) — RH from a sequence H(t_k, ·) of de Bruijn-Newman functions with only real zeros converging locally uniformly to c times xiLine. -/
@[blueprint "thm:rh-connectleeyang-rh-of-debruijn-sequence"]
theorem rh_of_deBruijn_sequence (H : ℝ → ℂ → ℂ) (t : ℕ → ℝ) (c : ℂ) (hc : c ≠ 0)
    (hd : ∀ x, Differentiable ℂ (H x))
    (hreal : ∀ k z, H (t k) z = 0 → z.im = 0)
    (hconv : TendstoLocallyUniformly (fun k z => H (t k) z) (fun z => c * xiLine z) atTop) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_ConnectLeeYang_rh_of_deBruijn_sequence.solution

end

end RH.ConnectLeeYang
