-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.upper_halfplane_zeroFree_limit
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_upper_halfplane_zeroFree_limit
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

/-- If holomorphic functions F n are zero-free on the open upper half-plane and converge locally uniformly there to f, and f z₁ ≠ 0 at some point z₁ of that half-plane, then f has no zero on the open upper half-plane. Proof path: riemannHypothesis_of_zeroFree_limit (a locally uniform limit, on Re s > 1/2, of nowhere-vanishing analytic functions, nonzero at 2 and vanishing at every zeta zero there, gives RH) — the Hurwitz zero-free-limit step on the half-plane. -/
@[blueprint "thm:rh-connesvs-upper-halfplane-zerofree-limit"]
theorem upper_halfplane_zeroFree_limit (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ)
    (hF : ∀ n, DifferentiableOn ℂ (F n) {z : ℂ | 0 < z.im})
    (hFne : ∀ n, ∀ z : ℂ, 0 < z.im → F n z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F f atTop {z : ℂ | 0 < z.im})
    {z₁ : ℂ} (hz₁ : 0 < z₁.im) (hf : f z₁ ≠ 0) : ∀ z : ℂ, 0 < z.im → f z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_upper_halfplane_zeroFree_limit.solution

end

end RH.ConnesVS
