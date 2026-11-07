-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.stage1_gen
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_stage1_gen
import Definitions.Def_RH_Jensen_DeBruijnWired
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- For $F$ with a `StripApprox` of width $\delta$ and positive on the imaginary axis, $N$ cosine steps leave no zero in a connected open region where $\max(\delta^2-Na^2,0)<(\mathrm{Im}\,w)^2$. Proof path: RH.Thesis.Polya.rh_of_realRooted_near_zero [hyp: ∀ ε>0, ∃ t, 0≤t<ε ∧ RealRooted t] (sealed door; this file builds the de Bruijn flow side: RealRooted for t ≥ (θ-½)²/2, never for t→0 which is RH-equivalent) — Part 7 general t₀ reduced to HadamardStripApprox -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-filldebruijn-stage1-gen"]
theorem stage1_gen {F : ℂ → ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (hA : StripApprox F δ) (hpos : PosOnImagAxis F)
    {a : ℝ} (ha : 0 < a) (N : ℕ) {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hreg : ∀ w ∈ U, max (δ ^ 2 - N * a ^ 2) 0 < w.im ^ 2) {y : ℝ} (hy : I * (y : ℂ) ∈ U) :
    ∀ w ∈ U, (cosOp a)^[N] F w ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_stage1_gen.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn
