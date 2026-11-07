-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.tendstoLocallyUniformly_cosOp_H
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_tendstoLocallyUniformly_cosOp_H
import Definitions.Def_RH_Jensen_DeBruijnWired
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology

/-- For $s>0$, $(\cos(a_kD))^{k+1}H_t\to H_{t+s}$ locally uniformly, with $a_k=\sqrt{2s/(k+1)}$. Proof path: RH.Thesis.Polya.rh_of_realRooted_near_zero [hyp: ∀ ε>0, ∃ t, 0≤t<ε ∧ RealRooted t] (sealed door; this file builds the de Bruijn flow side: RealRooted for t ≥ (θ-½)²/2, never for t→0 which is RH-equivalent) — (cos(a_k D))^{k+1} H t → H(t+s) locally uniformly (Trotter step) -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-filldebruijn-tendstolocallyuniformly-cosop-h"]
theorem tendstoLocallyUniformly_cosOp_H (t : ℝ) {s : ℝ} (hs : 0 < s) :
    TendstoLocallyUniformly
      (fun (k : ℕ) (z : ℂ) => (cosOp (aSeq s k))^[k + 1] (RH.Thesis.Polya.H t) z)
      (RH.Thesis.Polya.H (t + s)) atTop := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_tendstoLocallyUniformly_cosOp_H.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn
