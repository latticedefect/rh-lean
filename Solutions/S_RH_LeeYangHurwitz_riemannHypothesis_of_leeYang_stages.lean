-- GENERATED from intake/raw/plans_2026-10-31/leeyang_hurwitz/LeeYangHurwitz.lean@be2d7c2 (namespace RH.LeeYangHurwitz) :: RH.LeeYangHurwitz.riemannHypothesis_of_leeYang_stages
-- (intake copy intake/raw/plans_2026-10-31/leeyang_hurwitz/LeeYangHurwitz.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.LeeYangHurwitz = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_LeeYangHurwitz_riemannHypothesis_of_leeYang_stages.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_LeeYangHurwitz_stage_differentiableOn', 'RH_LeeYangHurwitz_stage_ne_zero']; bundles: ['Def_RH_LeeYangHurwitz_Stage'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit12.json (gen.py --units unit12).
-- Renaming: namespace `EulerProbe` -> `RH.Euler`, namespace `ZetaPoleDoor` -> `RH.DeepRH`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_LeeYangHurwitz_Stage
import Theorems.Thm_RH_Hurwitz_riemannHypothesis_of_zeroFree_limit
import Theorems.Thm_RH_LeeYangHurwitz_stage_differentiableOn
import Theorems.Thm_RH_LeeYangHurwitz_stage_ne_zero
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

section

/-!

The stages are the inverse products of squeezed Hecke sites, `∏_{p<N} heckePoly(a_p, p, s)⁻¹` with `a_p² ≤ 4p`
(unit 7's Lee–Yang sites). Proved: every stage is nonzero and analytic on `Re s > 1/2` (from the sealed
`heckePoly_ne_zero`, `heckePoly_differentiable`). Left as hypotheses of the door: the limit `L`, its analyticity,
`L 2 ≠ 0`, `hLζ` (L vanishes where ζ does) and the convergence. Checked through the Lean LSP at the pin, pure trio.
Intake (not built).
-/

open Filter RH.PhotonRenorm

namespace RH.LeeYangHurwitz

/-- **The Hurwitz door fed with the Lee–Yang stages.** -/
theorem _root_.P2MW.S_RH_LeeYangHurwitz_riemannHypothesis_of_leeYang_stages.solution (a : ℕ → ℝ) (ha : ∀ p, p.Prime → a p ^ 2 ≤ 4 * p)
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (hconv : TendstoLocallyUniformlyOn (stage a) L atTop {s : ℂ | 1 / 2 < s.re}) :
    RiemannHypothesis :=
  RH.Hurwitz.riemannHypothesis_of_zeroFree_limit L hL hL2 hLζ (stage a)
    (fun N => RH.LeeYangHurwitz.stage_differentiableOn a ha N) (fun N _ hs => RH.LeeYangHurwitz.stage_ne_zero a ha N hs) hconv

end RH.LeeYangHurwitz

end
