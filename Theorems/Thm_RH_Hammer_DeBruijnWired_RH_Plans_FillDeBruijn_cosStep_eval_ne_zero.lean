-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.cosStep_eval_ne_zero
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_cosStep_eval_ne_zero
import Definitions.Def_RH_Jensen_DeBruijnWired
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex

/-- If a real polynomial of degree at least 1 has all roots in $|\mathrm{Im}|\le b$, then $\cos(aD)Q$ has no zero $z$ with $\mathrm{Im}\,z>0$ and $(\mathrm{Im}\,z)^2>b^2-a^2$. Proof path: RH.Thesis.Polya.rh_of_realRooted_near_zero [hyp: ∀ ε>0, ∃ t, 0≤t<ε ∧ RealRooted t] (sealed door; this file builds the de Bruijn flow side: RealRooted for t ≥ (θ-½)²/2, never for t→0 which is RH-equivalent) — one cosine step moves the Im-strip: no zeros with Im² > b²-a² -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-filldebruijn-cosstep-eval-ne-zero"]
theorem cosStep_eval_ne_zero {Q : ℂ[X]} (hQ : IsReal Q) (hdeg : 1 ≤ Q.natDegree) {a : ℝ} (ha : 0 < a)
    {b : ℝ} (hb : ∀ z, Q.eval z = 0 → |z.im| ≤ b) {z : ℂ} (hY : 0 < z.im)
    (hz : b ^ 2 - a ^ 2 < z.im ^ 2) : (cosStep a Q).eval z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_cosStep_eval_ne_zero.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn
