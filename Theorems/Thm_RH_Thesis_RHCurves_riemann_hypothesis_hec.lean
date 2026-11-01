-- GENERATED statement from intake/raw/plans_2026-11-01/hasse/RiemannHypothesisHEC.lean@8cebe31 (lines 1-638: the closing #print line left out; root declarations opened in namespace RH.Thesis.RHCurves by the recorded source patch) :: RH.Thesis.RHCurves.riemann_hypothesis_hec
-- (intake copy intake/raw/plans_2026-11-01/hasse/RiemannHypothesisHEC.lean; laid out at the pin as module Plans.Nov01.RiemannHypothesisHEC = config preamble + lines 1-638 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_RHCurves_riemann_hypothesis_hec
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace RH.Thesis.RHCurves

section

@[blueprint "thm:thesis-rhcurves-riemann-hypothesis-hec"]
theorem riemann_hypothesis_hec
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (f : Polynomial F) (q : ℕ)
    (hq : q = Fintype.card F)
    (hm3 : 3 ≤ f.natDegree)
    (hnsq : ¬ ∃ g : Polynomial (AlgebraicClosure F),
        g * g = Polynomial.map (algebraMap F (AlgebraicClosure F)) f)
    (hq6m : q > 6 * f.natDegree) :
    |((q : ℝ) - (Fintype.card {p : F × F // p.2 ^ 2 = Polynomial.eval p.1 f} : ℝ))|
      < (5 : ℝ) * (f.natDegree : ℝ) * Real.sqrt (q : ℝ) := by p2m_exact_reverting @P2MW.S_RH_Thesis_RHCurves_riemann_hypothesis_hec.solution

end

end RH.Thesis.RHCurves
