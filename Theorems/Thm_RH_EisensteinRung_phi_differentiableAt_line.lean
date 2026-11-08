-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/EisensteinRung.lean@c526674c (whole file; commit c526674c, the Eisenstein realisation at rung 4: the Hecke walk's Fourier symbol on Eisenstein series, the Maass-Selberg kernel and the named input MaassSelbergRealisation with its line inequality) :: RH.EisensteinRung.phi_differentiableAt_line
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/EisensteinRung.lean; laid out at the pin as module Plans.Nov07.EisensteinRung = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisensteinRung_phi_differentiableAt_line
import Definitions.Def_RH_Triangle_TriangleGeometricScattering
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.EisensteinRung

section
open Complex
open RH.TriangleGeometric.Scattering
open scoped ComplexConjugate

/-- For `r ≠ 0`, `φ(s) = Λ(2s − 1)/Λ(2s)` is differentiable at `½ + ir`. Proof path: the rung route at rung 4; the derivative of the scattering function in the limit to the critical line. -/
@[blueprint "thm:rh-eisensteinrung-phi-differentiableat-line"]
lemma phi_differentiableAt_line {r : ℝ} (hr : r ≠ 0) : DifferentiableAt ℂ phi ((1 / 2 : ℂ) + r * I) := by p2m_exact_reverting @P2MW.S_RH_EisensteinRung_phi_differentiableAt_line.solution

end

end RH.EisensteinRung
