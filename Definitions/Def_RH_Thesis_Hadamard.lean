-- GENERATED definitions from intake/raw/plans_2026-11-01/thesis_xi/Hadamard.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Hadamard.lean @ new-physics d2df593fa; namespaces renamed) :: RiemannHypothesis.Xi.xiDivisor, RiemannHypothesis.Xi.XiZeros, RiemannHypothesis.Xi.xiFactor, RiemannHypothesis.Xi.xiProduct
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/Hadamard.lean; laid out at the pin as module Plans.Nov01.Hadamard = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Set.Defs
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
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.LocallyFinsupp
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.Xi

section
open Complex

/-- The divisor of ξ on all of ℂ: `xiDivisor u` is the multiplicity of `u`
as a zero of ξ (and `0` off the zero set). ξ is entire, so this is
`MeromorphicOn.divisor` on `Set.univ`. -/
noncomputable def xiDivisor : ℂ → ℤ :=
  ⇑(MeromorphicOn.divisor xi Set.univ)

end

end RH.Thesis.Xi

namespace RH.Thesis.Xi

section
open Complex

/-- The zero set of ξ as a type — by `xi_zero_iff` these are exactly the
nontrivial zeros of ζ. Multiplicity is carried by `xiDivisor`, never
assumed `1`. -/
def XiZeros : Type := {u : ℂ // xi u = 0}

end

end RH.Thesis.Xi

namespace RH.Thesis.Xi

section
open Complex

/-- The genus-1 elementary factor `E₁(s/u) = (1 − s/u)·e^{s/u}`, raised to
the zero's multiplicity. -/
noncomputable def xiFactor (u : XiZeros) (s : ℂ) : ℂ :=
  ((1 - s / (u.val : ℂ)) * cexp (s / (u.val : ℂ))) ^ (xiDivisor u.val).toNat

end

end RH.Thesis.Xi

namespace RH.Thesis.Xi

section
open Complex

/-- The Hadamard product over ξ's zeros. -/
noncomputable def xiProduct (s : ℂ) : ℂ :=
  ∏' u : XiZeros, xiFactor u s

end

end RH.Thesis.Xi
