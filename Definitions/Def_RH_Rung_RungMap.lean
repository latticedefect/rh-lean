-- GENERATED definitions from intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean@d80cbd6b (lines 1-484, 490-747; commit d80cbd6b, the map over the rungs: the rung kernel, the map at rung D and its door to RH, its equivalence with the zero-free region Re s > D/4, the top rung, the isometry and contraction doors (riemannHypothesis_of_rungMap_all and the print lines are cut)) :: RH.RungRoute.rungKernel, RH.RungRoute.RungMap, RH.RungRoute.cay, RH.RungRoute.rungVec, RH.RungRoute.cayD, RH.RungRoute.doorVec
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean; laid out at the pin as module Plans.Nov07.RungMap = config preamble + lines 1-484, 490-747 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit48 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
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

namespace RH.RungRoute

noncomputable section
open RH.Thesis RH.Thesis.Xi Complex

/-- The rung kernel `K_D(s, t) = (ξ'/ξ(s) + conj (ξ'/ξ(t))) / (s + conj t − D/2)`. Proof path: the rung route through
Lagarias's criterion; the kernel whose realisation at every rung gives `Re ξ'/ξ ≥ 0` right of `Re s = 1/2`. -/
def rungKernel (D : ℝ) (s t : ℂ) : ℂ :=
  (logDeriv xi s + starRingEnd ℂ (logDeriv xi t)) / (s + starRingEnd ℂ t - (D : ℂ) / 2)

end

end RH.RungRoute

namespace RH.RungRoute

noncomputable section
open RH.Thesis RH.Thesis.Xi Complex

/-- The map at rung `D`: a complex inner product space `E` and `U : ℂ → E` with `⟪U t, U s⟫ = K_D(s, t)` for all `s, t`
with real part above `D/4` and `ξ s, ξ t ≠ 0`. Proof path: the rung route through Lagarias's criterion; the realisation
asked at each rung `D ∈ (2, 4]`. -/
def RungMap (D : ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (U : ℂ → E),
    ∀ s t : ℂ, D / 4 < s.re → D / 4 < t.re → xi s ≠ 0 → xi t ≠ 0 → inner ℂ (U t) (U s) = rungKernel D s t

end

end RH.RungRoute

namespace RH.RungRoute

noncomputable section
open RH.Thesis RH.Thesis.Xi Complex

/-- The Cayley coordinates `√2 · ((a−1)/(a+1))ⁿ / (a+1)`. Proof path: the rung route through Lagarias's criterion; the
coordinates realising `1/(a + conj b)` for `Re a, Re b > 0` in the map at rung `D`. -/
def cay (a : ℂ) (n : ℕ) : ℂ := (Real.sqrt 2 : ℂ) * ((a - 1) / (a + 1)) ^ n / (a + 1)

end

end RH.RungRoute

namespace RH.RungRoute

noncomputable section
open RH.Thesis RH.Thesis.Xi Complex

/-- The coordinates `rungVec θ s`: `√m_ρ/(s−ρ)` at `ρ`, and `√(2 m_ρ (θ − Re ρ))/(s−ρ) · cay (s−θ) n` at `(ρ, n)`.
Proof path: the rung route through Lagarias's criterion; with `θ = D/4`, the map at rung `D`, whose Gram kernel is the
rung kernel when every zero has real part at most `θ`. -/
def rungVec (θ : ℝ) (s : ℂ) : XiZeros ⊕ (XiZeros × ℕ) → ℂ :=
  Sum.elim (fun u => (Real.sqrt (xiDivisor u.val) : ℂ) / (s - u.val))
    (fun p => (Real.sqrt (2 * xiDivisor p.1.val * (θ - p.1.val.re)) : ℂ) / (s - p.1.val) *
      cay (s - θ) p.2)

end

end RH.RungRoute

namespace RH.RungRoute

noncomputable section
open RH.Thesis RH.Thesis.Xi Complex

/-- The Cayley variable `cayD θ s = (s − θ − 1)/(s − θ + 1)`.
Proof path: the rung route through Lagarias's criterion; the variable of the operator doors, which takes `Re s > θ` into the unit disc. -/
def cayD (θ : ℝ) (s : ℂ) : ℂ := (s - θ - 1) / (s - θ + 1)

end

end RH.RungRoute

namespace RH.RungRoute

noncomputable section
open RH.Thesis RH.Thesis.Xi Complex
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `doorVec z x dx`: `(1 − z) x` at index `0` and `(1 − z) zⁿ dx` at index `n ≥ 1`. Proof path: the rung route through
Lagarias's criterion; with `dx = Dw x`, the map `U s` of the contraction door. -/
def doorVec (z : ℂ) (x dx : E) (n : ℕ) : E := if n = 0 then (1 - z) • x else ((1 - z) * z ^ n) • dx

end

end RH.RungRoute
