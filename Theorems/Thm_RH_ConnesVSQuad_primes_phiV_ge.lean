-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.primes_phiV_ge
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_primes_phiV_ge
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Definitions.Def_RH_Thesis_LevyEnergy
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex
open Matrix
open scoped ArithmeticFunction

/-- The prime pairing of `Φ` is at least `−S_x Φ(0)` with `S_x = Σ_{n ≤ x} Λ(n) n^{−1/2}`: the weights are
`−Λ(k) k^{−1/2} ≤ 0` and `Φ(log k) ≤ Φ(0)`. -/
@[blueprint "thm:rh-connesvsquad-primes-phiv-ge"]
theorem primes_phiV_ge {x : ℝ} (hx : 1 < x) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) :
    -RH.Thesis.LevyEnergy.combMass x * phiV (Real.log x) v 0 ≤
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ k / Real.sqrt k) * phiV (Real.log x) v (Real.log k) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_primes_phiV_ge.solution

end

end RH.ConnesVSQuad
