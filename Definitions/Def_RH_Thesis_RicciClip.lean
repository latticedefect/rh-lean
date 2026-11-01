-- GENERATED definitions from intake/raw/plans_2026-11-01/ricci_brandt/RicciClip.lean@ccc75e8 (whole file, as ported to the pin in ricci_brandt/NOTES.md) :: RiemannHypothesis.RicciClip.flowMap, RiemannHypothesis.RicciClip.flowIter, RiemannHypothesis.RicciClip.photonVec, RiemannHypothesis.RicciClip.H167, RiemannHypothesis.RicciClip.photonEuclid
-- (intake copy intake/raw/plans_2026-11-01/ricci_brandt/RicciClip.lean; laid out at the pin as module Plans.Nov01.RicciBrandt.RicciClip = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_BrandtData_Eichler
import Definitions.Def_RH_Thesis_DelignePSD167
import Definitions.Def_RH_Thesis_SpectralBridge
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Function.Iterate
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

namespace RH.Thesis.RicciClip

section
open RH.Thesis.SpectralBridge
open scoped InnerProductSpace
variable {n : ℕ}

/-- One discrete Ricci-flow step for a symmetric endomorphism `T` on `Vec n`:
`ClassicalRH.RicciFlow.flowStep`'s scalar shape `w ↦ (1 − dt·κ)·w`, lifted to the vector/operator
setting as `x ↦ x − dt·Tx`. -/
noncomputable def flowMap (dt : ℝ) (T : Vec n →ₗ[ℝ] Vec n) : Vec n → Vec n := fun x => x - dt • T x

end

end RH.Thesis.RicciClip

namespace RH.Thesis.RicciClip

section
open RH.Thesis.SpectralBridge
open scoped InnerProductSpace
variable {n : ℕ}

/-- The `N`-fold iterate of the flow. -/
noncomputable def flowIter (dt : ℝ) (T : Vec n →ₗ[ℝ] Vec n) (N : ℕ) (x : Vec n) : Vec n :=
  (flowMap dt T)^[N] x

end

end RH.Thesis.RicciClip

namespace RH.Thesis.RicciClip

section
open RH.Thesis.SpectralBridge
open scoped InnerProductSpace
variable {n : ℕ}
open Matrix RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

/-- **The photon**, in Eichler-dual coordinates: `photonVec i := 1 / w i`. This is the vector
making `D167R.mulVec photonVec = 𝟙` exactly, so that the Ward identity `B167 *ᵥ 𝟙 = 3•𝟙`
(`RiemannHypothesis.BornKreinWitness.B167_mulVec_ones`, cast to ℝ below) pushes straight through
`H₁₆₇`. -/
noncomputable def photonVec : Fin 15 → ℝ := fun i => 1 / (eichlerWeights i : ℝ)

end

end RH.Thesis.RicciClip

namespace RH.Thesis.RicciClip

section
open RH.Thesis.SpectralBridge
open scoped InnerProductSpace
variable {n : ℕ}
open Matrix RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

/-- `H₁₆₇` as a linear endomorphism of `Vec 15`. -/
noncomputable def H167 : Vec 15 →ₗ[ℝ] Vec 15 := Matrix.toEuclideanLin M167R

end

end RH.Thesis.RicciClip

namespace RH.Thesis.RicciClip

section
open RH.Thesis.SpectralBridge
open scoped InnerProductSpace
variable {n : ℕ}
open Matrix RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

/-- The photon, transported to `Vec 15`. -/
noncomputable def photonEuclid : Vec 15 := WithLp.toLp 2 photonVec

end

end RH.Thesis.RicciClip
